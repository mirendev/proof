package report

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"reflect"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/objectpath"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/needs"
)

type objectFactKey struct {
	obj types.Object
	typ reflect.Type
}

type runStats struct {
	cacheHits   int64
	cacheMisses int64
}

// Run analyzes pkgs and returns their report. Unlike checker.Analyze, it
// analyzes packages bottom-up with bounded concurrency, caches per-package
// exported facts and report items on disk under GOCACHE, skips parsing and
// SSA construction for cached packages, and releases each finished package's
// analyzer results, syntax, and type info immediately so large repositories
// fit in memory.
func Run(pkgs []*packages.Package) (*Report, error) {
	r, _, err := runReport(pkgs)
	return r, err
}

func runReport(pkgs []*packages.Package) (*Report, runStats, error) {
	rn, err := newRunner(pkgs)
	if err != nil {
		return nil, runStats{}, err
	}
	if err := rn.execute(); err != nil {
		return nil, runStats{}, err
	}
	if rn.cache != nil {
		rn.cache.trim(time.Now())
	}
	return rn.assemble(), runStats{
		cacheHits:   rn.hits.Load(),
		cacheMisses: rn.misses.Load(),
	}, nil
}

type runner struct {
	rootAnalyzers  []*analysis.Analyzer
	rootOrder      []*analysis.Analyzer
	depOrder       []*analysis.Analyzer
	analyzerIdx    map[*analysis.Analyzer]int
	analyzerByName map[string]int

	all            []*packages.Package
	isRoot         []bool
	isDirectOfRoot []bool
	importEdges    [][]depEdge
	directImports  []map[int]bool
	inDegree       []int
	dependents     [][]int

	cache       *diskCache
	entries     []*diskEntry
	pkgKey      [][32]byte
	uncacheable []bool

	sharedByTypes map[*types.Package]int
	sharedOnce    []sync.Once
	sharedFacts   [][]map[objectFactKey]analysis.Fact

	hits   atomic.Int64
	misses atomic.Int64
}

func newRunner(pkgs []*packages.Package) (*runner, error) {
	rootAnalyzers := []*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}
	if err := analysis.Validate(rootAnalyzers); err != nil {
		return nil, err
	}
	rootOrder := topoAnalyzers(rootAnalyzers)
	registerFactTypes(rootOrder)

	var factRoots []*analysis.Analyzer
	for _, a := range rootOrder {
		if len(a.FactTypes) > 0 {
			factRoots = append(factRoots, a)
		}
	}
	depOrder := topoAnalyzers(factRoots)

	analyzerIdx := make(map[*analysis.Analyzer]int, len(rootOrder))
	analyzerByName := make(map[string]int, len(rootOrder))
	for i, a := range rootOrder {
		analyzerIdx[a] = i
		analyzerByName[a.Name] = i
	}

	var all []*packages.Package
	pkgID := map[*packages.Package]int{}
	sharedByTypes := map[*types.Package]int{}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		id := len(all)
		pkgID[p] = id
		all = append(all, p)
		if p.Types != nil {
			sharedByTypes[p.Types] = id
		}
	})

	n := len(all)
	isRoot := make([]bool, n)
	for _, p := range pkgs {
		isRoot[pkgID[p]] = true
	}

	importEdges := make([][]depEdge, n)
	directImports := make([]map[int]bool, n)
	inDegree := make([]int, n)
	dependents := make([][]int, n)
	isDirectOfRoot := make([]bool, n)
	for id, p := range all {
		edges := make([]depEdge, 0, len(p.Imports))
		seen := make(map[int]bool, len(p.Imports))
		for k, dep := range p.Imports {
			depID := pkgID[dep]
			edges = append(edges, depEdge{importKey: k, depID: depID})
			if !seen[depID] {
				seen[depID] = true
				dependents[depID] = append(dependents[depID], id)
				if isRoot[id] && !isRoot[depID] {
					isDirectOfRoot[depID] = true
				}
			}
		}
		slices.SortFunc(edges, func(a, b depEdge) int {
			return cmp.Compare(a.importKey, b.importKey)
		})
		importEdges[id] = edges
		directImports[id] = seen
		inDegree[id] = len(seen)
	}

	return &runner{
		rootAnalyzers:  rootAnalyzers,
		rootOrder:      rootOrder,
		depOrder:       depOrder,
		analyzerIdx:    analyzerIdx,
		analyzerByName: analyzerByName,
		all:            all,
		isRoot:         isRoot,
		isDirectOfRoot: isDirectOfRoot,
		importEdges:    importEdges,
		directImports:  directImports,
		inDegree:       inDegree,
		dependents:     dependents,
		cache:          openDiskCache(),
		entries:        make([]*diskEntry, n),
		pkgKey:         make([][32]byte, n),
		uncacheable:    make([]bool, n),
		sharedByTypes:  sharedByTypes,
		sharedOnce:     make([]sync.Once, n),
		sharedFacts:    make([][]map[objectFactKey]analysis.Fact, n),
	}, nil
}

func (r *runner) execute() error {
	var (
		mu       sync.Mutex
		firstErr error
		ready    []int
		pending  = len(r.all)
	)
	for id, deg := range r.inDegree {
		if deg == 0 {
			ready = append(ready, id)
		}
	}
	cond := sync.NewCond(&mu)

	workers := max(runtime.GOMAXPROCS(0), 1)
	var wg sync.WaitGroup
	for range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				mu.Lock()
				for len(ready) == 0 && pending > 0 && firstErr == nil {
					cond.Wait()
				}
				if firstErr != nil || (len(ready) == 0 && pending == 0) {
					mu.Unlock()
					return
				}
				// Pop LIFO so deep dependency chains finish and free memory early.
				id := ready[len(ready)-1]
				ready = ready[:len(ready)-1]
				mu.Unlock()

				err := r.runPkg(id)

				mu.Lock()
				if err != nil {
					if firstErr == nil {
						firstErr = err
					}
					cond.Broadcast()
					mu.Unlock()
					return
				}
				pending--
				for _, dep := range r.dependents[id] {
					r.inDegree[dep]--
					if r.inDegree[dep] == 0 {
						ready = append(ready, dep)
					}
				}
				if pending == 0 || len(ready) > 0 {
					cond.Broadcast()
				}
				mu.Unlock()
			}
		}()
	}
	wg.Wait()
	return firstErr
}

func (r *runner) validatePkg(id int, order []*analysis.Analyzer) error {
	p := r.all[id]
	if p.Errors == nil {
		if p.Name == "" || p.PkgPath == "" || p.Types == nil || p.Fset == nil || p.TypesSizes == nil ||
			(r.isRoot[id] && (p.Syntax == nil || p.TypesInfo == nil)) ||
			(!r.isRoot[id] && p.Syntax == nil && p.PkgPath != "unsafe" && (len(p.CompiledGoFiles) == 0 || p.ExportFile == "")) {
			return fmt.Errorf("packages must be loaded with report.LoadMode or packages.LoadAllSyntax")
		}
	}
	for _, a := range order {
		if p.IllTyped && !a.RunDespiteErrors {
			return fmt.Errorf("%s@%s: analysis skipped due to errors in package", a.Name, p.PkgPath)
		}
	}
	return nil
}

func (r *runner) runPkg(id int) error {
	p := r.all[id]
	order := r.depOrder
	if r.isRoot[id] {
		order = r.rootOrder
	}
	if err := r.validatePkg(id, order); err != nil {
		return err
	}
	defer func() {
		// Release ASTs and type maps once this package finishes; downstream
		// packages need only p.Types and exported facts.
		p.Syntax = nil
		p.TypesInfo = nil
	}()

	edges := r.importEdges[id]
	canCache := r.cache != nil
	for _, e := range edges {
		if r.uncacheable[e.depID] {
			canCache = false
			break
		}
	}
	var (
		srcHash [32]byte
		key     string
	)
	if canCache {
		var ok bool
		if srcHash, ok = packageHash(p); !ok {
			canCache = false
		}
	}
	if !canCache {
		r.uncacheable[id] = true
	} else {
		r.pkgKey[id], key = r.cache.key(srcHash, edges, r.pkgKey)
	}

	if p.PkgPath == "unsafe" && !r.isRoot[id] {
		r.entries[id] = &diskEntry{}
		return nil
	}

	if canCache {
		if cached, ok := r.cache.get(key); ok && (!r.isRoot[id] || cached.HasRoot) {
			r.hits.Add(1)
			r.entries[id] = cached
			return nil
		}
	}
	r.misses.Add(1)

	u, err := r.loadUnit(id)
	if err != nil {
		return err
	}
	entry, ownFacts, err := r.analyzeUnit(id, order, u)
	if err != nil {
		return err
	}
	if u.shared {
		r.sharedOnce[id].Do(func() {
			r.sharedFacts[id] = ownFacts
		})
	}
	r.entries[id] = entry
	if canCache {
		r.cache.put(key, entry)
	}
	return nil
}

// pkgUnit holds one package's parsed/type-checked representation together with
// fact lookup bound to its go/types package universe.
type pkgUnit struct {
	fset     *token.FileSet
	files    []*ast.File
	pkg      *types.Package
	info     *types.Info
	shared   bool
	byTypes  map[*types.Package]int
	transSet map[int]bool
	trans    []int // transitive depIDs in this universe that may carry facts
	facts    func(depID int) []map[objectFactKey]analysis.Fact
}

func (r *runner) sharedFactsFor(depID int) []map[objectFactKey]analysis.Fact {
	r.sharedOnce[depID].Do(func() {
		r.sharedFacts[depID] = decodeFacts(r.entries[depID].FactsBytes, r.all[depID].Types, r.analyzerByName, len(r.rootOrder))
	})
	return r.sharedFacts[depID]
}

func (r *runner) transDeps(id int) (map[int]bool, []int) {
	seen := map[int]bool{}
	var list []int
	var walk func(int)
	walk = func(cur int) {
		for depID := range r.directImports[cur] {
			if !seen[depID] {
				seen[depID] = true
				list = append(list, depID)
				walk(depID)
			}
		}
	}
	walk(id)
	return seen, list
}

func (r *runner) loadUnit(id int) (*pkgUnit, error) {
	p := r.all[id]
	transSet, transList := r.transDeps(id)

	if p.Syntax != nil {
		var withFacts []int
		for _, depID := range transList {
			if tp := r.all[depID].Types; tp != nil && tp.Scope().Len() > 0 && len(r.entries[depID].FactsBytes) > 0 {
				withFacts = append(withFacts, depID)
			}
		}
		return &pkgUnit{
			fset:     p.Fset,
			files:    p.Syntax,
			pkg:      p.Types,
			info:     p.TypesInfo,
			shared:   true,
			byTypes:  r.sharedByTypes,
			transSet: transSet,
			trans:    withFacts,
			facts:    r.sharedFactsFor,
		}, nil
	}

	fset, files, tpkg, tinfo, localImports, err := typecheckFromSource(p)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", p.PkgPath, err)
	}
	byTypes := make(map[*types.Package]int, len(localImports))
	typesByID := make(map[int]*types.Package, len(localImports))
	var withFacts []int
	for _, depID := range transList {
		tp := localImports[r.all[depID].PkgPath]
		if tp == nil {
			continue
		}
		byTypes[tp] = depID
		typesByID[depID] = tp
		if tp.Scope().Len() > 0 && len(r.entries[depID].FactsBytes) > 0 {
			withFacts = append(withFacts, depID)
		}
	}
	decoded := make(map[int][]map[objectFactKey]analysis.Fact)
	return &pkgUnit{
		fset:     fset,
		files:    files,
		pkg:      tpkg,
		info:     tinfo,
		byTypes:  byTypes,
		transSet: transSet,
		trans:    withFacts,
		facts: func(depID int) []map[objectFactKey]analysis.Fact {
			if fm, ok := decoded[depID]; ok {
				return fm
			}
			fm := decodeFacts(r.entries[depID].FactsBytes, typesByID[depID], r.analyzerByName, len(r.rootOrder))
			decoded[depID] = fm
			return fm
		},
	}, nil
}

func (r *runner) analyzeUnit(id int, order []*analysis.Analyzer, u *pkgUnit) (*diskEntry, []map[objectFactKey]analysis.Fact, error) {
	p := r.all[id]
	mod := &analysis.Module{}
	if p.Module != nil {
		mod = toAnalysisModule(p.Module)
	}

	results := make(map[*analysis.Analyzer]any, len(order))
	ownFacts := make([]map[objectFactKey]analysis.Fact, len(r.rootOrder))
	var (
		enc      objectpath.Encoder
		rawFacts []cachedFact
	)

	for _, a := range order {
		ai := r.analyzerIdx[a]
		inputs := make(map[*analysis.Analyzer]any, len(a.Requires))
		for _, req := range a.Requires {
			inputs[req] = results[req]
		}
		localObj := map[objectFactKey]analysis.Fact{}
		hasFacts := len(a.FactTypes) > 0

		pass := &analysis.Pass{
			Analyzer:     a,
			Fset:         u.fset,
			Files:        u.files,
			OtherFiles:   p.OtherFiles,
			IgnoredFiles: p.IgnoredFiles,
			Pkg:          u.pkg,
			TypesInfo:    u.info,
			TypesSizes:   p.TypesSizes,
			TypeErrors:   p.TypeErrors,
			Module:       mod,
			ResultOf:     inputs,
			Report:       func(analysis.Diagnostic) {},
			ReadFile:     os.ReadFile,
			ImportObjectFact: func(obj types.Object, ptr analysis.Fact) bool {
				if obj == nil {
					panic("nil object")
				}
				if !hasFacts {
					return false
				}
				typ := factType(ptr)
				if obj.Pkg() == u.pkg {
					if v, ok := localObj[objectFactKey{obj, typ}]; ok {
						reflect.ValueOf(ptr).Elem().Set(reflect.ValueOf(v).Elem())
						return true
					}
					return false
				}
				depID, ok := u.byTypes[obj.Pkg()]
				if !ok {
					return false
				}
				if r.directImports[id][depID] {
					if !exportedFrom(obj, obj.Pkg()) {
						return false
					}
				} else if !u.transSet[depID] || !exportedFrom(obj, nil) {
					return false
				}
				if len(r.entries[depID].FactsBytes) == 0 {
					return false
				}
				if v, ok := u.facts(depID)[ai][objectFactKey{obj, typ}]; ok {
					reflect.ValueOf(ptr).Elem().Set(reflect.ValueOf(v).Elem())
					return true
				}
				return false
			},
			ExportObjectFact: func(obj types.Object, fact analysis.Fact) {
				if obj.Pkg() != u.pkg {
					panic(fmt.Sprintf("internal error: in analysis %s of package %s: cannot export fact on object from %v", a, p.PkgPath, obj.Pkg()))
				}
				localObj[objectFactKey{obj, factType(fact)}] = fact
			},
			AllObjectFacts: func() []analysis.ObjectFact {
				if !hasFacts {
					return nil
				}
				var out []analysis.ObjectFact
				for k, v := range localObj {
					out = append(out, analysis.ObjectFact{Object: k.obj, Fact: v})
				}
				for _, depID := range u.trans {
					m := u.facts(depID)[ai]
					if len(m) == 0 {
						continue
					}
					direct := r.directImports[id][depID]
					for k, v := range m {
						if direct || exportedFrom(k.obj, nil) {
							out = append(out, analysis.ObjectFact{Object: k.obj, Fact: v})
						}
					}
				}
				return out
			},
			ImportPackageFact: func(pkg *types.Package, _ analysis.Fact) bool {
				if pkg == nil {
					panic("nil package")
				}
				return false
			},
			ExportPackageFact: func(analysis.Fact) {
				panic("report: package facts are not supported")
			},
			AllPackageFacts: func() []analysis.PackageFact {
				return nil
			},
		}

		res, err := a.Run(pass)
		pass.ExportObjectFact = nil
		pass.ExportPackageFact = nil
		if err != nil {
			return nil, nil, fmt.Errorf("%s@%s: %w", a.Name, p.PkgPath, err)
		}
		results[a] = res

		if hasFacts && len(localObj) > 0 {
			var kept map[objectFactKey]analysis.Fact
			if u.shared {
				kept = make(map[objectFactKey]analysis.Fact)
			}
			for k, v := range localObj {
				if !exportedFrom(k.obj, u.pkg) {
					continue
				}
				if u.shared {
					kept[k] = v
				}
				if path, err := enc.For(k.obj); err == nil {
					rawFacts = append(rawFacts, cachedFact{
						Analyzer: a.Name,
						Object:   path,
						Fact:     v,
					})
				}
			}
			if u.shared && len(kept) > 0 {
				ownFacts[ai] = kept
			}
		}
	}

	entry, err := r.extractEntry(id, u, results, rawFacts)
	if err != nil {
		return nil, nil, err
	}
	return entry, ownFacts, nil
}

func (r *runner) extractEntry(id int, u *pkgUnit, results map[*analysis.Analyzer]any, rawFacts []cachedFact) (*diskEntry, error) {
	p := r.all[id]
	factsBytes, factsHash, err := encodeFacts(rawFacts)
	if err != nil {
		return nil, fmt.Errorf("encode facts for %s: %w", p.PkgPath, err)
	}
	entry := &diskEntry{
		FactsHash:  factsHash,
		FactsBytes: factsBytes,
	}
	if p.PkgPath == constrainPath {
		entry.Problems = checkConstrainFiles(u.fset, u.files)
		slices.SortFunc(entry.Problems, compareItems)
	}
	if cres, ok := results[contract.Analyzer].(*contract.Result); ok {
		for fn, ct := range cres.Contracts {
			if ct.Trusted == "" || fn.Pkg() != u.pkg {
				continue
			}
			entry.Trusted = append(entry.Trusted, trustedItem{
				Key:      fn.FullName(),
				Item:     Item{u.fset.Position(fn.Pos()), fmt.Sprintf("%s: %q", fn.FullName(), ct.Trusted)},
				Exported: fn.Exported(),
				Method:   fn.Signature().Recv() != nil,
			})
		}
		for tn, tc := range cres.Types {
			if tc.Where == nil || tn.Pkg() != u.pkg {
				continue
			}
			name := tn.Pkg().Path() + "." + tn.Name()
			entry.Refinements = append(entry.Refinements, cachedItem{
				Key:  name,
				Item: Item{u.fset.Position(tn.Pos()), name + ": " + tc.Where.Pred.Src},
			})
		}
		slices.SortFunc(entry.Trusted, func(a, b trustedItem) int {
			return cmp.Or(cmp.Compare(a.Key, b.Key), compareItems(a.Item, b.Item))
		})
		slices.SortFunc(entry.Refinements, func(a, b cachedItem) int {
			return cmp.Or(cmp.Compare(a.Key, b.Key), compareItems(a.Item, b.Item))
		})
	}
	if r.isRoot[id] {
		localCol := collector{ownOnly: true}
		for _, a := range r.rootAnalyzers {
			localCol.add(p, results[a])
		}
		entry.HasRoot = true
		entry.Root = *localCol.finish()
	}
	return entry, nil
}

func (r *runner) assemble() *Report {
	var col collector
	seen := map[string]bool{}
	for id, entry := range r.entries {
		col.r.Problems = append(col.r.Problems, entry.Problems...)
		for _, ci := range entry.Refinements {
			if !seen[ci.Key] {
				seen[ci.Key] = true
				col.r.Refinements = append(col.r.Refinements, ci.Item)
			}
		}
		for _, ti := range entry.Trusted {
			if (r.isRoot[id] || ti.Method || (r.isDirectOfRoot[id] && ti.Exported)) && !seen[ti.Key] {
				seen[ti.Key] = true
				col.r.Trusted = append(col.r.Trusted, ti.Item)
			}
		}
		if r.isRoot[id] {
			col.r.Assumes = append(col.r.Assumes, entry.Root.Assumes...)
			col.r.TrustedCalls = append(col.r.TrustedCalls, entry.Root.TrustedCalls...)
			col.r.Inferred = append(col.r.Inferred, entry.Root.Inferred...)
			col.r.StdEnsures = append(col.r.StdEnsures, entry.Root.StdEnsures...)
			col.r.Recursive = append(col.r.Recursive, entry.Root.Recursive...)
			col.r.Foreign = append(col.r.Foreign, entry.Root.Foreign...)
			col.r.Capabilities = append(col.r.Capabilities, entry.Root.Capabilities...)
		}
	}
	return col.finish()
}

func topoAnalyzers(roots []*analysis.Analyzer) []*analysis.Analyzer {
	seen := map[*analysis.Analyzer]bool{}
	var out []*analysis.Analyzer
	var visit func(*analysis.Analyzer)
	visit = func(a *analysis.Analyzer) {
		if seen[a] {
			return
		}
		seen[a] = true
		for _, req := range a.Requires {
			visit(req)
		}
		out = append(out, a)
	}
	for _, a := range roots {
		visit(a)
	}
	return out
}

// exportedFrom matches golang.org/x/tools/go/analysis/checker.exportedFrom.
// Passing pkg == nil tests transitive visibility across intermediate packages.
func exportedFrom(obj types.Object, pkg *types.Package) bool {
	switch obj := obj.(type) {
	case *types.Func:
		return obj.Exported() && obj.Pkg() == pkg ||
			obj.Signature().Recv() != nil
	case *types.Var:
		if obj.IsField() {
			return true
		}
		return obj.Pkg() == pkg
	case *types.TypeName, *types.Const:
		return true
	}
	return false
}

func factType(fact analysis.Fact) reflect.Type {
	t := reflect.TypeOf(fact)
	if t == nil || t.Kind() != reflect.Pointer {
		panic(fmt.Sprintf("invalid Fact type: got %T, want pointer", fact))
	}
	return t
}

func toAnalysisModule(m *packages.Module) *analysis.Module {
	am := &analysis.Module{
		Path:      m.Path,
		Version:   m.Version,
		Main:      m.Main,
		Indirect:  m.Indirect,
		Dir:       m.Dir,
		GoMod:     m.GoMod,
		GoVersion: m.GoVersion,
	}
	if m.Replace != nil {
		am.Replace = toAnalysisModule(m.Replace)
	}
	if m.Error != nil {
		am.Error = &analysis.ModuleError{Err: m.Error.Err}
	}
	return am
}
