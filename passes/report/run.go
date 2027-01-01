package report

import (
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

var reportAnalyzers = []*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}

// Run analyzes pkgs and returns their report. Unlike checker.Analyze, it
// analyzes packages bottom-up with bounded concurrency, caches per-package
// exported facts and report items on disk under GOCACHE, skips parsing and
// SSA construction for cached packages, and releases each finished package's
// analyzer results, syntax, and type info immediately so large repositories
// fit in memory.
func Run(pkgs []*packages.Package) (*Report, error) {
	r, _, _, err := runReport(pkgs)
	return r, err
}

func runReport(pkgs []*packages.Package) (*Report, int64, int64, error) {
	rn, err := newRunner(pkgs)
	if err != nil {
		return nil, 0, 0, err
	}
	if err := rn.execute(); err != nil {
		return nil, 0, 0, err
	}
	if rn.cache != nil {
		rn.cache.trim()
	}
	return rn.assemble(), rn.hits.Load(), rn.misses.Load(), nil
}

type runner struct {
	rootOrder      []*analysis.Analyzer
	depOrder       []*analysis.Analyzer
	all            []*packages.Package
	pkgID          map[*packages.Package]int
	isRoot         []bool
	isDirectOfRoot []bool
	directImports  []map[int]bool
	inDegree       []int
	dependents     [][]int
	cache          *diskCache
	entries        []*diskEntry
	pkgKey         [][32]byte
	uncacheable    []bool
	hits, misses   atomic.Int64
}

func newRunner(pkgs []*packages.Package) (*runner, error) {
	if err := analysis.Validate(reportAnalyzers); err != nil {
		return nil, err
	}
	rootOrder := topoAnalyzers(reportAnalyzers)
	registerFactTypes(rootOrder)

	var factRoots []*analysis.Analyzer
	for _, a := range rootOrder {
		if len(a.FactTypes) > 0 {
			factRoots = append(factRoots, a)
		}
	}

	var all []*packages.Package
	pkgID := map[*packages.Package]int{}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		pkgID[p] = len(all)
		all = append(all, p)
	})

	n := len(all)
	rn := &runner{
		rootOrder:      rootOrder,
		depOrder:       topoAnalyzers(factRoots),
		all:            all,
		pkgID:          pkgID,
		isRoot:         make([]bool, n),
		isDirectOfRoot: make([]bool, n),
		directImports:  make([]map[int]bool, n),
		inDegree:       make([]int, n),
		dependents:     make([][]int, n),
		cache:          openDiskCache(),
		entries:        make([]*diskEntry, n),
		pkgKey:         make([][32]byte, n),
		uncacheable:    make([]bool, n),
	}
	for _, p := range pkgs {
		rn.isRoot[pkgID[p]] = true
	}
	for id, p := range all {
		seen := make(map[int]bool, len(p.Imports))
		for _, dep := range p.Imports {
			depID := pkgID[dep]
			if !seen[depID] {
				seen[depID] = true
				rn.dependents[depID] = append(rn.dependents[depID], id)
				if rn.isRoot[id] && !rn.isRoot[depID] {
					rn.isDirectOfRoot[depID] = true
				}
			}
		}
		rn.directImports[id] = seen
		rn.inDegree[id] = len(seen)
	}
	return rn, nil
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

	var wg sync.WaitGroup
	for range max(runtime.GOMAXPROCS(0), 1) {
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
	if p.Errors == nil && (p.Name == "" || p.PkgPath == "" || p.Types == nil || p.Fset == nil || p.TypesSizes == nil ||
		(r.isRoot[id] && (p.Syntax == nil || p.TypesInfo == nil)) ||
		(!r.isRoot[id] && p.Syntax == nil && p.PkgPath != "unsafe" && (len(p.CompiledGoFiles) == 0 || p.ExportFile == ""))) {
		return fmt.Errorf("packages must be loaded with report.LoadMode or packages.LoadAllSyntax")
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
		p.Syntax = nil
		p.TypesInfo = nil
	}()

	var key string
	if r.cache != nil {
		cacheable := true
		for depID := range r.directImports[id] {
			if r.uncacheable[depID] {
				cacheable = false
				break
			}
		}
		if cacheable {
			if srcHash, ok := packageHash(p); ok {
				r.pkgKey[id], key = r.cache.key(srcHash, p, r.pkgID, r.pkgKey)
			}
		}
		if key == "" {
			r.uncacheable[id] = true
		}
	}

	if p.PkgPath == "unsafe" && !r.isRoot[id] {
		r.entries[id] = &diskEntry{}
		return nil
	}
	if key != "" {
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
	entry, err := r.analyzeUnit(id, order, u)
	if err != nil {
		return err
	}
	r.entries[id] = entry
	if key != "" {
		r.cache.put(key, entry)
	}
	return nil
}

type pkgUnit struct {
	fset    *token.FileSet
	files   []*ast.File
	pkg     *types.Package
	info    *types.Info
	byTypes map[*types.Package]int // transitive deps present in this unit's universe
	trans   []int                  // subset of byTypes carrying facts
	facts   func(depID int) map[objectFactKey]analysis.Fact
}

func (r *runner) loadUnit(id int) (*pkgUnit, error) {
	p := r.all[id]
	u := &pkgUnit{fset: p.Fset, files: p.Syntax, pkg: p.Types, info: p.TypesInfo}
	pkgOf := func(dep *packages.Package) *types.Package { return dep.Types }
	if p.Syntax == nil {
		var (
			localImports map[string]*types.Package
			err          error
		)
		u.fset, u.files, u.pkg, u.info, localImports, err = typecheckFromSource(p)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", p.PkgPath, err)
		}
		pkgOf = func(dep *packages.Package) *types.Package { return localImports[dep.PkgPath] }
	}

	u.byTypes = make(map[*types.Package]int)
	typesByID := make(map[int]*types.Package)
	seen := map[int]bool{}
	var walk func(int)
	walk = func(cur int) {
		for depID := range r.directImports[cur] {
			if seen[depID] {
				continue
			}
			seen[depID] = true
			if tp := pkgOf(r.all[depID]); tp != nil {
				u.byTypes[tp] = depID
				typesByID[depID] = tp
				if tp.Scope().Len() > 0 && len(r.entries[depID].FactsBytes) > 0 {
					u.trans = append(u.trans, depID)
				}
			}
			walk(depID)
		}
	}
	walk(id)

	decoded := make(map[int]map[objectFactKey]analysis.Fact)
	u.facts = func(depID int) map[objectFactKey]analysis.Fact {
		if m, ok := decoded[depID]; ok {
			return m
		}
		m := decodeFacts(r.entries[depID].FactsBytes, typesByID[depID])
		decoded[depID] = m
		return m
	}
	return u, nil
}

func (r *runner) analyzeUnit(id int, order []*analysis.Analyzer, u *pkgUnit) (*diskEntry, error) {
	p := r.all[id]
	mod := &analysis.Module{}
	if p.Module != nil {
		mod = toAnalysisModule(p.Module)
	}

	results := make(map[*analysis.Analyzer]any, len(order))
	var (
		enc      objectpath.Encoder
		rawFacts []cachedFact
	)

	for _, a := range order {
		inputs := make(map[*analysis.Analyzer]any, len(a.Requires))
		for _, req := range a.Requires {
			inputs[req] = results[req]
		}
		factFilter := make(map[reflect.Type]bool, len(a.FactTypes))
		for _, f := range a.FactTypes {
			factFilter[factType(f)] = true
		}
		localObj := map[objectFactKey]analysis.Fact{}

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
				typ := factType(ptr)
				if !factFilter[typ] {
					return false
				}
				var m map[objectFactKey]analysis.Fact
				if obj.Pkg() == u.pkg {
					m = localObj
				} else {
					depID, ok := u.byTypes[obj.Pkg()]
					if !ok {
						return false
					}
					var scope *types.Package
					if r.directImports[id][depID] {
						scope = obj.Pkg()
					}
					if !exportedFrom(obj, scope) {
						return false
					}
					m = u.facts(depID)
				}
				if v, ok := m[objectFactKey{obj, typ}]; ok {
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
				if len(factFilter) == 0 {
					return nil
				}
				var out []analysis.ObjectFact
				for k, v := range localObj {
					out = append(out, analysis.ObjectFact{Object: k.obj, Fact: v})
				}
				for _, depID := range u.trans {
					direct := r.directImports[id][depID]
					for k, v := range u.facts(depID) {
						if factFilter[k.typ] && (direct || exportedFrom(k.obj, nil)) {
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
			AllPackageFacts: func() []analysis.PackageFact { return nil },
		}

		res, err := a.Run(pass)
		pass.ExportObjectFact = nil
		pass.ExportPackageFact = nil
		if err != nil {
			return nil, fmt.Errorf("%s@%s: %w", a.Name, p.PkgPath, err)
		}
		results[a] = res

		for k, v := range localObj {
			if exportedFrom(k.obj, u.pkg) {
				if path, err := enc.For(k.obj); err == nil {
					rawFacts = append(rawFacts, cachedFact{Object: path, Fact: v})
				}
			}
		}
	}

	return r.extractEntry(id, u, results, rawFacts)
}

func (r *runner) extractEntry(id int, u *pkgUnit, results map[*analysis.Analyzer]any, rawFacts []cachedFact) (*diskEntry, error) {
	p := r.all[id]
	factsBytes, err := encodeFacts(rawFacts)
	if err != nil {
		return nil, fmt.Errorf("encode facts for %s: %w", p.PkgPath, err)
	}
	entry := &diskEntry{FactsBytes: factsBytes}
	if p.PkgPath == constrainPath {
		entry.Problems = checkConstrainFiles(u.fset, u.files)
		slices.SortFunc(entry.Problems, compareItems)
	}
	if cres, ok := results[contract.Analyzer].(*contract.Result); ok {
		for fn, ct := range cres.Contracts {
			if ct.Trusted != "" && fn.Pkg() == u.pkg {
				entry.Trusted = append(entry.Trusted, cachedItem{
					Key:      fn.FullName(),
					Item:     Item{u.fset.Position(fn.Pos()), fmt.Sprintf("%s: %q", fn.FullName(), ct.Trusted)},
					Exported: fn.Exported(),
					Method:   fn.Signature().Recv() != nil,
				})
			}
		}
		for tn, tc := range cres.Types {
			if tc.Where != nil && tn.Pkg() == u.pkg {
				name := tn.Pkg().Path() + "." + tn.Name()
				entry.Refinements = append(entry.Refinements, cachedItem{
					Key:  name,
					Item: Item{u.fset.Position(tn.Pos()), name + ": " + tc.Where.Pred.Src},
				})
			}
		}
		slices.SortFunc(entry.Trusted, compareCachedItems)
		slices.SortFunc(entry.Refinements, compareCachedItems)
	}
	if r.isRoot[id] {
		localCol := collector{ownOnly: true}
		for _, a := range reportAnalyzers {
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
