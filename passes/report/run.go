package report

import (
	"encoding/gob"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/gcexportdata"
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

type pkgUnit struct {
	fset    *token.FileSet
	files   []*ast.File
	pkg     *types.Package
	info    *types.Info
	imports map[string]*types.Package // non-nil when loaded via loadUnit from CompiledGoFiles
}

func (u *pkgUnit) depTypes(dep *packages.Package) *types.Package {
	if u.imports != nil {
		return u.imports[dep.PkgPath]
	}
	return dep.Types
}

var reportAnalyzers = []*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}

func init() {
	for _, a := range topoAnalyzers(reportAnalyzers) {
		for _, f := range a.FactTypes {
			gob.Register(f)
		}
	}
}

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
	if err := analysis.Validate(reportAnalyzers); err != nil {
		return nil, 0, 0, err
	}
	rootOrder := topoAnalyzers(reportAnalyzers)
	var factRoots []*analysis.Analyzer
	for _, a := range rootOrder {
		if len(a.FactTypes) > 0 {
			factRoots = append(factRoots, a)
		}
	}
	depOrder := topoAnalyzers(factRoots)

	var all []*packages.Package
	pkgID := map[*packages.Package]int{}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		pkgID[p] = len(all)
		all = append(all, p)
	})

	n := len(all)
	isRoot := make([]bool, n)
	for _, p := range pkgs {
		isRoot[pkgID[p]] = true
	}

	// Build package DAG edges (dependencies -> dependents).
	inDegree := make([]int, n)
	dependents := make([][]int, n)
	directImports := make([]map[int]bool, n)
	isDirectOfRoot := make([]bool, n)
	for id, p := range all {
		seen := make(map[int]bool, len(p.Imports))
		for _, dep := range p.Imports {
			depID := pkgID[dep]
			if !seen[depID] {
				seen[depID] = true
				dependents[depID] = append(dependents[depID], id)
				if isRoot[id] && !isRoot[depID] {
					isDirectOfRoot[depID] = true
				}
			}
		}
		directImports[id] = seen
		inDegree[id] = len(seen)
	}

	// Per-package outputs. Each package writes only its own slot before
	// releasing its dependents via the scheduler mutex, so reads of finished
	// dependencies need no lock.
	cache := openDiskCache()
	entries := make([]*diskEntry, n)
	pkgKey := make([][32]byte, n)
	uncacheable := make([]bool, n)

	var (
		mu           sync.Mutex
		firstErr     error
		ready        []int
		pending      = n
		hits, misses atomic.Int64
	)
	for id, deg := range inDegree {
		if deg == 0 {
			ready = append(ready, id)
		}
	}
	cond := sync.NewCond(&mu)

	runPkg := func(id int) error {
		p := all[id]
		order := depOrder
		if isRoot[id] {
			order = rootOrder
		}
		if err := validatePkg(p, isRoot[id], order); err != nil {
			return err
		}
		defer func() {
			p.Syntax = nil
			p.TypesInfo = nil
		}()

		if p.PkgPath == "unsafe" && !isRoot[id] {
			entries[id] = &diskEntry{}
			return nil
		}

		var key string
		if cache != nil {
			cacheable := true
			for depID := range directImports[id] {
				if uncacheable[depID] {
					cacheable = false
					break
				}
			}
			if cacheable {
				if srcHash, ok := packageHash(p); ok {
					pkgKey[id], key = cache.key(srcHash, p, pkgID, pkgKey)
				}
			}
			if key == "" {
				uncacheable[id] = true
			}
		}
		if key != "" {
			if cached, ok := cache.get(key); ok && (!isRoot[id] || cached.HasRoot) {
				hits.Add(1)
				entries[id] = cached
				return nil
			}
		}
		misses.Add(1)

		u, err := loadUnit(p)
		if err != nil {
			return fmt.Errorf("%s: %w", p.PkgPath, err)
		}
		deps := collectDepFacts(id, u, all, directImports, entries)
		results, rawFacts, err := analyzePkg(p, u, order, deps)
		if err != nil {
			return err
		}
		entry := buildEntry(p, u, isRoot[id], results, rawFacts)
		entries[id] = entry
		if key != "" {
			cache.put(key, entry)
		}
		return nil
	}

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

				err := runPkg(id)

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
				for _, dep := range dependents[id] {
					inDegree[dep]--
					if inDegree[dep] == 0 {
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

	if firstErr != nil {
		return nil, 0, 0, firstErr
	}
	if cache != nil {
		cache.trim()
	}

	var r Report
	for id, e := range entries {
		r.Problems = append(r.Problems, e.Problems...)
		r.Refinements = append(r.Refinements, e.Refinements...)
		r.Trusted = append(r.Trusted, e.MethodTrusted...)
		if isRoot[id] || isDirectOfRoot[id] {
			r.Trusted = append(r.Trusted, e.DirectTrusted...)
		}
		if isRoot[id] {
			r.merge(&e.Root)
		}
	}
	return r.finish(), hits.Load(), misses.Load(), nil
}

func validatePkg(p *packages.Package, isRoot bool, order []*analysis.Analyzer) error {
	if p.IllTyped || len(p.Errors) > 0 {
		for _, a := range order {
			if !a.RunDespiteErrors {
				return fmt.Errorf("%s@%s: analysis skipped due to errors in package", a.Name, p.PkgPath)
			}
		}
	}
	if p.Name == "" || p.PkgPath == "" || p.Types == nil || p.Fset == nil || p.TypesSizes == nil ||
		(isRoot && (p.Syntax == nil || p.TypesInfo == nil)) ||
		(!isRoot && p.Syntax == nil && p.PkgPath != "unsafe" && (len(p.CompiledGoFiles) == 0 || p.ExportFile == "")) {
		return fmt.Errorf("packages must be loaded with report.LoadMode or packages.LoadAllSyntax")
	}
	return nil
}

type depFactSet struct {
	tpkg   *types.Package
	direct bool
	raw    []cachedFact
	facts  map[objectFactKey]analysis.Fact
	loaded bool
}

func (d *depFactSet) resolve() map[objectFactKey]analysis.Fact {
	if d.loaded {
		return d.facts
	}
	d.loaded = true
	out := make(map[objectFactKey]analysis.Fact, len(d.raw))
	for _, cf := range d.raw {
		if obj, err := objectpath.Object(d.tpkg, cf.Object); err == nil && obj != nil {
			out[objectFactKey{obj, factType(cf.Fact)}] = cf.Fact
		}
	}
	d.facts = out
	return out
}

func collectDepFacts(id int, u *pkgUnit, all []*packages.Package, directImports []map[int]bool, entries []*diskEntry) map[*types.Package]*depFactSet {
	deps := map[*types.Package]*depFactSet{}
	seen := map[int]bool{}
	var walk func(int)
	walk = func(cur int) {
		for depID := range directImports[cur] {
			if seen[depID] {
				continue
			}
			seen[depID] = true
			if tp := u.depTypes(all[depID]); tp != nil && tp.Scope().Len() > 0 && len(entries[depID].Facts) > 0 {
				deps[tp] = &depFactSet{
					tpkg:   tp,
					direct: directImports[id][depID],
					raw:    entries[depID].Facts,
				}
			}
			walk(depID)
		}
	}
	walk(id)
	return deps
}

func analyzePkg(p *packages.Package, u *pkgUnit, order []*analysis.Analyzer, deps map[*types.Package]*depFactSet) (map[*analysis.Analyzer]any, []cachedFact, error) {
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
					d := deps[obj.Pkg()]
					if d == nil {
						return false
					}
					var scope *types.Package
					if d.direct {
						scope = obj.Pkg()
					}
					if !exportedFrom(obj, scope) {
						return false
					}
					m = d.resolve()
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
				for _, d := range deps {
					for k, v := range d.resolve() {
						if factFilter[k.typ] && (d.direct || exportedFrom(k.obj, nil)) {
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
			return nil, nil, fmt.Errorf("%s@%s: %w", a.Name, p.PkgPath, err)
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
	return results, rawFacts, nil
}

func buildEntry(p *packages.Package, u *pkgUnit, isRoot bool, results map[*analysis.Analyzer]any, facts []cachedFact) *diskEntry {
	entry := &diskEntry{Facts: facts}
	if isRoot {
		entry.HasRoot = true
		for _, a := range reportAnalyzers {
			entry.Root.addRoot(p, results[a])
		}
	}
	if p.PkgPath == constrainPath {
		entry.Problems = checkConstrainFiles(u.fset, u.files)
	}
	if cres, ok := results[contract.Analyzer].(*contract.Result); ok {
		for fn, ct := range cres.Contracts {
			if ct.Trusted == "" || fn.Pkg() != u.pkg {
				continue
			}
			it := trustedItem(u.fset, fn, ct.Trusted)
			switch {
			case fn.Signature().Recv() != nil:
				entry.MethodTrusted = append(entry.MethodTrusted, it)
			case fn.Exported():
				entry.DirectTrusted = append(entry.DirectTrusted, it)
			case isRoot:
				entry.Root.Trusted = append(entry.Root.Trusted, it)
			}
		}
		for tn, tc := range cres.Types {
			if tc.Where != nil && tn.Pkg() == u.pkg {
				entry.Refinements = append(entry.Refinements, refinementItem(u.fset, tn, tc.Where.Pred.Src))
			}
		}
	}
	return entry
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

type importerFunc func(path string) (*types.Package, error)

func (f importerFunc) Import(path string) (*types.Package, error) { return f(path) }

// loadUnit returns the typed syntax for p, parsing and type-checking
// p.CompiledGoFiles in an isolated FileSet and package map when p.Syntax was
// omitted under report.LoadMode.
func loadUnit(p *packages.Package) (*pkgUnit, error) {
	if p.Syntax != nil {
		return &pkgUnit{fset: p.Fset, files: p.Syntax, pkg: p.Types, info: p.TypesInfo}, nil
	}
	fset := token.NewFileSet()
	files := make([]*ast.File, 0, len(p.CompiledGoFiles))
	for _, filename := range p.CompiledGoFiles {
		f, err := parser.ParseFile(fset, filename, nil, parser.AllErrors|parser.ParseComments)
		if err != nil {
			return nil, err
		}
		files = append(files, f)
	}

	imports := make(map[string]*types.Package, len(p.Imports))
	importer := importerFunc(func(importPath string) (*types.Package, error) {
		if importPath == "unsafe" {
			return types.Unsafe, nil
		}
		dep, ok := p.Imports[importPath]
		if !ok {
			return nil, fmt.Errorf("can't resolve import %q in %s", importPath, p.PkgPath)
		}
		if tpkg, ok := imports[dep.PkgPath]; ok && tpkg.Complete() {
			return tpkg, nil
		}
		if dep.ExportFile == "" {
			return nil, fmt.Errorf("missing export data for %s (imported by %s)", dep.PkgPath, p.PkgPath)
		}
		ef, err := os.Open(dep.ExportFile)
		if err != nil {
			return nil, err
		}
		defer ef.Close()
		r, err := gcexportdata.NewReader(ef)
		if err != nil {
			return nil, fmt.Errorf("reading %s: %w", dep.ExportFile, err)
		}
		return gcexportdata.Read(r, fset, imports, dep.PkgPath)
	})

	var goVersion string
	if p.Module != nil && p.Module.GoVersion != "" {
		goVersion = "go" + strings.TrimPrefix(p.Module.GoVersion, "go")
	}
	tc := &types.Config{Importer: importer, Sizes: p.TypesSizes, GoVersion: goVersion}
	info := &types.Info{
		Types:        make(map[ast.Expr]types.TypeAndValue),
		Defs:         make(map[*ast.Ident]types.Object),
		Uses:         make(map[*ast.Ident]types.Object),
		Implicits:    make(map[ast.Node]types.Object),
		Instances:    make(map[*ast.Ident]types.Instance),
		Scopes:       make(map[ast.Node]*types.Scope),
		Selections:   make(map[*ast.SelectorExpr]*types.Selection),
		FileVersions: make(map[*ast.File]string),
	}
	pkg := types.NewPackage(p.PkgPath, p.Name)
	if err := types.NewChecker(tc, fset, pkg, info).Files(files); err != nil {
		return nil, err
	}
	return &pkgUnit{fset: fset, files: files, pkg: pkg, info: info, imports: imports}, nil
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
