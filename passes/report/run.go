package report

import (
	"fmt"
	"go/types"
	"os"
	"reflect"
	"runtime"
	"sync"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/packages"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/needs"
)

type objectFactKey struct {
	obj types.Object
	typ reflect.Type
}

// Run analyzes pkgs and returns their report. Unlike checker.Analyze, it
// analyzes packages bottom-up with bounded concurrency, keeps each package's
// own exported facts once instead of copying transitive fact maps, and
// releases each finished package's analyzer results, syntax, and type info
// immediately so large repositories fit in memory.
func Run(pkgs []*packages.Package) (*Report, error) {
	rootAnalyzers := []*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}
	if err := analysis.Validate(rootAnalyzers); err != nil {
		return nil, err
	}
	rootOrder := topoAnalyzers(rootAnalyzers)
	var factRoots []*analysis.Analyzer
	for _, a := range rootOrder {
		if len(a.FactTypes) > 0 {
			factRoots = append(factRoots, a)
		}
	}
	depOrder := topoAnalyzers(factRoots)

	analyzerIdx := make(map[*analysis.Analyzer]int, len(rootOrder))
	for i, a := range rootOrder {
		analyzerIdx[a] = i
	}

	// Check constrain bodies before any package's Syntax is released.
	problems := checkConstrain(pkgs)

	var all []*packages.Package
	pkgID := map[*packages.Package]int{}
	pkgByTypes := map[*types.Package]*packages.Package{}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		pkgID[p] = len(all)
		all = append(all, p)
		if p.Types != nil {
			pkgByTypes[p.Types] = p
		}
	})

	isRoot := make([]bool, len(all))
	for _, p := range pkgs {
		isRoot[pkgID[p]] = true
	}

	// Build package DAG edges (dependencies -> dependents).
	inDegree := make([]int, len(all))
	dependents := make([][]int, len(all))
	directImports := make([]map[*packages.Package]bool, len(all))
	for id, p := range all {
		seen := make(map[*packages.Package]bool, len(p.Imports))
		for _, dep := range p.Imports {
			if seen[dep] {
				continue
			}
			seen[dep] = true
			depID := pkgID[dep]
			dependents[depID] = append(dependents[depID], id)
		}
		directImports[id] = seen
		inDegree[id] = len(seen)
	}

	// Per-(analyzer, package) own exported facts. A package writes only its
	// own slot before releasing its dependents via the scheduler mutex, so
	// reads of finished dependencies' slots need no lock.
	objFacts := make([][]map[objectFactKey]analysis.Fact, len(rootOrder))
	pkgFacts := make([][]map[reflect.Type]analysis.Fact, len(rootOrder))
	for i, a := range rootOrder {
		if len(a.FactTypes) > 0 {
			objFacts[i] = make([]map[objectFactKey]analysis.Fact, len(all))
			pkgFacts[i] = make([]map[reflect.Type]analysis.Fact, len(all))
		}
	}

	var (
		mu       sync.Mutex
		col      collector
		firstErr error
		ready    []int
		pending  = len(all)
	)
	col.r.Problems = problems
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
		if p.Errors == nil && (p.Name == "" || p.PkgPath == "" || p.Types == nil || p.Fset == nil || p.TypesSizes == nil) {
			return fmt.Errorf("packages must be loaded with packages.LoadAllSyntax mode")
		}
		mod := &analysis.Module{}
		if p.Module != nil {
			mod = toAnalysisModule(p.Module)
		}
		results := make(map[*analysis.Analyzer]any, len(order))
		var trans map[*packages.Package]bool
		getTrans := func() map[*packages.Package]bool {
			if trans != nil {
				return trans
			}
			trans = map[*packages.Package]bool{}
			var walk func(*packages.Package)
			walk = func(q *packages.Package) {
				for _, dep := range q.Imports {
					if !trans[dep] {
						trans[dep] = true
						walk(dep)
					}
				}
			}
			walk(p)
			return trans
		}

		for _, a := range order {
			if p.IllTyped && !a.RunDespiteErrors {
				return fmt.Errorf("%s@%s: analysis skipped due to errors in package", a.Name, p.PkgPath)
			}
			ai := analyzerIdx[a]
			inputs := make(map[*analysis.Analyzer]any, len(a.Requires))
			for _, req := range a.Requires {
				inputs[req] = results[req]
			}
			localObj := map[objectFactKey]analysis.Fact{}
			localPkg := map[reflect.Type]analysis.Fact{}
			hasFacts := len(a.FactTypes) > 0

			pass := &analysis.Pass{
				Analyzer:     a,
				Fset:         p.Fset,
				Files:        p.Syntax,
				OtherFiles:   p.OtherFiles,
				IgnoredFiles: p.IgnoredFiles,
				Pkg:          p.Types,
				TypesInfo:    p.TypesInfo,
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
					if obj.Pkg() == p.Types {
						if v, ok := localObj[objectFactKey{obj, typ}]; ok {
							reflect.ValueOf(ptr).Elem().Set(reflect.ValueOf(v).Elem())
							return true
						}
						return false
					}
					dep := pkgByTypes[obj.Pkg()]
					if dep == nil {
						return false
					}
					if directImports[id][dep] {
						if !exportedFrom(obj, dep.Types) {
							return false
						}
					} else if !getTrans()[dep] || !exportedFrom(obj, nil) {
						return false
					}
					m := objFacts[ai][pkgID[dep]]
					if v, ok := m[objectFactKey{obj, typ}]; ok {
						reflect.ValueOf(ptr).Elem().Set(reflect.ValueOf(v).Elem())
						return true
					}
					return false
				},
				ExportObjectFact: func(obj types.Object, fact analysis.Fact) {
					if obj.Pkg() != p.Types {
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
					for dep := range getTrans() {
						m := objFacts[ai][pkgID[dep]]
						if len(m) == 0 {
							continue
						}
						direct := directImports[id][dep]
						for k, v := range m {
							if direct || exportedFrom(k.obj, nil) {
								out = append(out, analysis.ObjectFact{Object: k.obj, Fact: v})
							}
						}
					}
					return out
				},
				ImportPackageFact: func(pkg *types.Package, ptr analysis.Fact) bool {
					if pkg == nil {
						panic("nil package")
					}
					if !hasFacts {
						return false
					}
					typ := factType(ptr)
					if pkg == p.Types {
						if v, ok := localPkg[typ]; ok {
							reflect.ValueOf(ptr).Elem().Set(reflect.ValueOf(v).Elem())
							return true
						}
						return false
					}
					dep := pkgByTypes[pkg]
					if dep == nil || !getTrans()[dep] {
						return false
					}
					if v, ok := pkgFacts[ai][pkgID[dep]][typ]; ok {
						reflect.ValueOf(ptr).Elem().Set(reflect.ValueOf(v).Elem())
						return true
					}
					return false
				},
				ExportPackageFact: func(fact analysis.Fact) {
					localPkg[factType(fact)] = fact
				},
				AllPackageFacts: func() []analysis.PackageFact {
					if !hasFacts {
						return nil
					}
					var out []analysis.PackageFact
					for _, v := range localPkg {
						out = append(out, analysis.PackageFact{Package: p.Types, Fact: v})
					}
					for dep := range getTrans() {
						for _, v := range pkgFacts[ai][pkgID[dep]] {
							out = append(out, analysis.PackageFact{Package: dep.Types, Fact: v})
						}
					}
					return out
				},
			}

			res, err := a.Run(pass)
			pass.ExportObjectFact = nil
			pass.ExportPackageFact = nil
			if err != nil {
				return fmt.Errorf("%s@%s: %w", a.Name, p.PkgPath, err)
			}
			results[a] = res

			if hasFacts {
				if len(localObj) > 0 {
					kept := make(map[objectFactKey]analysis.Fact)
					for k, v := range localObj {
						if exportedFrom(k.obj, p.Types) {
							kept[k] = v
						}
					}
					if len(kept) > 0 {
						objFacts[ai][id] = kept
					}
				}
				if len(localPkg) > 0 {
					pkgFacts[ai][id] = localPkg
				}
			}
		}

		if isRoot[id] {
			mu.Lock()
			for _, a := range rootAnalyzers {
				col.add(p, results[a])
			}
			mu.Unlock()
		}

		// Release ASTs and type maps once this package's analyzers finish;
		// downstream packages need only p.Types and exported facts.
		p.Syntax = nil
		p.TypesInfo = nil
		return nil
	}

	workers := runtime.GOMAXPROCS(0)
	if workers < 1 {
		workers = 1
	}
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
		return nil, firstErr
	}
	return col.finish(), nil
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
