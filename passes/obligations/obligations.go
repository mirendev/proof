// Package obligations proves that callers establish their callees' Requires,
// that every return meets the function's Ensures, and that a NoPanic function
// has no implicit panic: an index or slice out of range, a division by zero, a
// negative shift, a nil dereference or a write to a nil map. A NoOverflow
// function's integer operations and conversions must not wrap.
//
// The prover in passes/internal/prove does the work. A goal that it can't
// prove is an error, so a function either proves its obligations or states
// what it relies on.
package obligations

import (
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/internal/prove"
)

var Analyzer = &analysis.Analyzer{
	Name:     "obligations",
	Doc:      "prove Requires at each call, Ensures at each return, that NoPanic functions have no implicit panics, and that NoOverflow functions don't wrap",
	Requires: []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer, effects.Infer},
	Run:      run,
}

func run(pass *analysis.Pass) (any, error) {
	cres := pass.ResultOf[contract.Analyzer].(*contract.Result)
	infs := pass.ResultOf[effects.Infer].(*effects.Inferences)
	p := prove.New(pass, cres, infs)
	generics(pass, cres)
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	// The package's init function runs the initializers of package-level
	// variables, which can call functions with Requires and make refined
	// values too.
	if init := ssaRes.Pkg.Func("init"); init != nil {
		for _, d := range p.Check(init, nil, false, false, false) {
			pass.Reportf(d.Pos, "%s", d.Msg)
		}
	}
	for _, fn := range ssaRes.SrcFuncs {
		if lit, ok := fn.Syntax().(*ast.FuncLit); ok && cres.Predicates[lit] {
			continue
		}
		top := fn
		for top.Parent() != nil {
			top = top.Parent()
		}
		obj, _ := top.Object().(*types.Func)
		c := cres.Contracts[obj]
		if c != nil && c.Trusted != "" {
			continue
		}
		own := c
		if fn != top {
			own = nil
		}
		noPanic := c != nil && c.Effects&contract.NoPanic != 0
		terminates := c != nil && c.Effects&contract.Terminates != 0
		noOverflow := c != nil && c.Effects&contract.NoOverflow != 0
		for _, d := range p.Check(fn, own, noPanic, terminates, noOverflow) {
			pass.Reportf(d.Pos, "%s", d.Msg)
		}
	}
	return nil, nil
}

// generics reports each instantiation of a generic function, or of a generic
// type with methods, with a refined type argument. Generic code isn't checked
// against a Where, so it could make a value that breaks one, except for the
// standard library generics that only move values.
func generics(pass *analysis.Pass, cres *contract.Result) {
	type finding struct {
		pos token.Pos
		msg string
	}
	var out []finding
	for id, inst := range pass.TypesInfo.Instances {
		obj := pass.TypesInfo.Uses[id]
		if obj == nil || obj.Pkg() != nil && obj.Pkg().Path() == "miren.dev/proof/constrain" || contract.KeepsValues(obj) {
			continue
		}
		if tn, ok := obj.(*types.TypeName); ok {
			if n, ok := tn.Type().(*types.Named); !ok || n.NumMethods() == 0 {
				continue
			}
		}
		for i := range inst.TypeArgs.Len() {
			if n := refinedIn(cres, inst.TypeArgs.At(i)); n != nil {
				out = append(out, finding{id.Pos(), obj.Name() + " is generic, and nothing checks that it keeps " + n.Obj().Name() + "'s refinement " + cres.Refinement(n).Pred.Src})
				break
			}
		}
	}
	slices.SortFunc(out, func(a, b finding) int { return cmp.Compare(a.pos, b.pos) })
	for _, f := range out {
		pass.Reportf(f.pos, "%s", f.msg)
	}
}

// refinedIn returns a refined type that t is or holds, or nil.
func refinedIn(cres *contract.Result, t types.Type) *types.Named {
	switch t := types.Unalias(t).(type) {
	case *types.Named:
		if cres.Refinement(t) != nil {
			return t
		}
		for a := range t.TypeArgs().Types() {
			if n := refinedIn(cres, a); n != nil {
				return n
			}
		}
	case *types.Pointer:
		return refinedIn(cres, t.Elem())
	case *types.Slice:
		return refinedIn(cres, t.Elem())
	case *types.Array:
		return refinedIn(cres, t.Elem())
	case *types.Chan:
		return refinedIn(cres, t.Elem())
	case *types.Map:
		if n := refinedIn(cres, t.Key()); n != nil {
			return n
		}
		return refinedIn(cres, t.Elem())
	case *types.Struct:
		for f := range t.Fields() {
			if n := refinedIn(cres, f.Type()); n != nil {
				return n
			}
		}
	case *types.Signature:
		for _, tup := range []*types.Tuple{t.Params(), t.Results()} {
			for v := range tup.Variables() {
				if n := refinedIn(cres, v.Type()); n != nil {
					return n
				}
			}
		}
	}
	return nil
}
