// Package obligations proves that callers establish their callees' Requires,
// that every return meets the function's Ensures, and that a NoPanic function
// has no implicit panic: an index or slice out of range, a division by zero, a
// negative shift, a nil dereference or a write to a nil map.
//
// The prover in passes/internal/prove does the work. A goal that it can't
// prove is an error, so a function either proves its obligations or states
// what it relies on.
package obligations

import (
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/internal/prove"
)

var Analyzer = &analysis.Analyzer{
	Name:     "obligations",
	Doc:      "prove Requires at each call, Ensures at each return, and that NoPanic functions have no implicit panics",
	Requires: []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer, effects.Infer},
	Run:      run,
}

func run(pass *analysis.Pass) (any, error) {
	cres := pass.ResultOf[contract.Analyzer].(*contract.Result)
	infs := pass.ResultOf[effects.Infer].(*effects.Inferences)
	p := prove.New(pass, cres, func(fn *types.Func) bool { return infs.Effects(fn)&contract.NoWrite != 0 }, infs.Requires)
	for _, fn := range pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA).SrcFuncs {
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
		for _, d := range p.Check(fn, own, noPanic, terminates) {
			pass.Reportf(d.Pos, "%s", d.Msg)
		}
	}
	return nil, nil
}
