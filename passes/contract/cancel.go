package contract

import (
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/analysis"
)

// readCancelable reads constrain.Cancelable(ctx), where ctx is a parameter
// of type context.Context.
func readCancelable(pass *analysis.Pass, sig *types.Signature, c *Contract, call *ast.CallExpr) {
	id, _ := ast.Unparen(call.Args[0]).(*ast.Ident)
	v, _ := pass.TypesInfo.Uses[id].(*types.Var)
	var slot Slot
	ok := v != nil
	if ok {
		slot, ok = params(sig)(v)
	}
	if !ok || !IsContext(v.Type()) {
		pass.Reportf(call.Args[0].Pos(), "constrain.Cancelable needs a parameter of type context.Context")
		return
	}
	if c.Cancelable != 0 {
		pass.Reportf(call.Pos(), "a function can name only one constrain.Cancelable context")
		return
	}
	c.Cancelable = slot.Index + 1
}

// IsContext reports whether t is context.Context.
func IsContext(t types.Type) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "Context"
}
