package contract

import (
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/analysis"
)

// releaseRule reads constrain.MustRelease(x.M, ...), where x is a variable
// of this block whose type is a type declared in this package, or a pointer
// to one, and each M is a method that releases it.
func releaseRule(pass *analysis.Pass, res *Result, decl *ast.FuncDecl, call *ast.CallExpr) {
	var v *types.Var
	var methods []string
	for _, arg := range call.Args {
		sel, ok := ast.Unparen(arg).(*ast.SelectorExpr)
		var x *types.Var
		if ok {
			id, _ := ast.Unparen(sel.X).(*ast.Ident)
			x, _ = pass.TypesInfo.Uses[id].(*types.Var)
			s := pass.TypesInfo.Selections[sel]
			if x == nil || x.Pos() < decl.Body.Pos() || x.Pos() >= decl.Body.End() || s == nil || s.Kind() != types.MethodVal {
				x = nil
			}
		}
		if x == nil || v != nil && x != v {
			pass.Reportf(arg.Pos(), "constrain.MustRelease needs methods of one variable declared in this block, as in tx.Commit, tx.Rollback")
			return
		}
		v = x
		methods = append(methods, sel.Sel.Name)
	}
	if v == nil {
		pass.Reportf(call.Pos(), "constrain.MustRelease needs at least one method that releases the value")
		return
	}
	t, ptr := types.Unalias(v.Type()), false
	if p, ok := t.(*types.Pointer); ok {
		t, ptr = types.Unalias(p.Elem()), true
	}
	named, ok := t.(*types.Named)
	if !ok || named.Obj().Pkg() != pass.Pkg || named.TypeParams().Len() > 0 {
		pass.Reportf(call.Args[0].Pos(), "constrain.MustRelease needs a type declared in this package, or a pointer to one, without type parameters")
		return
	}
	tc := res.Types[named.Obj()]
	if tc == nil {
		tc = &TypeContract{}
		res.Types[named.Obj()] = tc
	}
	if tc.Release != nil {
		pass.Reportf(call.Pos(), "%s already has a constrain.MustRelease", named.Obj().Name())
		return
	}
	tc.Release = &Release{Ptr: ptr, Methods: methods}
}
