package contract

import (
	"go/ast"
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis"
)

// readTakes reads constrain.Takes(p), where p is a parameter or the
// receiver of a reference type.
func readTakes(pass *analysis.Pass, sig *types.Signature, c *Contract, call *ast.CallExpr) {
	id, _ := ast.Unparen(call.Args[0]).(*ast.Ident)
	v, _ := pass.TypesInfo.Uses[id].(*types.Var)
	var slot Slot
	ok := v != nil
	if ok {
		slot, ok = params(sig)(v)
	}
	if !ok {
		pass.Reportf(call.Args[0].Pos(), "constrain.Takes needs a parameter or the receiver")
		return
	}
	if !Reference(v.Type()) {
		pass.Reportf(call.Args[0].Pos(), "constrain.Takes needs a parameter of pointer, slice, map, channel or interface type, and %s is %s", v.Name(), v.Type())
		return
	}
	if slices.Contains(c.Takes, slot.Index) {
		pass.Reportf(call.Pos(), "constrain.Takes names %s twice", v.Name())
		return
	}
	c.Takes = append(c.Takes, slot.Index)
	slices.Sort(c.Takes)
}

// readBorrowed reads constrain.Borrowed(), which needs a method with a
// result that can borrow: a slice, pointer or map.
func readBorrowed(pass *analysis.Pass, sig *types.Signature, c *Contract, call *ast.CallExpr) {
	if sig.Recv() == nil {
		pass.Reportf(call.Pos(), "constrain.Borrowed needs a method, whose results borrow from its receiver")
		return
	}
	for r := range sig.Results().Variables() {
		if Borrows(r.Type()) {
			c.Borrowed = true
			return
		}
	}
	pass.Reportf(call.Pos(), "constrain.Borrowed needs a result of slice, pointer or map type")
}

// Reference reports whether a value of type t refers to memory that other
// copies of it share.
func Reference(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface:
		return true
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	}
	return false
}

// Borrows reports whether a result of type t can be a view into memory its
// receiver owns.
func Borrows(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map:
		return true
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	}
	return false
}
