package contract

import (
	"go/ast"
	"go/types"
	"path"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
)

// An ErrKind is one kind of error: a package-level sentinel variable, or a
// named error type or a pointer to one.
type ErrKind struct {
	Pkg, Name string
	Var       bool // a sentinel variable, rather than a type
	Ptr       bool // a pointer to the named type
	// Wraps marks a kind that errors.Is or errors.As may see through to
	// other errors: a type with an Is, As or Unwrap method, or a sentinel
	// whose value isn't a plain errors.New error.
	Wraps bool
	// Wrapped marks an error that fmt.Errorf's %w or errors.Join wrapped,
	// which errors.Is finds but == doesn't. A Fails clause never sets it.
	Wrapped bool
}

func (k ErrKind) String() string {
	name := path.Base(k.Pkg) + "." + k.Name
	switch {
	case k.Pkg == "errors" && k.Name == "errorString" && !k.Var:
		name = "an errors.New error"
	case k.Ptr && !k.Var:
		name = "*" + name
	}
	if k.Wrapped {
		name += " (wrapped)"
	}
	return name
}

// Same reports whether k and o are the same kind, whatever their Wraps and
// Wrapped.
func (k ErrKind) Same(o ErrKind) bool {
	return k.Pkg == o.Pkg && k.Name == o.Name && k.Var == o.Var && k.Ptr == o.Ptr
}

func (k ErrKind) key() string {
	s := k.Pkg + "." + k.Name + "/"
	if k.Var {
		s += "v"
	}
	if k.Ptr {
		s += "p"
	}
	if k.Wrapped {
		s += "w"
	}
	return s
}

// SortKinds sorts kinds and drops repeats.
func SortKinds(ks []ErrKind) []ErrKind {
	slices.SortFunc(ks, func(a, b ErrKind) int { return strings.Compare(a.key(), b.key()) })
	return slices.CompactFunc(ks, func(a, b ErrKind) bool { return a.key() == b.key() })
}

// KindOfType returns the kind of an error value whose dynamic type is t.
func KindOfType(t types.Type) (ErrKind, bool) {
	u, ptr := types.Unalias(t), false
	if p, ok := u.(*types.Pointer); ok {
		u, ptr = types.Unalias(p.Elem()), true
	}
	named, ok := u.(*types.Named)
	if !ok || named.Obj().Pkg() == nil {
		return ErrKind{}, false
	}
	k := ErrKind{Pkg: named.Obj().Pkg().Path(), Name: named.Obj().Name(), Ptr: ptr}
	ms := types.NewMethodSet(t)
	for _, m := range []string{"Is", "As", "Unwrap"} {
		k.Wraps = k.Wraps || ms.Lookup(nil, m) != nil
	}
	return k, true
}

// IsError reports whether t is the error interface.
func IsError(t types.Type) bool {
	return types.Identical(t, types.Universe.Lookup("error").Type())
}

// readFails reads constrain.Fails(errs...), whose arguments are sentinel
// variables and typed values such as (*PathError)(nil) or MyError{}.
func readFails(pass *analysis.Pass, sig *types.Signature, c *Contract, call *ast.CallExpr) {
	if n := sig.Results().Len(); n == 0 || !IsError(sig.Results().At(n-1).Type()) {
		pass.Reportf(call.Pos(), "constrain.Fails needs a function whose last result is an error")
		return
	}
	if c.HasFails {
		pass.Reportf(call.Pos(), "the function already has a constrain.Fails")
		return
	}
	c.HasFails = true
	for _, arg := range call.Args {
		k, ok := failsArg(pass.TypesInfo, ast.Unparen(arg))
		if !ok {
			pass.Reportf(arg.Pos(), "constrain.Fails needs sentinel variables, such as ErrNotFound, and typed values, such as (*PathError)(nil)")
			continue
		}
		if slices.ContainsFunc(c.Fails, k.Same) {
			pass.Reportf(arg.Pos(), "constrain.Fails lists %v twice", k)
			continue
		}
		c.Fails = append(c.Fails, k)
	}
	c.Fails = SortKinds(c.Fails)
}

func failsArg(info *types.Info, e ast.Expr) (ErrKind, bool) {
	switch e := e.(type) {
	case *ast.Ident, *ast.SelectorExpr:
		id, _ := e.(*ast.Ident)
		if sel, ok := e.(*ast.SelectorExpr); ok {
			id = sel.Sel
		}
		v, ok := info.Uses[id].(*types.Var)
		if !ok || v.Pkg() == nil || v.Parent() != v.Pkg().Scope() {
			return ErrKind{}, false
		}
		return ErrKind{Pkg: v.Pkg().Path(), Name: v.Name(), Var: true}, true
	case *ast.CallExpr:
		if tv := info.Types[e.Fun]; !tv.IsType() || len(e.Args) != 1 {
			return ErrKind{}, false
		}
		av := info.Types[e.Args[0]]
		if !av.IsNil() && av.Value == nil {
			return ErrKind{}, false
		}
		return KindOfType(info.TypeOf(e))
	case *ast.CompositeLit:
		return KindOfType(info.TypeOf(e))
	}
	return ErrKind{}, false
}
