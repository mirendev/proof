package contract

import (
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/analysis"
)

// Refinement is a named type's Where: bounds on each value of the type, or on
// a string's length, by constants. Pred has one case, and every Diff in it
// relates an atom of slot 0, with no path, to Zero.
type Refinement struct {
	Pred Pred
}

// Bounds returns the refinement's bounds on the value (kind Value) or the
// length (kind Len): lo <= atom when hasLo, atom <= hi when hasHi.
func (r *Refinement) Bounds(kind AtomKind) (lo int64, hasLo bool, hi int64, hasHi bool) {
	for _, d := range r.Pred.Cases[0].Diffs {
		switch {
		case d.X.Kind == kind && d.Y.Kind == Zero: // atom <= C
			if !hasHi || d.C < hi {
				hi, hasHi = d.C, true
			}
		case d.X.Kind == Zero && d.Y.Kind == kind: // -atom <= C
			if l := -d.C; !hasLo || l > lo {
				lo, hasLo = l, true
			}
		}
	}
	return lo, hasLo, hi, hasHi
}

// Refinement returns the Where of t, a named type of this package or a
// dependency, or nil.
func (r *Result) Refinement(t types.Type) *Refinement {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok {
		return nil
	}
	if tc := r.Types[n.Obj()]; tc != nil {
		return tc.Where
	}
	return nil
}

// whereRule reads constrain.Where(func(v T) bool { ... }), where T is a named
// integer or string type declared in this package.
func whereRule(pass *analysis.Pass, res *Result, call *ast.CallExpr) {
	lit := predicate(pass, res, call)
	if lit == nil {
		return
	}
	param := pass.TypesInfo.TypeOf(lit).(*types.Signature).Params().At(0)
	named, ok := types.Unalias(param.Type()).(*types.Named)
	if !ok || named.Obj().Pkg() != pass.Pkg || named.TypeParams().Len() > 0 {
		pass.Reportf(lit.Pos(), "constrain.Where needs a named type declared in this package, without type parameters")
		return
	}
	b, ok := named.Underlying().(*types.Basic)
	str := ok && b.Info()&types.IsString != 0
	if !ok || (b.Info()&types.IsInteger == 0 && !str) {
		pass.Reportf(lit.Pos(), "constrain.Where refines integer and string types, and %s is %s", named.Obj().Name(), named.Underlying())
		return
	}
	p, ok := compilePred(pass, nil, lit, func(v *types.Var) (Slot, bool) { return Slot{}, v == param })
	if !ok {
		return
	}
	shape := "constrain.Where needs bounds by constants on the value, or on len of a string, joined with &&"
	if len(p.Cases) != 1 || len(p.Cases[0].Nils) > 0 || len(p.Cases[0].Mods) > 0 {
		pass.Reportf(lit.Pos(), "%s", shape)
		return
	}
	for _, d := range p.Cases[0].Diffs {
		atom := d.X
		if atom.Kind == Zero {
			atom = d.Y
		}
		want := Value
		if str {
			want = Len
		}
		if (d.X.Kind == Zero) == (d.Y.Kind == Zero) || atom.Kind != want || len(atom.Path) > 0 {
			pass.Reportf(lit.Pos(), "%s", shape)
			return
		}
		// A zero value has value and length 0, so it meets d when 0 - 0 <= C.
		if d.C < 0 {
			pass.Reportf(lit.Pos(), "the zero value of %s doesn't meet %s, and Go makes zero values without a conversion", named.Obj().Name(), p.Src)
			return
		}
	}
	tc := res.Types[named.Obj()]
	if tc == nil {
		tc = &TypeContract{}
		res.Types[named.Obj()] = tc
	}
	if tc.Where != nil {
		pass.Reportf(call.Pos(), "%s already has a constrain.Where", named.Obj().Name())
		return
	}
	tc.Where = &Refinement{Pred: p}
}
