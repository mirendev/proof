package contract

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/internal/ssavars"
)

// FuncsOf returns what fn's func parameters promise, by parameter index,
// from its contract or the standard library tables.
func (r *Result) FuncsOf(fn *types.Func) map[int]Effect {
	fn = fn.Origin()
	if c := r.Contracts[fn]; c != nil && c.Funcs != nil {
		return c.Funcs
	}
	if c := r.Std[fn]; c != nil {
		return c.Funcs
	}
	return nil
}

// FuncEffects reports the effects that a called func value promises, when it
// is a parameter with a Func contract, seen through variables assigned once.
// A parameter that the body reassigns is a different SSA value, so it gets
// nothing.
func (r *Result) FuncEffects(v ssa.Value) (Effect, bool) {
	isPred := func(fn *ssa.Function) bool {
		lit, ok := fn.Syntax().(*ast.FuncLit)
		return ok && r.Predicates[lit]
	}
	for {
		switch x := v.(type) {
		case *ssa.ChangeType:
			v = x.X
			continue
		case *ssa.UnOp:
			if alloc, ok := x.X.(*ssa.Alloc); ok && x.Op == token.MUL {
				if s := ssavars.Frozen(alloc, isPred); s != nil {
					v = s
					continue
				}
			}
		case *ssa.Parameter:
			fn := x.Parent()
			obj, ok := fn.Object().(*types.Func)
			if !ok || fn.Parent() != nil {
				return 0, false
			}
			c := r.Contracts[obj.Origin()]
			if c == nil {
				return 0, false
			}
			for i, p := range fn.Params {
				if p == x {
					e, ok := c.Funcs[i]
					return e, ok
				}
			}
		}
		return 0, false
	}
}

// CallPos returns where a call is in the source. go/ssa gives the call it
// makes for a range over a func no position, so that call gets the position
// of the range expression, as in for k := range seq.
func CallPos(call ssa.CallInstruction) token.Pos {
	if p := call.Pos(); p.IsValid() {
		return p
	}
	for _, arg := range call.Common().Args {
		if mc, ok := arg.(*ssa.MakeClosure); ok {
			arg = mc.Fn
		}
		if fn, ok := arg.(*ssa.Function); ok {
			if rng, ok := fn.Syntax().(*ast.RangeStmt); ok {
				return rng.X.Pos()
			}
		}
	}
	return token.NoPos
}
