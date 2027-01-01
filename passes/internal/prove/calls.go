package prove

import (
	"go/constant"
	"go/token"
	"go/types"
	"math"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

// A predCall is a call of a pure method that a predicate reads, such as
// r.Len(): a method without arguments whose integer result depends only on
// memory, since it promises NoWrite, NoPanic and Terminates. Its result is a
// term like a field read, so two calls on the same receiver in the same
// memory state are the same term, and a call in code is the same term as the
// predicate's call where the states agree.
type predCall struct {
	fn     *types.Func
	recv   ref   // the receiver the method takes
	args   []ref // the arguments
	result ref
	ver    memVer
	// deref is the pointer that the call dereferences to pass a value
	// receiver, which must not be nil; or the zero ref.
	deref ref
	// bounds keeps each argument like i+1 within its parameter's type,
	// since the predicate means the integer i+1, which must fit.
	bounds []goal
}

// slot reads the method's own predicates: its receiver, arguments and
// result.
func (pc *predCall) slot(s contract.Slot) (ref, bool) {
	switch {
	case s.Result && s.Index == 0:
		return pc.result, true
	case s.Result:
		return ref{}, false
	case s.Index == 0:
		return pc.recv, true
	case s.Index <= len(pc.args):
		return pc.args[s.Index-1], true
	}
	return ref{}, false
}

// key returns what identifies the call's arguments. Constants are equal by
// value, though go/ssa makes a new one for each use.
func (a *analyzer) key(args []ref) []callArg {
	out := make([]callArg, len(args))
	for i, r := range args {
		if isInteger(r.typ()) || isBool(r.typ()) {
			if l, ok := a.argLin(r); ok {
				out[i] = callArg{t: l.t, k: l.k}
				continue
			}
		}
		if c, ok := r.v.(*ssa.Const); ok {
			out[i] = callArg{konst: "nil"}
			if c.Value != nil {
				out[i].konst = c.Value.ExactString()
			}
			continue
		}
		out[i] = callArg{t: term{contract.Value, r}}
	}
	return out
}

// argLin reads an integer argument as a term plus a constant, seeing
// through + and - of a constant, so that i+1 computed in code and i+1 in a
// predicate are the same argument. Where i+1 wraps in code the two differ,
// but the predicate's call is then invalid, since it needs i+1 to fit.
func (a *analyzer) argLin(r ref) (lin, bool) {
	if b, ok := r.v.(*ssa.BinOp); ok && (b.Op == token.ADD || b.Op == token.SUB) && isInteger(b.Type()) {
		x, k := b.X, a.constOf(b.Y)
		if k == nil && b.Op == token.ADD {
			x, k = b.Y, a.constOf(b.X)
		}
		if k != nil {
			n, ok := *k, true
			if b.Op == token.SUB {
				n, ok = sub(0, n)
			}
			if l, ok2 := a.argLin(a.canon(x)); ok && ok2 {
				return l.plus(n)
			}
		}
	}
	return a.linRef(r)
}

func (a *analyzer) newCall(fn *types.Func, recv ref, args []ref, ver memVer) *predCall {
	return &predCall{fn: fn, recv: recv, args: args, ver: ver, result: a.mem.call(recv, fn, a.key(args), ver)}
}

// pureMethod reports whether a predicate may read fn's result as a term.
func (a *analyzer) pureMethod(fn *types.Func) bool {
	sig := fn.Signature()
	if sig.Recv() == nil || sig.Params().Len() > contract.MaxArgs || sig.Variadic() || sig.Results().Len() != 1 || !isInteger(sig.Results().At(0).Type()) {
		return false
	}
	c := a.cres.Contracts[fn]
	need := contract.NoWrite | contract.NoPanic | contract.Terminates
	return c != nil && c.Effects&need == need
}

// pureCall returns the call of a pure method that x is, or nil.
func (a *analyzer) pureCall(x *ssa.Call) *predCall {
	if x.Call.IsInvoke() || len(x.Call.Args) == 0 {
		return nil
	}
	callee := x.Call.StaticCallee()
	if callee == nil {
		return nil
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok || !a.pureMethod(obj.Origin()) {
		return nil
	}
	var args []ref
	for _, v := range x.Call.Args[1:] {
		args = append(args, a.canon(v))
	}
	return a.newCall(obj.Origin(), a.canon(x.Call.Args[0]), args, a.mem.before[x])
}

// callAtom reads at, a call of a method on r, in state ver. A value method
// on a pointer reads the value it points to, as a call does. Calls aren't
// read inside a called method's own predicates, which keeps the expansion
// of their contracts to one level.
func (a *analyzer) callAtom(r ref, at contract.Atom, slot slotRef, ver memVer) (*predCall, bool) {
	name := at.Method
	if a.callDepth > 0 {
		return nil, false
	}
	t := r.typ()
	elem, ptr := t, false
	if p, ok := t.Underlying().(*types.Pointer); ok {
		elem, ptr = p.Elem(), true
	}
	n, ok := types.Unalias(elem).(*types.Named)
	if !ok {
		return nil, false
	}
	obj, index, _ := types.LookupFieldOrMethod(t, false, n.Obj().Pkg(), name)
	fn, ok := obj.(*types.Func)
	if !ok || len(index) != 1 {
		return nil, false
	}
	fn = fn.Origin()
	if !a.pureMethod(fn) {
		return nil, false
	}
	sig := fn.Signature()
	if len(at.Args) != sig.Params().Len() {
		return nil, false
	}
	var args []ref
	var bounds []goal
	for i, arg := range at.Args {
		param := sig.Params().At(i).Type()
		r, ok := a.argRef(arg, param, slot, ver)
		if !ok {
			return nil, false
		}
		args = append(args, r)
		if arg.Const || arg.K == 0 {
			continue
		}
		l, ok := a.linRef(r)
		if !ok {
			return nil, false
		}
		// The argument has the parameter's type, so adding k > 0 can pass
		// only the maximum, and k < 0 only the minimum. A 64-bit unsigned
		// maximum doesn't fit, so MaxInt64 stands in, which is stricter.
		min, max, hasMax := contract.Range(param, a.pass.TypesSizes)
		if !hasMax {
			max = math.MaxInt64
		}
		// The bounds are stated on the term, as t <= max - k, so that
		// their constants fit.
		t := lin{l.t, 0}
		if arg.K > 0 {
			if hi, ok := sub(max, l.k); ok {
				bounds = append(bounds, goal{t, lin{zero, hi}, 0})
			}
		} else if lo, ok := sub(min, l.k); ok {
			bounds = append(bounds, goal{lin{zero, lo}, t, 0})
		}
	}
	_, ptrRecv := sig.Recv().Type().Underlying().(*types.Pointer)
	recv, deref := r, ref{}
	switch {
	case ptrRecv && !ptr:
		return nil, false
	case !ptrRecv && ptr:
		recv, deref = a.mem.loc(r, nil, ver, elem), r
	}
	pc := a.newCall(fn, recv, args, ver)
	pc.deref, pc.bounds = deref, bounds
	return pc, true
}

// argRef reads an argument of a call in a predicate, making a constant of
// the parameter's type for a constant one.
func (a *analyzer) argRef(arg contract.Arg, param types.Type, slot slotRef, ver memVer) (ref, bool) {
	if !arg.Const {
		r, ok := slot(arg.Slot)
		if ok {
			r, ok = a.path(r, arg.Path, ver)
		}
		if !ok {
			return ref{}, false
		}
		return a.mem.offset(r, arg.K, param), true
	}
	var v constant.Value
	switch {
	case arg.Str == "nil":
	case isBool(param):
		v = constant.MakeBool(arg.Int != 0)
	case isInteger(param):
		v = constant.MakeInt64(arg.Int)
	default:
		v = constant.MakeFromLiteral(arg.Str, token.STRING, 0)
		if v.Kind() != constant.String {
			return ref{}, false
		}
	}
	return ref{v: ssa.NewConst(v, param)}, true
}

// callFacts adds what holds where the calls are valid: each method's
// Requires and Ensures, and the receivers they dereference aren't nil.
// Disjunctions among them are left out, which only weakens the facts.
func (a *analyzer) callFacts(f *facts, calls []*predCall) {
	a.callDepth++
	defer func() { a.callDepth-- }()
	for _, pc := range calls {
		if pc.deref != (ref{}) {
			f.nonNil = append(f.nonNil, pc.deref)
		}
		for _, g := range pc.bounds {
			f.le(g.x, g.y, g.c)
		}
		c := a.cres.Contracts[pc.fn]
		for _, p := range append(append([]contract.Pred{}, c.Requires...), c.Ensures...) {
			if len(p.Cases) == 1 {
				a.applyRef(f, p, pc.slot, pc.ver)
			}
		}
	}
}

// callsValid reports whether f, solved as s, shows that the calls can be
// made: their receivers aren't nil where they are dereferenced, and their
// methods' Requires hold.
func (a *analyzer) callsValid(f facts, s *solved, calls []*predCall) bool {
	a.callDepth++
	defer func() { a.callDepth-- }()
	for _, pc := range calls {
		if pc.deref != (ref{}) && !a.nonNil(f, s, pc.deref) {
			return false
		}
		for _, g := range pc.bounds {
			if !s.holds(g.x, g.y, g.c) {
				return false
			}
		}
		for _, p := range a.cres.Contracts[pc.fn].Requires {
			held := false
			for _, c := range p.Cases {
				g, goals, _, all := a.conj(c, pc.slot, pc.ver)
				if all && a.holdsAll(f, s, goals, g) {
					held = true
					break
				}
			}
			if !held {
				return false
			}
		}
	}
	return true
}

// callTerms returns the terms that the calls' methods' Requires mention, so
// that solving finds bounds on them.
func (a *analyzer) callTerms(calls []*predCall) []term {
	a.callDepth++
	defer func() { a.callDepth-- }()
	var out []term
	for _, pc := range calls {
		for _, g := range pc.bounds {
			out = append(out, g.x.t, g.y.t)
		}
		for _, p := range a.cres.Contracts[pc.fn].Requires {
			for _, c := range p.Cases {
				g, goals, _, _ := a.conj(c, pc.slot, pc.ver)
				for _, gl := range goals {
					out = append(out, gl.x.t, gl.y.t)
				}
				for _, m := range g.mods {
					out = append(out, m.t)
				}
			}
		}
	}
	return out
}
