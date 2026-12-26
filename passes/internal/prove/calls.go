package prove

import (
	"go/types"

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
	recv   ref // the receiver the method takes
	result ref
	ver    memVer
	// deref is the pointer that the call dereferences to pass a value
	// receiver, which must not be nil; or the zero ref.
	deref ref
}

// slot reads the method's own predicates: its receiver and its result.
func (pc *predCall) slot(s contract.Slot) (ref, bool) {
	if s.Index != 0 {
		return ref{}, false
	}
	if s.Result {
		return pc.result, true
	}
	return pc.recv, true
}

// pureMethod reports whether a predicate may read fn's result as a term.
func (a *analyzer) pureMethod(fn *types.Func) bool {
	sig := fn.Signature()
	if sig.Recv() == nil || sig.Params().Len() > 0 || sig.Results().Len() != 1 || !isInteger(sig.Results().At(0).Type()) {
		return false
	}
	c := a.cres.Contracts[fn]
	need := contract.NoWrite | contract.NoPanic | contract.Terminates
	return c != nil && c.Effects&need == need
}

// pureCall returns the call of a pure method that x is, or nil.
func (a *analyzer) pureCall(x *ssa.Call) *predCall {
	if x.Call.IsInvoke() || len(x.Call.Args) != 1 {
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
	recv := a.canon(x.Call.Args[0])
	ver := a.mem.before[x]
	return &predCall{fn: obj.Origin(), recv: recv, result: a.mem.call(recv, obj.Origin(), ver), ver: ver}
}

// callAtom reads the call of the method named name on r in state ver. A
// value method on a pointer reads the value it points to, as a call does.
// Calls aren't read inside a called method's own predicates, which keeps
// the expansion of their contracts to one level.
func (a *analyzer) callAtom(r ref, name string, ver memVer) (*predCall, bool) {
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
	_, ptrRecv := fn.Signature().Recv().Type().Underlying().(*types.Pointer)
	pc := &predCall{fn: fn, recv: r, ver: ver}
	switch {
	case ptrRecv && !ptr:
		return nil, false
	case !ptrRecv && ptr:
		pc.recv, pc.deref = a.mem.loc(r, nil, ver, elem), r
	}
	pc.result = a.mem.call(pc.recv, fn, ver)
	return pc, true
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
		for _, p := range a.cres.Contracts[pc.fn].Requires {
			for _, c := range p.Cases {
				_, goals, _, _ := a.conj(c, pc.slot, pc.ver)
				for _, g := range goals {
					out = append(out, g.x.t, g.y.t)
				}
			}
		}
	}
	return out
}
