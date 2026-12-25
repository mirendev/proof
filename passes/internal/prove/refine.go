package prove

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

// A refined type's Where holds for every value of the type that the code
// reads: parameters, results, fields, elements and phis. It has to be proved
// where the code makes a new value of the type from something else: a
// conversion, arithmetic, negation, slicing a string, or a constant.

// made reports whether r is a value that the code makes from other values,
// so it doesn't carry its type's Where until the prover checks it.
// Conversions that keep the value are already seen through by canon.
func made(r ref) bool {
	if r.m != nil {
		return false
	}
	switch v := r.v.(type) {
	case *ssa.BinOp, *ssa.Convert, *ssa.ChangeType, *ssa.Slice:
		return true
	case *ssa.UnOp:
		return v.Op == token.SUB || v.Op == token.XOR
	}
	return false
}

// makesRefined returns the value that instr makes of a refined type, and the
// type's Where, or nil.
func (a *analyzer) makesRefined(instr ssa.Instruction) (ssa.Value, *contract.Refinement) {
	v, ok := instr.(ssa.Value)
	if !ok || !made(ref{v: v}) {
		return nil, nil
	}
	if ct, ok := v.(*ssa.ChangeType); ok && types.Identical(ct.X.Type(), ct.Type()) {
		return nil, nil
	}
	return v, a.cres.Refinement(v.Type())
}

// pointerConv returns the refined type, and its Where, that a conversion
// between pointer types such as (*Index)(&n) changes, or nil. Such a
// conversion has no value to prove, yet lets code read through one side what
// it wrote through the other without a check.
func (a *analyzer) pointerConv(instr ssa.Instruction) (*types.Named, *contract.Refinement) {
	ct, ok := instr.(*ssa.ChangeType)
	if !ok {
		return nil, nil
	}
	px, ok1 := ct.X.Type().Underlying().(*types.Pointer)
	pv, ok2 := ct.Type().Underlying().(*types.Pointer)
	if !ok1 || !ok2 || types.Identical(px.Elem(), pv.Elem()) {
		return nil, nil
	}
	for _, t := range []types.Type{px.Elem(), pv.Elem()} {
		if rf := a.cres.Refinement(t); rf != nil {
			return types.Unalias(t).(*types.Named), rf
		}
	}
	return nil, nil
}

// refinedConst returns a constant operand of instr whose refined type's
// Where it doesn't meet. Comparisons and arithmetic don't count: comparing
// makes no value, and arithmetic's result is checked itself.
func (a *analyzer) refinedConst(instr ssa.Instruction) (*ssa.Const, *contract.Refinement) {
	if _, ok := instr.(*ssa.BinOp); ok {
		return nil, nil
	}
	for _, op := range instr.Operands(nil) {
		c, ok := (*op).(*ssa.Const)
		if !ok || c.Value == nil {
			continue // a zero value, which meets every Where
		}
		rf := a.cres.Refinement(c.Type())
		if rf == nil {
			continue
		}
		kind, n, exact := contract.Value, int64(0), false
		if c.Value.Kind() == constant.String {
			kind, n, exact = contract.Len, int64(len(constant.StringVal(c.Value))), true
		} else {
			n, exact = constant.Int64Val(constant.ToInt(c.Value))
		}
		lo, hasLo, hi, hasHi := rf.Bounds(kind)
		if !exact || hasLo && n < lo || hasHi && n > hi {
			return c, rf
		}
	}
	return nil, nil
}

// refinement proves that the value instr makes of a refined type, if any,
// meets the type's Where, and that its constant operands do.
func (a *analyzer) refinement(ctx func() facts, instr ssa.Instruction, local *facts) {
	if c, rf := a.refinedConst(instr); c != nil {
		// A store that go/ssa adds, as for variadic arguments, has no
		// position; the instruction it serves comes next.
		at := instr
		instrs := instr.Block().Instrs
		for i := slices.Index(instrs, instr) + 1; !at.Pos().IsValid() && i < len(instrs); i++ {
			at = instrs[i]
		}
		a.report(at, "constant %s doesn't meet %s's refinement %s", c.Value, typeName(c.Type()), rf.Pred.Src)
	}
	if n, rf := a.pointerConv(instr); n != nil {
		ct := instr.(*ssa.ChangeType)
		a.report(instr, "converts %s to %s, which would skip %s's refinement %s", ct.X.Type(), ct.Type(), n.Obj().Name(), rf.Pred.Src)
	}
	v, rf := a.makesRefined(instr)
	if rf == nil {
		return
	}
	kind := contract.Value
	if b, ok := v.Type().Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
		kind = contract.Len
	}
	lo, hasLo, hi, hasHi := rf.Bounds(kind)
	subject := v
	if conv, ok := v.(*ssa.Convert); ok && kind == contract.Value && !contract.Lossless(conv.X.Type(), conv.Type(), a.pass.TypesSizes) {
		// A conversion that may change the value keeps it when the operand
		// is in range of the result's type, so prove the bounds narrowed to
		// that range on the operand.
		min, max, hasMax := contract.Range(conv.Type(), a.pass.TypesSizes)
		if !hasLo || lo < min {
			lo, hasLo = min, true
		}
		if hasMax && (!hasHi || hi > max) {
			hi, hasHi = max, true
		}
		subject = conv.X
	}
	msg := fmt.Sprintf("cannot prove this %s meets its refinement %s", typeName(v.Type()), rf.Pred.Src)
	var x lin
	var ok bool
	if kind == contract.Value {
		x, ok = a.lin(subject)
	} else {
		x, ok = a.lenOf(subject, contract.Len)
	}
	if !ok {
		a.report(instr, "%s", msg)
		return
	}
	var goals []goal
	if hasLo {
		goals = append(goals, goal{lin{zero, lo}, x, 0})
	}
	if hasHi {
		goals = append(goals, goal{x, lin{zero, hi}, 0})
	}
	var terms []term
	for _, g := range goals {
		terms = append(terms, g.x.t, g.y.t)
	}
	if !a.everyCase(ctx(), terms, func(_ facts, s *solved) bool {
		for _, g := range goals {
			if !s.holds(g.x, g.y, g.c) {
				return false
			}
		}
		return true
	}) {
		a.report(instr, "%s", msg)
	}
	// The code after the instruction may rely on the bounds: they were
	// proved, or reported.
	for _, g := range goals {
		local.le(g.x, g.y, g.c)
	}
	if subject != v {
		if y, ok := a.lin(v); ok {
			local.eq(y, x)
		}
	}
}

func typeName(t types.Type) string {
	if n, ok := types.Unalias(t).(*types.Named); ok {
		return n.Obj().Name()
	}
	return t.String()
}
