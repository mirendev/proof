package prove

import (
	"go/token"
	"go/types"
	"math"
	"math/big"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

// overflow proves, in a NoOverflow function, that instr's integer operation
// gives its exact result: that +, -, *, <<, unary minus and signed division
// stay within their type, and that a conversion keeps its value. It works
// from the constant bounds the facts give each operand, and for + and - also
// from their signs and order, as x - y with y <= x. What it proves becomes
// facts: the result's bounds, or its equality to a converted value.
func (a *analyzer) overflow(ctx func() facts, instr ssa.Instruction) {
	switch v := instr.(type) {
	case *ssa.BinOp:
		name := map[token.Token]string{token.ADD: "addition", token.SUB: "subtraction", token.MUL: "multiplication", token.SHL: "shift", token.QUO: "division"}[v.Op]
		if name == "" {
			return
		}
		if !isInteger(v.Type()) {
			if _, ok := types.Unalias(v.Type()).(*types.TypeParam); ok {
				a.report(v, "NoOverflow: cannot prove this %s doesn't overflow, because its type is a type parameter", name)
			}
			return
		}
		x, ok1 := a.lin(v.X)
		y, ok2 := a.lin(v.Y)
		if !ok1 || !ok2 {
			a.report(v, "NoOverflow: cannot prove this %s doesn't overflow %s", name, v.Type())
			return
		}
		if v.Op == token.QUO {
			a.quotient(ctx(), v, x, y)
			return
		}
		a.fits(ctx(), v, name, []lin{x, y}, func(s *solved, b []span) (span, bool) {
			return combine(s, v, x, y, b[0], b[1])
		})
	case *ssa.UnOp:
		if v.Op != token.SUB {
			return
		}
		if !isInteger(v.Type()) {
			if _, ok := types.Unalias(v.Type()).(*types.TypeParam); ok {
				a.report(v, "NoOverflow: cannot prove this negation doesn't overflow, because its type is a type parameter")
			}
			return
		}
		x, ok := a.lin(v.X)
		if !ok {
			a.report(v, "NoOverflow: cannot prove this negation doesn't overflow %s", v.Type())
			return
		}
		a.fits(ctx(), v, "negation", []lin{x}, func(_ *solved, b []span) (span, bool) {
			if b[0].lo == nil || b[0].hi == nil {
				return span{}, false
			}
			return span{new(big.Int).Neg(b[0].hi), new(big.Int).Neg(b[0].lo)}, true
		})
	case *ssa.Convert:
		_, fromParam := types.Unalias(v.X.Type()).(*types.TypeParam)
		_, toParam := types.Unalias(v.Type()).(*types.TypeParam)
		if fromParam || toParam {
			if (fromParam || isInteger(v.X.Type())) && (toParam || isInteger(v.Type())) {
				a.report(v, "NoOverflow: cannot prove this conversion keeps its value, because a type parameter is involved")
			}
			return
		}
		if !isInteger(v.X.Type()) || !isInteger(v.Type()) || contract.Lossless(v.X.Type(), v.Type(), a.pass.TypesSizes) {
			return
		}
		x, ok := a.lin(v.X)
		if !ok {
			a.report(v, "NoOverflow: cannot prove this conversion to %s keeps its value", v.Type())
			return
		}
		lo, hi := a.typeRange(v.Type())
		if !a.everyCase(ctx(), []term{x.t}, func(_ facts, s *solved) bool {
			b := a.spanOf(s, x, v.X.Type())
			return b.within(lo, hi)
		}) {
			a.report(v, "NoOverflow: cannot prove this conversion to %s keeps its value", v.Type())
			return
		}
		if r, ok := a.lin(v); ok {
			a.at(v.Block()).eq(r, x)
		}
	}
}

// A span is the constant bounds of a value; nil when there is none.
type span struct{ lo, hi *big.Int }

func (b span) within(lo, hi *big.Int) bool {
	return b.lo != nil && b.hi != nil && b.lo.Cmp(lo) >= 0 && b.hi.Cmp(hi) <= 0
}

// spanOf returns the constant bounds that s gives l, a value of type t. An
// unsigned value is at least 0 even where the facts don't say so.
func (a *analyzer) spanOf(s *solved, l lin, t types.Type) span {
	var b span
	if c, ok := s.bound(l.t, zero); ok {
		b.hi = new(big.Int).Add(big.NewInt(c), big.NewInt(l.k))
	}
	if c, ok := s.bound(zero, l.t); ok {
		b.lo = new(big.Int).Sub(big.NewInt(l.k), big.NewInt(c))
	}
	if lo, _ := a.typeRange(t); lo.Sign() == 0 && (b.lo == nil || b.lo.Sign() < 0) {
		b.lo = lo
	}
	return b
}

// typeRange returns the least and greatest values of integer type t.
func (a *analyzer) typeRange(t types.Type) (lo, hi *big.Int) {
	b := t.Underlying().(*types.Basic)
	bits := uint(8 * a.pass.TypesSizes.Sizeof(b))
	one := big.NewInt(1)
	if b.Info()&types.IsUnsigned != 0 {
		return new(big.Int), new(big.Int).Sub(new(big.Int).Lsh(one, bits), one)
	}
	hi = new(big.Int).Sub(new(big.Int).Lsh(one, bits-1), one)
	return new(big.Int).Neg(new(big.Int).Add(hi, one)), hi
}

// fits proves that v's exact result, which result bounds in each case of ctx
// given its operands' bounds, lies within v's type, and records the loosest
// bounds over the cases as facts. result returns a nil span with true when
// the operands' signs or order settle it without bounds.
func (a *analyzer) fits(ctx facts, v ssa.Value, name string, ops []lin, result func(*solved, []span) (span, bool)) {
	lo, hi := a.typeRange(v.Type())
	terms := make([]term, len(ops))
	for i, op := range ops {
		terms[i] = op.t
	}
	var all span
	bounded := true
	instr := v.(ssa.Instruction)
	opTypes := make([]types.Type, len(ops))
	for i := range ops {
		opTypes[i] = v.Type()
	}
	if b, ok := v.(*ssa.BinOp); ok {
		opTypes[1] = b.Y.Type() // a shift count has its own type
	}
	if !a.everyCase(ctx, terms, func(_ facts, s *solved) bool {
		bs := make([]span, len(ops))
		for i, op := range ops {
			bs[i] = a.spanOf(s, op, opTypes[i])
		}
		r, ok := result(s, bs)
		if !ok {
			return false
		}
		if r.lo == nil {
			bounded = false
			return true
		}
		if !r.within(lo, hi) {
			return false
		}
		if all.lo == nil || r.lo.Cmp(all.lo) < 0 {
			all.lo = r.lo
		}
		if all.hi == nil || r.hi.Cmp(all.hi) > 0 {
			all.hi = r.hi
		}
		return true
	}) {
		a.report(instr, "NoOverflow: cannot prove this %s doesn't overflow %s", name, v.Type())
		return
	}
	r, ok := a.lin(v)
	if !ok || !bounded || all.lo == nil {
		return
	}
	f := a.at(instr.Block())
	if all.lo.IsInt64() && all.lo.Int64() > math.MinInt64 {
		f.le(lin{zero, all.lo.Int64()}, r, 0)
	}
	if all.hi.IsInt64() {
		f.le(r, lin{zero, all.hi.Int64()}, 0)
	}
}

// combine returns the bounds of v = x op y given theirs, or a nil span with
// true when the signs or order of x and y show it can't wrap.
func combine(s *solved, v *ssa.BinOp, x, y lin, bx, by span) (span, bool) {
	signed := v.Type().Underlying().(*types.Basic).Info()&types.IsUnsigned == 0
	nonneg := func(l lin) bool { return s.holds(lin{zero, 0}, l, 0) }
	nonpos := func(l lin, c int64) bool { return s.holds(l, lin{zero, c}, 0) }
	switch v.Op {
	case token.ADD:
		// Operands of opposite signs move toward each other.
		if signed && (nonneg(x) && nonpos(y, 0) || nonpos(x, 0) && nonneg(y)) {
			return span{}, true
		}
	case token.SUB:
		// Operands of the same sign leave a difference within the type,
		// and an unsigned one needs y <= x.
		if signed && (nonneg(x) && nonneg(y) || nonpos(x, -1) && nonpos(y, 0)) || !signed && s.holds(y, x, 0) {
			return span{}, true
		}
	}
	if bx.lo == nil || bx.hi == nil || by.lo == nil || by.hi == nil {
		return span{}, false
	}
	var r span
	switch v.Op {
	case token.ADD:
		r = span{new(big.Int).Add(bx.lo, by.lo), new(big.Int).Add(bx.hi, by.hi)}
	case token.SUB:
		r = span{new(big.Int).Sub(bx.lo, by.hi), new(big.Int).Sub(bx.hi, by.lo)}
	case token.MUL:
		r = corners(bx, by, func(p, q *big.Int) *big.Int { return new(big.Int).Mul(p, q) })
	case token.SHL:
		// A negative count panics, which is NoPanic's concern, so only
		// counts from 0 matter. Any count beyond the type shifts out all
		// bits, which wraps unless x is 0. A lower bound can be far above
		// the upper one, where the facts contradict each other in a way
		// the solver doesn't see, as when it clamps a path's weight.
		lo := by.lo
		if lo.Sign() < 0 {
			lo = new(big.Int)
		}
		if by.hi.Sign() < 0 {
			return span{}, true // it always panics
		}
		if by.hi.Cmp(big.NewInt(128)) > 0 || lo.Cmp(big.NewInt(128)) > 0 {
			if bx.lo.Sign() == 0 && bx.hi.Sign() == 0 {
				return span{new(big.Int), new(big.Int)}, true
			}
			return span{}, false
		}
		r = corners(bx, span{lo, by.hi}, func(p, q *big.Int) *big.Int { return new(big.Int).Lsh(p, uint(q.Uint64())) })
	}
	return r, true
}

// corners returns the bounds of op over the boxes' corners, which bound it
// when op is monotone in each operand on either side of 0, as * and << are.
func corners(x, y span, op func(p, q *big.Int) *big.Int) span {
	var r span
	for _, p := range []*big.Int{x.lo, x.hi} {
		for _, q := range []*big.Int{y.lo, y.hi} {
			c := op(p, q)
			if r.lo == nil || c.Cmp(r.lo) < 0 {
				r.lo = c
			}
			if r.hi == nil || c.Cmp(r.hi) > 0 {
				r.hi = c
			}
		}
	}
	return r
}

// quotient proves that a signed x / y isn't the one division that wraps, the
// type's minimum divided by -1.
func (a *analyzer) quotient(ctx facts, v *ssa.BinOp, x, y lin) {
	if v.Type().Underlying().(*types.Basic).Info()&types.IsUnsigned != 0 {
		return
	}
	lo, _ := a.typeRange(v.Type())
	if !lo.IsInt64() {
		return
	}
	min := lo.Int64()
	if !a.everyCase(ctx, []term{x.t, y.t}, func(_ facts, s *solved) bool {
		return s.holds(lin{zero, 0}, y, 0) || s.holds(y, lin{zero, -2}, 0) || s.holds(lin{zero, min + 1}, x, 0)
	}) {
		a.report(v, "NoOverflow: cannot prove this division isn't the minimum %s divided by -1", v.Type())
	}
}
