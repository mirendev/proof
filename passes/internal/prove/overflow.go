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
		x, ok1 := a.ovOpOf(v.X)
		y, ok2 := a.ovOpOf(v.Y)
		if !ok1 || !ok2 {
			a.report(v, "NoOverflow: cannot prove this %s doesn't overflow %s", name, v.Type())
			return
		}
		if v.Op == token.QUO {
			a.quotient(ctx(), v, x, y)
			return
		}
		var mulCap lin
		mulCapValid := v.Op == token.MUL && x.big == nil && y.big == nil
		mulCapSet := false
		a.fits(ctx(), v, name, []ovOp{x, y}, func(s *solved, b []span) (span, bool) {
			if mulCapValid {
				if cap, ok := a.mulUpper(s, v, x.l, y.l, b[0], b[1]); ok {
					if !mulCapSet {
						mulCap, mulCapSet = cap, true
					} else if mulCap != cap {
						mulCapValid = false
					}
				} else {
					mulCapValid = false
				}
			}
			return a.combine(s, v, x, y, b[0], b[1])
		})
		if mulCapValid && mulCapSet {
			if r, ok := a.lin(v); ok {
				a.at(v.Block()).le(r, mulCap, 0)
			}
		}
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
		x, ok := a.ovOpOf(v.X)
		if !ok {
			a.report(v, "NoOverflow: cannot prove this negation doesn't overflow %s", v.Type())
			return
		}
		a.fits(ctx(), v, "negation", []ovOp{x}, func(_ *solved, b []span) (span, bool) {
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

// ovOp is an integer operand to an overflow check: either a linear term or a
// constant outside int64 (such as math.MaxUint64).
type ovOp struct {
	l   lin
	big *big.Int
}

func (a *analyzer) ovOpOf(v ssa.Value) (ovOp, bool) {
	if l, ok := a.lin(v); ok {
		return ovOp{l: l}, true
	}
	if c, ok := a.constBig(v); ok {
		return ovOp{big: c}, true
	}
	return ovOp{}, false
}

func (a *analyzer) spanOfOp(s *solved, op ovOp, t types.Type) span {
	if op.big != nil {
		return span{op.big, op.big}
	}
	return a.spanOf(s, op.l, t)
}

func (b span) within(lo, hi *big.Int) bool {
	return b.lo != nil && b.hi != nil && b.lo.Cmp(lo) >= 0 && b.hi.Cmp(hi) <= 0
}

// spanOf returns the constant bounds that s gives l, a value of type t,
// clamped to t's own range.
func (a *analyzer) spanOf(s *solved, l lin, t types.Type) span {
	lo, hi := a.typeRange(t)
	b := span{lo, hi}
	if bs, ok := a.bigSpans[l.t]; ok {
		lo2 := new(big.Int).Add(bs.lo, big.NewInt(l.k))
		hi2 := new(big.Int).Add(bs.hi, big.NewInt(l.k))
		if lo2.Cmp(b.lo) > 0 {
			b.lo = lo2
		}
		if hi2.Cmp(b.hi) < 0 {
			b.hi = hi2
		}
	}
	if c, ok := s.bound(l.t, zero); ok {
		v := new(big.Int).Add(big.NewInt(c), big.NewInt(l.k))
		if v.Cmp(b.hi) < 0 {
			b.hi = v
		}
	}
	if c, ok := s.bound(zero, l.t); ok {
		v := new(big.Int).Sub(big.NewInt(l.k), big.NewInt(c))
		if v.Cmp(b.lo) > 0 {
			b.lo = v
		}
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
func (a *analyzer) fits(ctx facts, v ssa.Value, name string, ops []ovOp, result func(*solved, []span) (span, bool)) {
	lo, hi := a.typeRange(v.Type())
	var terms []term
	for _, op := range ops {
		if op.big == nil {
			terms = append(terms, op.l.t)
		}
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
			bs[i] = a.spanOfOp(s, op, opTypes[i])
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
	a.recordSpan(instr.Block(), r, all)
}

func (a *analyzer) recordSpan(b *ssa.BasicBlock, r lin, s span) {
	f := a.at(b)
	if s.lo.IsInt64() && s.lo.Int64() > math.MinInt64 {
		f.le(lin{zero, s.lo.Int64()}, r, 0)
	}
	if s.hi.IsInt64() {
		f.le(r, lin{zero, s.hi.Int64()}, 0)
	}
	if r.k == 0 && r.t.kind == contract.Value && (!s.lo.IsInt64() || !s.hi.IsInt64()) {
		a.bigSpans[r.t] = s
	}
}

// combine returns the bounds of v = x op y given theirs, or a nil span with
// true when the operands' order shows it can't wrap without tighter constant
// bounds.
func (a *analyzer) combine(s *solved, v *ssa.BinOp, x, y ovOp, bx, by span) (span, bool) {
	if bx.lo == nil || bx.hi == nil || by.lo == nil || by.hi == nil {
		return span{}, false
	}
	var r span
	switch v.Op {
	case token.ADD:
		r = span{new(big.Int).Add(bx.lo, by.lo), new(big.Int).Add(bx.hi, by.hi)}
		lo, hi := a.typeRange(v.Type())
		if !r.within(lo, hi) && x.big == nil && y.big == nil && (len(a.sumBounds(s, v, x.l, y.l)) > 0 || a.addBounds(s, v, x.l, y.l, bx, by)) {
			return span{}, true
		}
	case token.SUB:
		r = span{new(big.Int).Sub(bx.lo, by.hi), new(big.Int).Sub(bx.hi, by.lo)}
		if x.big == nil && y.big == nil {
			if s.holds(y.l, x.l, 0) && r.lo.Sign() < 0 {
				r.lo = new(big.Int)
			}
			if s.holds(x.l, y.l, 0) && r.hi.Sign() > 0 {
				r.hi = new(big.Int)
			}
		}
		lo, hi := a.typeRange(v.Type())
		if !r.within(lo, hi) && x.big == nil && y.big == nil && a.diffBounds(s, v, x.l, y.l, bx, by) {
			return span{}, true
		}
	case token.MUL:
		r = corners(bx, by, func(p, q *big.Int) *big.Int { return new(big.Int).Mul(p, q) })
		lo, hi := a.typeRange(v.Type())
		if !r.within(lo, hi) && x.big == nil && y.big == nil && a.mulBounds(s, v, x.l, y.l, bx, by) {
			return span{}, true
		}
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
// when op is monotone in each operand on either side of 0, as *, <<, and / are.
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
// type's minimum divided by -1, and records the quotient's constant bounds
// when the divisor is provably non-zero of one sign.
func (a *analyzer) quotient(ctx facts, v *ssa.BinOp, x, y ovOp) {
	var terms []term
	if x.big == nil {
		terms = append(terms, x.l.t)
	}
	if y.big == nil {
		terms = append(terms, y.l.t)
	}
	if v.Type().Underlying().(*types.Basic).Info()&types.IsUnsigned == 0 {
		lo, _ := a.typeRange(v.Type())
		negTwo := big.NewInt(-2)
		if !a.everyCase(ctx, terms, func(_ facts, s *solved) bool {
			bx := a.spanOfOp(s, x, v.Type())
			by := a.spanOfOp(s, y, v.Type())
			return by.lo.Sign() >= 0 || by.hi.Cmp(negTwo) <= 0 || bx.lo.Cmp(lo) > 0
		}) {
			a.report(v, "NoOverflow: cannot prove this division isn't the minimum %s divided by -1", v.Type())
			return
		}
	}
	r, ok := a.lin(v)
	if !ok {
		return
	}
	var all span
	bounded := true
	a.everyCase(ctx, terms, func(_ facts, s *solved) bool {
		bx := a.spanOfOp(s, x, v.Type())
		by := a.spanOfOp(s, y, v.Type())
		if bx.lo.Cmp(bx.hi) > 0 || by.lo.Cmp(by.hi) > 0 || by.lo.Sign() <= 0 && by.hi.Sign() >= 0 {
			bounded = false
			return true
		}
		q := corners(bx, by, func(p, q *big.Int) *big.Int { return new(big.Int).Quo(p, q) })
		if all.lo == nil || q.lo.Cmp(all.lo) < 0 {
			all.lo = q.lo
		}
		if all.hi == nil || q.hi.Cmp(all.hi) > 0 {
			all.hi = q.hi
		}
		return true
	})
	if !bounded || all.lo == nil {
		return
	}
	a.recordSpan(v.Block(), r, all)
}

// addBounds reports whether a non-wrapping difference d = p - z of v's type in
// s proves x + y stays within v's type (as in p <= math.MaxInt64-q with q > 0,
// or p >= math.MinInt64-q with q < 0). Only the operand bounded by z needs a
// known sign; the other may have either sign.
func (a *analyzer) addBounds(s *solved, v *ssa.BinOp, x, y lin, bx, by span) bool {
	lo, hi := a.typeRange(v.Type())
	for t := range s.idx {
		if t.kind != contract.Value || t.r.m != nil {
			continue
		}
		sub, ok := t.r.v.(*ssa.BinOp)
		if !ok || sub.Op != token.SUB || !types.Identical(sub.Type(), v.Type()) {
			continue
		}
		pl, ok1 := a.ovOpOf(sub.X)
		zl, ok2 := a.lin(sub.Y)
		if !ok1 || !ok2 {
			continue
		}
		bp := a.spanOfOp(s, pl, v.Type())
		bz := a.spanOf(s, zl, v.Type())
		dl := lin{t, 0}
		// Positive guard: 0 <= z <= p <= hi. If 0 <= u <= z and w <= p - z, then lo <= w + u <= p <= hi.
		if bz.lo.Sign() >= 0 && bp.hi.Cmp(hi) <= 0 && (bz.hi.Cmp(bp.lo) <= 0 || pl.big == nil && s.holds(zl, pl.l, 0)) {
			if by.lo.Sign() >= 0 && s.holds(y, zl, 0) && s.holds(x, dl, 0) ||
				bx.lo.Sign() >= 0 && s.holds(x, zl, 0) && s.holds(y, dl, 0) {
				return true
			}
		}
		// Negative guard: lo <= p <= z <= 0. If z <= u <= 0 and p - z <= w, then lo <= p <= w + u <= hi.
		if bz.hi.Sign() <= 0 && bp.lo.Cmp(lo) >= 0 && (bp.hi.Cmp(bz.lo) <= 0 || pl.big == nil && s.holds(pl.l, zl, 0)) {
			if by.hi.Sign() <= 0 && s.holds(zl, y, 0) && s.holds(dl, x, 0) ||
				bx.hi.Sign() <= 0 && s.holds(zl, x, 0) && s.holds(dl, y, 0) {
				return true
			}
		}
	}
	return false
}

// diffBounds reports whether a non-wrapping sum a = p + z of v's type in s
// proves x - y stays within v's type (as in p <= math.MaxInt64+q with q < 0,
// or p >= math.MinInt64+q with q > 0). Only y needs a known sign; x may have
// either sign.
func (a *analyzer) diffBounds(s *solved, v *ssa.BinOp, x, y lin, bx, by span) bool {
	lo, hi := a.typeRange(v.Type())
	for t := range s.idx {
		if t.kind != contract.Value || t.r.m != nil {
			continue
		}
		add, ok := t.r.v.(*ssa.BinOp)
		if !ok || add.Op != token.ADD || !types.Identical(add.Type(), v.Type()) {
			continue
		}
		for _, pair := range [2][2]ssa.Value{{add.X, add.Y}, {add.Y, add.X}} {
			pl, ok1 := a.lin(pair[0])
			zl, ok2 := a.lin(pair[1])
			if !ok1 || !ok2 {
				continue
			}
			bp := a.spanOf(s, pl, v.Type())
			bz := a.spanOf(s, zl, v.Type())
			al := lin{t, 0}
			// Upper bound: y <= 0, z <= y <= 0, 0 <= p <= hi, x <= p + z => lo <= x <= x - y <= p <= hi.
			if by.hi.Sign() <= 0 && bp.lo.Sign() >= 0 && bp.hi.Cmp(hi) <= 0 && bz.hi.Sign() <= 0 &&
				s.holds(zl, y, 0) && s.holds(x, al, 0) {
				return true
			}
			// Lower bound: y >= 0, 0 <= y <= z, lo <= p <= 0, p + z <= x => lo <= p <= x - y <= x <= hi.
			if by.lo.Sign() >= 0 && bp.hi.Sign() <= 0 && bp.lo.Cmp(lo) >= 0 && bz.lo.Sign() >= 0 &&
				s.holds(y, zl, 0) && s.holds(al, x, 0) {
				return true
			}
		}
	}
	return false
}

// mulBounds reports whether a non-wrapping quotient q = c / d of v's type in s
// proves x * y stays within v's type (as in p <= math.MaxInt64/q for p, q > 0).
func (a *analyzer) mulBounds(s *solved, v *ssa.BinOp, x, y lin, bx, by span) bool {
	lo, hi := a.typeRange(v.Type())
	negTwo := big.NewInt(-2)
	check := func(u, d lin, bu, bd span) bool {
		if bd.lo.Sign() <= 0 && bd.hi.Sign() >= 0 {
			return false
		}
		for t := range s.idx {
			if t.kind != contract.Value || t.r.m != nil {
				continue
			}
			quo, ok := t.r.v.(*ssa.BinOp)
			if !ok || quo.Op != token.QUO || !types.Identical(quo.Type(), v.Type()) {
				continue
			}
			c, ok := a.constBig(quo.X)
			if !ok || c.Cmp(lo) < 0 || c.Cmp(hi) > 0 {
				continue
			}
			dl, ok := a.lin(quo.Y)
			if !ok || !s.holds(dl, d, 0) || !s.holds(d, dl, 0) {
				continue
			}
			// Ensure c / d itself did not wrap (lo / -1).
			if c.Cmp(lo) == 0 && bd.lo.Sign() < 0 && bd.hi.Cmp(negTwo) > 0 {
				continue
			}
			ql := lin{t, 0}
			switch {
			case bd.lo.Sign() > 0 && c.Sign() >= 0:
				if bu.lo.Sign() >= 0 && s.holds(u, ql, 0) {
					return true
				}
			case bd.lo.Sign() > 0 && c.Sign() <= 0:
				if bu.hi.Sign() <= 0 && s.holds(ql, u, 0) {
					return true
				}
			case bd.hi.Sign() < 0 && c.Sign() <= 0:
				if bu.lo.Sign() >= 0 && s.holds(u, ql, 0) {
					return true
				}
			case bd.hi.Sign() < 0 && c.Sign() >= 0:
				if bu.hi.Sign() <= 0 && s.holds(ql, u, 0) {
					return true
				}
			}
		}
		return false
	}
	return check(x, y, bx, by) || check(y, x, by, bx) || func() bool {
		_, ok := a.mulUpper(s, v, x, y, bx, by)
		return ok
	}()
}

// mulUpper finds a non-negative value num in [0, hi] such that 0 <= x*y <= num
// via a quotient q = num / d in s (as in n <= (math.MaxUint64-d)/10).
func (a *analyzer) mulUpper(s *solved, v *ssa.BinOp, x, y lin, bx, by span) (lin, bool) {
	_, hi := a.typeRange(v.Type())
	check := func(u, d lin, bu, bd span) (lin, bool) {
		if bd.lo.Sign() <= 0 || bu.lo.Sign() < 0 {
			return lin{}, false
		}
		for t := range s.idx {
			if t.kind != contract.Value || t.r.m != nil {
				continue
			}
			quo, ok := t.r.v.(*ssa.BinOp)
			if !ok || quo.Op != token.QUO || !types.Identical(quo.Type(), v.Type()) {
				continue
			}
			dl, ok := a.lin(quo.Y)
			if !ok || !s.holds(dl, d, 0) || !s.holds(d, dl, 0) {
				continue
			}
			if !s.holds(u, lin{t, 0}, 0) {
				continue
			}
			nl, ok := a.lin(quo.X)
			if !ok {
				continue
			}
			bn := a.spanOf(s, nl, v.Type())
			if bn.lo.Sign() >= 0 && bn.hi.Cmp(hi) <= 0 {
				return nl, true
			}
		}
		return lin{}, false
	}
	if nl, ok := check(x, y, bx, by); ok {
		return nl, true
	}
	return check(y, x, by, bx)
}

func (a *analyzer) constBig(v ssa.Value) (*big.Int, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil {
		return nil, false
	}
	if b, ok := new(big.Int).SetString(c.Value.ExactString(), 10); ok {
		return b, true
	}
	return nil, false
}
