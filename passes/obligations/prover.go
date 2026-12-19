package obligations

import (
	"go/types"
	"math"
	"slices"

	"miren.dev/proof/passes/contract"
)

// The prover decides conjunctions of difference constraints x - y <= c, where
// each term is the constant 0, an integer SSA value, or the len or cap of one.
// x - y <= c is an edge from y to x of weight c, so the tightest bound on x - y
// that the facts imply is the shortest path from y to x, and a negative cycle
// means the facts contradict each other, as on a path that can't run.

type term struct {
	kind contract.AtomKind
	r    ref
}

var zero = term{kind: contract.Zero}

// lin is t + k.
type lin struct {
	t term
	k int64
}

func (l lin) plus(k int64) (lin, bool) {
	s, ok := add(l.k, k)
	return lin{l.t, s}, ok
}

type diff struct {
	x, y term
	c    int64
}

type facts struct {
	diffs  []diff
	nonNil []ref
	isNil  []ref
	// ors holds disjunctions: in each, at least one of the alternatives
	// holds. solve ignores them, which only weakens what it knows; cases
	// splits on them.
	ors [][]facts
}

// maxSplit bounds the cases that cases splits facts into. Disjunctions beyond
// it are dropped, which only weakens the facts.
const maxSplit = 32

// cases returns the conjunctions that f allows, one per choice of an
// alternative from each disjunction.
func (f facts) cases() []facts {
	base := f
	base.ors = nil
	out := []facts{base}
	for _, or := range f.ors {
		if len(out)*len(or) > maxSplit {
			continue
		}
		var next []facts
		for _, c := range out {
			for _, alt := range or {
				n := facts{
					diffs:  slices.Concat(c.diffs, alt.diffs),
					nonNil: slices.Concat(c.nonNil, alt.nonNil),
					isNil:  slices.Concat(c.isNil, alt.isNil),
				}
				next = append(next, n)
			}
		}
		out = next
	}
	return out
}

// le adds x <= y + c. A fact whose constants overflow is dropped, which only
// weakens what the prover knows, and so is a trivial bound between a term and
// itself. A false one, such as 1 <= 0, is kept: solve finds it as a negative
// cycle and rules the case out.
func (f *facts) le(x, y lin, c int64) {
	if c, ok := shift(c, x, y); ok && (x.t != y.t || c < 0) {
		f.diffs = append(f.diffs, diff{x.t, y.t, c})
	}
}

func (f *facts) eq(x, y lin) {
	f.le(x, y, 0)
	f.le(y, x, 0)
}

func (f *facts) concat(g facts) {
	f.diffs = append(f.diffs, g.diffs...)
	f.nonNil = append(f.nonNil, g.nonNil...)
	f.isNil = append(f.isNil, g.isNil...)
	f.ors = append(f.ors, g.ors...)
}

// shift turns x <= y + c into x.t - y.t <= c - x.k + y.k.
func shift(c int64, x, y lin) (int64, bool) {
	c, ok := sub(c, x.k)
	if !ok {
		return 0, false
	}
	return add(c, y.k)
}

type solved struct {
	idx        map[term]int
	d          [][]int64 // shortest path weight, valid where has is set
	has        [][]bool
	infeasible bool
}

// solve closes the facts, plus the type bounds of every term they or extra
// mention, under shortest paths.
func solve(f facts, sizes types.Sizes, extra ...term) *solved {
	s := &solved{idx: map[term]int{}}
	var terms []term
	node := func(t term) {
		if _, ok := s.idx[t]; !ok {
			s.idx[t] = len(terms)
			terms = append(terms, t)
		}
	}
	node(zero)
	for _, d := range f.diffs {
		node(d.x)
		node(d.y)
	}
	for _, t := range extra {
		node(t)
	}
	edges := f.diffs
	_, maxInt, _ := contract.Range(types.Typ[types.Int], sizes)
	for _, t := range terms {
		switch t.kind {
		case contract.Value:
			min, max, hasMax := contract.Range(t.r.typ(), sizes)
			if hasMax {
				edges = append(edges, diff{t, zero, max})
			}
			if min > math.MinInt64 {
				edges = append(edges, diff{zero, t, -min})
			}
		case contract.Len, contract.Cap:
			edges = append(edges, diff{t, zero, maxLen(t.r.typ(), sizes, maxInt)}, diff{zero, t, 0})
			if c := (term{contract.Cap, t.r}); t.kind == contract.Len {
				if _, ok := s.idx[c]; ok {
					edges = append(edges, diff{t, c, 0})
				}
			}
		}
	}
	n := len(terms)
	s.d = make([][]int64, n)
	s.has = make([][]bool, n)
	for i := range n {
		s.d[i] = make([]int64, n)
		s.has[i] = make([]bool, n)
		s.has[i][i] = true
	}
	relax := func(i, j int, w int64) {
		if !s.has[i][j] || w < s.d[i][j] {
			s.d[i][j], s.has[i][j] = w, true
		}
	}
	for _, e := range edges {
		relax(s.idx[e.y], s.idx[e.x], e.c)
	}
	for k := range n {
		for i := range n {
			if !s.has[i][k] {
				continue
			}
			for j := range n {
				if s.has[k][j] {
					if p, ok := satAdd(s.d[i][k], s.d[k][j]); ok {
						relax(i, j, p)
					}
				}
			}
		}
	}
	for i := range n {
		if s.d[i][i] < 0 {
			s.infeasible = true
		}
	}
	return s
}

// maxLen bounds the length of a slice by the address space: the runtime
// refuses to make a slice whose elements would not fit in it, even through
// unsafe.Slice. This is an assumption about the runtime, not about Go.
func maxLen(t types.Type, sizes types.Sizes, maxInt int64) int64 {
	s, ok := t.Underlying().(*types.Slice)
	if !ok {
		return maxInt
	}
	size := sizes.Sizeof(s.Elem())
	bits := 8 * sizes.Sizeof(types.Typ[types.Uintptr])
	if size <= 0 || bits > 64 {
		return maxInt
	}
	addr := uint64(math.MaxUint64) >> (64 - bits)
	if n := addr / uint64(size); n < uint64(maxInt) {
		return int64(n)
	}
	return maxInt
}

// bound returns the tightest c such that x - y <= c.
func (s *solved) bound(x, y term) (int64, bool) {
	if s.infeasible {
		return math.MinInt64, true
	}
	if x == y {
		return 0, true
	}
	i, ok1 := s.idx[y]
	j, ok2 := s.idx[x]
	if !ok1 || !ok2 || !s.has[i][j] {
		return 0, false
	}
	return s.d[i][j], true
}

// holds reports whether x <= y + c follows from the facts.
func (s *solved) holds(x, y lin, c int64) bool {
	c, ok := shift(c, x, y)
	if !ok {
		return false
	}
	b, ok := s.bound(x.t, y.t)
	return ok && b <= c
}

// satAdd adds two path weights. A sum above the range bounds nothing, and one
// below it is clamped to the minimum, which states a weaker bound.
func satAdd(a, b int64) (int64, bool) {
	s := a + b
	switch {
	case a > 0 && b > 0 && s < 0:
		return 0, false
	case a < 0 && b < 0 && s >= 0:
		return math.MinInt64, true
	}
	return s, true
}

func add(a, b int64) (int64, bool) {
	s := a + b
	return s, (b >= 0) == (s >= a)
}

func sub(a, b int64) (int64, bool) {
	if b == math.MinInt64 {
		return 0, false
	}
	return add(a, -b)
}
