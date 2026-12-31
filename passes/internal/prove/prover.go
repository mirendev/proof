package prove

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

// solved holds the facts as a graph with an arc from y to x of weight c for
// each x - y <= c, so the shortest path from y to x bounds x - y. Callers ask
// for a few pairs, so paths are found per source on demand, not for all pairs.
type solved struct {
	idx        map[term]int
	adj        [][]arc
	paths      map[int]*paths
	infeasible bool
}

type arc struct {
	to int
	w  int64
}

// paths holds the shortest path weight from one source to each node it
// reaches.
type paths struct {
	d   []int64
	has []bool
}

// solve closes the facts, plus the type bounds of every term they or extra
// mention, under shortest paths. A term whose type has a Where gets its
// bounds too, unless the term is a value that the code makes, which has to
// prove them first.
func solve(f facts, sizes types.Sizes, refine func(types.Type) *contract.Refinement, extraBounds func(term) (int64, bool, int64, bool), extra ...term) *solved {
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
		if t.kind == contract.Zero || made(t.r) {
			continue
		}
		if rf := refine(t.r.typ()); rf != nil {
			lo, hasLo, hi, hasHi := rf.Bounds(t.kind)
			if hasHi {
				edges = append(edges, diff{t, zero, hi})
			}
			if hasLo && lo > math.MinInt64 {
				edges = append(edges, diff{zero, t, -lo})
			}
		}
		if extraBounds != nil && t.r.m != nil {
			lo, hasLo, hi, hasHi := extraBounds(t)
			if hasHi {
				edges = append(edges, diff{t, zero, hi})
			}
			if hasLo && lo > math.MinInt64 {
				edges = append(edges, diff{zero, t, -lo})
			}
		}
	}
	s.adj = make([][]arc, len(terms))
	s.paths = map[int]*paths{}
	for _, e := range edges {
		i := s.idx[e.y]
		s.adj[i] = append(s.adj[i], arc{s.idx[e.x], e.c})
	}
	// The facts are infeasible when the graph has a negative cycle. Paths
	// from a virtual source with an arc of weight 0 to every node reach
	// every cycle.
	all := make([]int, len(terms))
	for i := range all {
		all[i] = i
	}
	_, s.infeasible = s.shortest(all)
	return s
}

// shortest finds the shortest paths from the sources, each at weight 0, by
// queue-based Bellman-Ford. It reports a negative cycle once a shortest path
// has as many arcs as there are nodes, so it repeats one.
func (s *solved) shortest(sources []int) (*paths, bool) {
	n := len(s.adj)
	p := &paths{d: make([]int64, n), has: make([]bool, n)}
	queued := make([]bool, n)
	arcs := make([]int, n)
	queue := slices.Clone(sources)
	for _, i := range sources {
		p.has[i], queued[i] = true, true
	}
	for len(queue) > 0 {
		u := queue[0]
		queue = queue[1:]
		queued[u] = false
		for _, e := range s.adj[u] {
			w, ok := satAdd(p.d[u], e.w)
			if !ok || p.has[e.to] && w >= p.d[e.to] {
				continue
			}
			p.d[e.to], p.has[e.to] = w, true
			if arcs[e.to] = arcs[u] + 1; arcs[e.to] >= n {
				return p, true
			}
			if !queued[e.to] {
				queued[e.to] = true
				queue = append(queue, e.to)
			}
		}
	}
	return p, false
}

// maxLen bounds the length of a slice by the address space: the runtime
// refuses to make a slice whose elements would not fit in it, even through
// unsafe.Slice. This is an assumption about the runtime, not about Go.
func maxLen(t types.Type, sizes types.Sizes, maxInt int64) int64 {
	s, ok := t.Underlying().(*types.Slice)
	if !ok || !sized(s.Elem()) {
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

// sized reports whether t has a size before instantiation. types.Sizes
// panics on a type parameter held by value, directly or through an array or
// struct field; behind a pointer, slice, map, chan, func, or interface it
// takes one or two words.
func sized(t types.Type) bool {
	switch u := types.Unalias(t).(type) {
	case *types.TypeParam:
		return false
	case *types.Named:
		return sized(u.Underlying())
	case *types.Array:
		return sized(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if !sized(f.Type()) {
				return false
			}
		}
	}
	return true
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
	if !ok1 || !ok2 {
		return 0, false
	}
	p := s.paths[i]
	if p == nil {
		// Without a negative cycle, the search from one source ends.
		p, _ = s.shortest([]int{i})
		s.paths[i] = p
	}
	if !p.has[j] {
		return 0, false
	}
	return p.d[j], true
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
	d := a - b
	return d, (b >= 0) == (d <= a)
}
