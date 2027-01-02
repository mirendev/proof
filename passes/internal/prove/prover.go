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

// congruence states t ≡ r (mod m), where m >= 2 and 0 <= r < m.
type congruence struct {
	t    term
	m, r int64
}

type facts struct {
	diffs  []diff
	nonNil []ref
	isNil  []ref
	mods   []congruence
	// ors holds disjunctions: in each, at least one of the alternatives
	// holds. solve ignores them, which only weakens what it knows; cases
	// splits on them.
	ors [][]facts
}

// MaxSplit bounds the cases that cases splits facts into. Disjunctions beyond
// it are dropped, which only weakens the facts. Tests change it to check that
// a larger limit never proves less.
var MaxSplit = 32

// cases returns the conjunctions that f allows, one per choice of an
// alternative from each disjunction, and whether it dropped a disjunction at
// MaxSplit.
func (f facts) cases() ([]facts, bool) {
	base := f
	base.ors = nil
	out := []facts{base}
	dropped := false
	for _, or := range f.ors {
		if len(out)*len(or) > MaxSplit {
			dropped = true
			continue
		}
		var next []facts
		for _, c := range out {
			for _, alt := range or {
				n := facts{
					diffs:  slices.Concat(c.diffs, alt.diffs),
					nonNil: slices.Concat(c.nonNil, alt.nonNil),
					isNil:  slices.Concat(c.isNil, alt.isNil),
					mods:   slices.Concat(c.mods, alt.mods),
				}
				next = append(next, n)
			}
		}
		out = next
	}
	return out, dropped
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

// mod adds l ≡ r (mod m). A fact about a constant is checked, not kept: a
// false one adds 1 <= 0, which rules the case out.
func (f *facts) mod(l lin, m, r int64) {
	res := residue(r-l.k%m, m)
	if l.t == zero {
		if res != 0 {
			f.le(lin{zero, 1}, lin{zero, 0}, 0)
		}
		return
	}
	f.mods = append(f.mods, congruence{l.t, m, res})
}

// residue returns x mod m in [0, m), for m >= 2.
func residue(x, m int64) int64 {
	return (x%m + m) % m
}

func (f *facts) concat(g facts) {
	f.diffs = append(f.diffs, g.diffs...)
	f.mods = append(f.mods, g.mods...)
	f.nonNil = append(f.nonNil, g.nonNil...)
	f.isNil = append(f.isNil, g.isNil...)
	f.ors = append(f.ors, g.ors...)
}

// mention reports whether a bound or congruence in f, or in one of its
// alternatives, is about t.
func (f facts) mention(t term) bool {
	return slices.ContainsFunc(f.diffs, func(d diff) bool { return d.x == t || d.y == t }) ||
		slices.ContainsFunc(f.mods, func(c congruence) bool { return c.t == t }) ||
		slices.ContainsFunc(f.ors, func(alts []facts) bool {
			return slices.ContainsFunc(alts, func(g facts) bool { return g.mention(t) })
		})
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
	// mods holds the congruences of the facts, carried to every term that
	// the facts make a constant away from one.
	mods []congruence

	// What certificates need: the graph's edges, which arcs index, the
	// ones that congruences rounded, and the facts and types that the
	// checker justifies the others by.
	edges   []diff
	rounded []bool
	terms   []term
	f       facts
	sizes   types.Sizes
	refine  func(types.Type) *contract.Refinement
	// cycle is a negative cycle, as edge indexes, when the graph has one.
	cycle []int
	// proofs holds, for each rounded edge, why the rounding holds, and
	// modContra why remainders contradict each other. They are kept only
	// with Certify.
	proofs    map[int]*roundProof
	modContra *modContradiction
}

type arc struct {
	to int
	w  int64
	e  int // the index of the edge in solved.edges
}

// paths holds the shortest path weight from one source to each node it
// reaches, and the edge that last shortened the path to each, plus one.
type paths struct {
	d    []int64
	has  []bool
	pred []int
	last int // the node whose path repeated one, when there is a negative cycle
}

// solve closes the facts, plus the type bounds of every term they or extra
// mention, under shortest paths. A term whose type has a Where gets its
// bounds too, unless the term is a value that the code makes, which has to
// prove them first.
func solve(f facts, sizes types.Sizes, refine func(types.Type) *contract.Refinement, extra ...term) *solved {
	s := &solved{idx: map[term]int{}, f: f, sizes: sizes, refine: refine}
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
	for _, c := range f.mods {
		node(c.t)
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
	}
	s.build(terms, edges, nil)
	if len(f.mods) > 0 && !s.infeasible {
		s.congruences(terms, f.mods)
	}
	return s
}

// build makes the graph of the edges and finds whether it has a negative
// cycle, which makes the facts infeasible. Paths from a virtual source with
// an arc of weight 0 to every node reach every cycle.
// rounded marks the edges that congruences derived.
func (s *solved) build(terms []term, edges []diff, rounded []bool) {
	s.adj = make([][]arc, len(terms))
	s.paths = map[int]*paths{}
	s.terms, s.edges, s.rounded = terms, edges, rounded
	for k, e := range edges {
		i := s.idx[e.y]
		s.adj[i] = append(s.adj[i], arc{s.idx[e.x], e.c, k})
	}
	all := make([]int, len(terms))
	for i := range all {
		all[i] = i
	}
	var p *paths
	p, s.infeasible = s.shortest(all)
	if s.infeasible && Certify {
		s.cycle = s.findCycle(p)
	}
}

// maxCongruences bounds the congruences that solve carries between terms.
const maxCongruences = 64

// congruences carries each congruence to the terms that the facts make a
// constant away from its term, and rounds each term's constant bounds to
// the values it can take: len(s) >= 1 with len(s) ≡ 0 (mod 32) gives
// len(s) >= 32. Tighter bounds can make more terms a constant apart, so it
// repeats a few times.
func (s *solved) congruences(terms []term, mods []congruence) {
	for range 4 {
		s.mods = nil
		seen := map[congruence]bool{}
		// why holds, with Certify, the proof of each derived congruence.
		why := map[congruence]*modProof{}
		prove := func(c congruence, u term, k int64) *modProof {
			if !Certify {
				return nil
			}
			if m, ok := s.modProofOf(c, u, k); ok {
				return &m
			}
			return nil
		}
		for _, c := range mods {
			for _, u := range terms {
				if len(s.mods) >= maxCongruences {
					break
				}
				k, ok := s.apart(u, c.t)
				if !ok {
					continue
				}
				if u == zero {
					if residue(c.r+k, c.m) != 0 {
						// Record the proof first: once the facts are
						// infeasible, every bound is.
						if m := prove(c, u, k); m != nil {
							s.modContra = &modContradiction{a: *m}
						}
						s.infeasible = true // a constant with the wrong remainder
						return
					}
					continue
				}
				d := congruence{u, c.m, residue(c.r+k%c.m, c.m)}
				if !seen[d] {
					seen[d] = true
					s.mods = append(s.mods, d)
					why[d] = prove(c, u, k)
				}
			}
		}
		// Two congruences on one term must agree modulo the gcd of their
		// moduli.
		for i, c := range s.mods {
			for _, d := range s.mods[i+1:] {
				if c.t == d.t && (c.r-d.r)%gcd(c.m, d.m) != 0 {
					s.infeasible = true
					if why[c] != nil && why[d] != nil {
						s.modContra = &modContradiction{a: *why[c], b: why[d]}
					}
					return
				}
			}
		}
		var extra []diff
		var extraProofs []*roundProof
		// round records the proof of a rounded bound, once its base path
		// is known.
		round := func(c congruence, upper bool, w int64) *roundProof {
			if !Certify || why[c] == nil {
				return nil
			}
			x, y := c.t, zero
			if !upper {
				x, y = zero, c.t
			}
			base, bw, ok := s.chainOf(x, y)
			if !ok || bw != w {
				return nil
			}
			return &roundProof{upper, base, w, *why[c]}
		}
		for _, c := range s.mods {
			if hi, ok := s.bound(c.t, zero); ok && hi > math.MinInt64+c.m {
				if r := hi - residue(hi-c.r, c.m); r < hi {
					extra = append(extra, diff{c.t, zero, r})
					extraProofs = append(extraProofs, round(c, true, hi))
				}
			}
			if nlo, ok := s.bound(zero, c.t); ok && nlo > math.MinInt64+c.m && nlo < math.MaxInt64-c.m {
				// t >= -nlo; round -nlo up to the residue.
				if r := nlo - residue(c.r+nlo, c.m); r < nlo {
					extra = append(extra, diff{zero, c.t, r})
					extraProofs = append(extraProofs, round(c, false, nlo))
				}
			}
		}
		if len(extra) == 0 {
			return
		}
		rounded := append(slices.Clone(s.rounded), make([]bool, len(s.edges)-len(s.rounded))...)
		for k := range extra {
			if extraProofs[k] != nil {
				if s.proofs == nil {
					s.proofs = map[int]*roundProof{}
				}
				s.proofs[len(rounded)] = extraProofs[k]
			}
			rounded = append(rounded, true)
		}
		s.build(terms, append(slices.Clone(s.edges), extra...), rounded)
		if s.infeasible {
			return
		}
	}
}

// apart returns k when the facts make u = t + k.
func (s *solved) apart(u, t term) (int64, bool) {
	hi, ok1 := s.bound(u, t)
	lo, ok2 := s.bound(t, u)
	if !ok1 || !ok2 || lo == math.MinInt64 || hi != -lo {
		return 0, false
	}
	return hi, true
}

// congruent reports whether the facts make l ≡ r (mod m).
func (s *solved) congruent(l lin, m, r int64) bool {
	if s.infeasible {
		return true
	}
	want := residue(r-l.k%m, m)
	if k, ok := s.apart(l.t, zero); ok {
		return residue(k%m, m) == want
	}
	for _, c := range s.mods {
		if c.t == l.t && c.m%m == 0 && c.r%m == want {
			return true
		}
	}
	return false
}

// congruencesOf lists what the facts make l congruent to, as (m, r) pairs.
func (s *solved) congruencesOf(l lin) []congruence {
	var out []congruence
	for _, c := range s.mods {
		if c.t == l.t {
			out = append(out, congruence{zero, c.m, residue(c.r+l.k%c.m, c.m)})
		}
	}
	return out
}

func gcd(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// shortest finds the shortest paths from the sources, each at weight 0, by
// queue-based Bellman-Ford. It reports a negative cycle once a shortest path
// has as many arcs as there are nodes, so it repeats one.
func (s *solved) shortest(sources []int) (*paths, bool) {
	n := len(s.adj)
	p := &paths{d: make([]int64, n), has: make([]bool, n), pred: make([]int, n)}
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
			p.d[e.to], p.has[e.to], p.pred[e.to] = w, true, e.e+1
			if arcs[e.to] = arcs[u] + 1; arcs[e.to] >= n {
				p.last = e.to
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

// maxLen bounds the length of a slice or string by the largest allocation:
// the runtime refuses to allocate more than 1<<48 bytes at once on any 64-bit
// target, and no more than the address space on a 32-bit one. So the loop
// for i := 0; i <= len(s); i++ can't wrap. unsafe.Slice and unsafe.String
// aren't held to it, which the assumption that unsafe changes nothing
// covers. This is an assumption about the runtime, not about Go.
func maxLen(t types.Type, sizes types.Sizes, maxInt int64) int64 {
	var size int64
	switch u := t.Underlying().(type) {
	case *types.Slice:
		if !sized(u.Elem()) {
			return maxInt
		}
		size = sizes.Sizeof(u.Elem())
	case *types.Basic:
		if u.Info()&types.IsString == 0 {
			return maxInt
		}
		size = 1
	default:
		return maxInt
	}
	bits := 8 * sizes.Sizeof(types.Typ[types.Uintptr])
	if size <= 0 || bits > 64 {
		return maxInt
	}
	alloc := uint64(math.MaxUint64) >> (64 - bits)
	if bits == 64 {
		alloc = 1 << 48
	}
	if n := alloc / uint64(size); n < uint64(maxInt) {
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
		if Certify {
			s.certifyInfeasible()
		}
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
	if Certify {
		s.certifyBound(p, i, j)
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
