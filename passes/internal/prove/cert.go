package prove

import (
	"errors"
	"fmt"
	"go/types"
	"math"
	"math/big"
	"slices"
	"sync"

	"miren.dev/proof/passes/contract"
)

// Certify makes the solver check every bound it reports, and every
// contradiction it finds, with a certificate: the path of edges that gives
// the bound, or the negative cycle, and for an edge that a remainder rounded,
// the remainder and the bound it rounded. checkChain replays it without the
// search, so a bug in the search can't make a false bound pass. It can't
// catch a wrong fact, such as a wrong model of an SSA instruction. Tests set
// it.
var Certify bool

// Certs counts the certificates since the last Reset.
var Certs struct {
	sync.Mutex
	// Checked counts certificates that the checker accepted.
	Checked int
	// Uncovered counts answers without a certificate: a bound through an
	// edge whose rounding the solver couldn't record a proof for.
	Uncovered int
	// Contradictions counts the checked bounds whose certificate is a
	// negative cycle that the search didn't notice, since its path weights
	// saturate.
	Contradictions int
	// Failed lists certificates that the checker rejected.
	Failed []string
}

// A certEdge is an edge of a certificate: a difference, and when a
// remainder rounded it, the proof of that.
type certEdge struct {
	d     diff
	round *roundProof
}

// A roundProof shows that t's constant bound, rounded to t's remainder,
// gives the edge: base is a path that bounds t - 0 <= w when upper, or
// 0 - t <= w, and mod shows t's remainder.
type roundProof struct {
	upper bool
	base  []certEdge
	w     int64
	mod   modProof
}

// A modProof shows t ≡ fact.r + k (mod fact.m): fact is one of the facts'
// congruences, and fwd and back are paths that make t = fact.t + k.
type modProof struct {
	fact      congruence
	t         term
	k         int64
	fwd, back []certEdge
}

func (m modProof) residue() int64 { return residue(m.fact.r+m.k%m.fact.m, m.fact.m) }

// A modContradiction shows that remainders contradict each other: a's term
// is the constant 0 with a remainder other than 0, or, with b, one term has
// two remainders that disagree modulo the gcd of their moduli.
type modContradiction struct {
	a modProof
	b *modProof
}

func certified(err error, uncovered bool, what string) {
	Certs.Lock()
	defer Certs.Unlock()
	switch {
	case uncovered:
		Certs.Uncovered++
	case err != nil:
		Certs.Failed = append(Certs.Failed, fmt.Sprintf("%s: %v", what, err))
	default:
		Certs.Checked++
	}
}

// certifyBound checks the bound p gives on x - y, where x is node j and y is
// node i, the source of p.
func (s *solved) certifyBound(p *paths, i, j int) {
	chain, err := s.pathTo(p, i, j)
	if err == nil && s.unproved(chain) {
		certified(nil, true, "bound")
		return
	}
	if err == nil {
		if err = s.check(chain, s.terms[i], s.terms[j], big.NewInt(p.d[j])); err == nil {
			certified(nil, false, "bound")
			return
		}
	}
	// Path weights saturate at the minimum, which can stop the search
	// before it notices a negative cycle. Any bound holds when the facts
	// contradict each other, so the cycle certifies it instead.
	if cycle := s.exactCycle(); cycle != nil {
		if s.unproved(cycle) {
			certified(nil, true, "bound")
			return
		}
		if s.check(cycle, s.edges[cycle[0]].y, s.edges[cycle[0]].y, nil) == nil {
			certified(nil, false, "bound")
			Certs.Lock()
			Certs.Contradictions++
			Certs.Unlock()
			return
		}
	}
	certified(err, false, "bound")
}

// pathTo returns the edges of p's path from node i to node j.
func (s *solved) pathTo(p *paths, i, j int) ([]int, error) {
	var chain []int
	for u := j; u != i; {
		e := p.pred[u] - 1
		if e < 0 || len(chain) > len(s.terms) {
			return nil, errors.New("the search has no path for it")
		}
		chain = append(chain, e)
		u = s.idx[s.edges[e].y]
	}
	slices.Reverse(chain)
	return chain, nil
}

// exactCycle looks for a negative cycle by Bellman-Ford in exact
// arithmetic, from every node at once, and returns it as edge indexes, or
// nil. It is slow, and runs only when a certificate from the search fails.
func (s *solved) exactCycle() []int {
	n := len(s.terms)
	dist := make([]*big.Int, n)
	pred := make([]int, n)
	for v := range dist {
		dist[v], pred[v] = new(big.Int), -1
	}
	last := -1
	for range n {
		last = -1
		for k, e := range s.edges {
			u, v := s.idx[e.y], s.idx[e.x]
			if w := new(big.Int).Add(dist[u], big.NewInt(e.c)); w.Cmp(dist[v]) < 0 {
				dist[v], pred[v], last = w, k, v
			}
		}
		if last < 0 {
			return nil
		}
	}
	// An edge still relaxed after n rounds: walking back n edges ends on a
	// cycle.
	u := last
	for range n {
		u = s.idx[s.edges[pred[u]].y]
	}
	var cycle []int
	for v := u; ; {
		cycle = append(cycle, pred[v])
		if v = s.idx[s.edges[pred[v]].y]; v == u {
			break
		}
	}
	slices.Reverse(cycle)
	return cycle
}

// certifyInfeasible checks that the facts contradict each other.
func (s *solved) certifyInfeasible() {
	if s.modContra != nil {
		certified(checkModContradiction(s.f, s.sizes, s.refine, *s.modContra), false, "contradiction")
		return
	}
	if s.cycle == nil {
		certified(errors.New("no cycle"), false, "contradiction")
		return
	}
	if s.unproved(s.cycle) {
		certified(nil, true, "contradiction")
		return
	}
	certified(s.check(s.cycle, s.edges[s.cycle[0]].y, s.edges[s.cycle[0]].y, nil), false, "contradiction")
}

// unproved reports whether chain has a rounded edge without a proof.
func (s *solved) unproved(chain []int) bool {
	for _, e := range chain {
		if e < len(s.rounded) && s.rounded[e] && s.proofs[e] == nil {
			return true
		}
	}
	return false
}

// certEdges turns edge indexes into a certificate's edges.
func (s *solved) certEdges(chain []int) []certEdge {
	out := make([]certEdge, len(chain))
	for k, e := range chain {
		out[k] = certEdge{s.edges[e], s.proofs[e]}
	}
	return out
}

// chainOf returns the search's path for the bound on x - y and its weight.
func (s *solved) chainOf(x, y term) ([]certEdge, int64, bool) {
	if x == y {
		return nil, 0, true
	}
	w, ok := s.bound(x, y)
	if !ok {
		return nil, 0, false
	}
	chain, err := s.pathTo(s.paths[s.idx[y]], s.idx[y], s.idx[x])
	if err != nil || s.unproved(chain) {
		return nil, 0, false
	}
	return s.certEdges(chain), w, true
}

// modProofOf records why u ≡ c.r + k (mod c.m), where c is a fact and the
// facts make u = c.t + k, or returns false.
func (s *solved) modProofOf(c congruence, u term, k int64) (modProof, bool) {
	fwd, w1, ok1 := s.chainOf(u, c.t)
	back, w2, ok2 := s.chainOf(c.t, u)
	if !ok1 || !ok2 || w1 != k || w2 != -k {
		return modProof{}, false
	}
	m := modProof{c, u, k, fwd, back}
	if checkMod(s.f, s.sizes, s.refine, m) != nil {
		return modProof{}, false
	}
	return m, true
}

func (s *solved) check(chain []int, from, to term, most *big.Int) error {
	return checkChain(s.f, s.sizes, s.refine, s.certEdges(chain), from, to, most)
}

// checkChain is the certificate checker. It accepts when chain is a path of
// edges from `from` to `to` whose exact weight is at most most, or, with a nil
// most, a cycle whose weight is negative, and each edge follows from facts
// alone: it is one of f's differences, or a weaker one, a bound that the
// type of a term gives, or a bound rounded to a remainder, with its proof.
// It uses nothing that the search computed.
func checkChain(f facts, sizes types.Sizes, refine func(types.Type) *contract.Refinement, chain []certEdge, from, to term, most *big.Int) error {
	if len(chain) == 0 {
		if most != nil && from == to && most.Sign() >= 0 {
			return nil
		}
		return errors.New("no edges")
	}
	sum := new(big.Int)
	at := from
	for k, ce := range chain {
		e := ce.d
		if e.y != at {
			return fmt.Errorf("edge %d starts at another term than edge %d ends at", k, k-1)
		}
		if ce.round != nil {
			if err := checkRound(f, sizes, refine, e, *ce.round); err != nil {
				return fmt.Errorf("edge %d: %v", k, err)
			}
		} else if !justified(f, sizes, refine, e) {
			return fmt.Errorf("edge %d, %v - %v <= %d, follows from no fact", k, e.x.kind, e.y.kind, e.c)
		}
		sum.Add(sum, big.NewInt(e.c))
		at = e.x
	}
	if at != to {
		return errors.New("the path ends at another term")
	}
	if most == nil {
		if sum.Sign() >= 0 {
			return fmt.Errorf("the cycle weighs %v, which isn't negative", sum)
		}
		return nil
	}
	if sum.Cmp(most) > 0 {
		return fmt.Errorf("the path weighs %v, more than the bound %v", sum, most)
	}
	return nil
}

// checkMod checks that m's fact is one of f's congruences and that its
// paths make m.t = fact.t + k.
func checkMod(f facts, sizes types.Sizes, refine func(types.Type) *contract.Refinement, m modProof) error {
	if m.fact.m < 2 || !slices.Contains(f.mods, m.fact) {
		return errors.New("the remainder is no fact")
	}
	if err := checkChain(f, sizes, refine, m.fwd, m.fact.t, m.t, big.NewInt(m.k)); err != nil {
		return fmt.Errorf("the upper path of the remainder: %v", err)
	}
	if err := checkChain(f, sizes, refine, m.back, m.t, m.fact.t, big.NewInt(-m.k)); err != nil {
		return fmt.Errorf("the lower path of the remainder: %v", err)
	}
	return nil
}

// checkRound checks that e is t's bound rounded to t's remainder.
func checkRound(f facts, sizes types.Sizes, refine func(types.Type) *contract.Refinement, e diff, p roundProof) error {
	if err := checkMod(f, sizes, refine, p.mod); err != nil {
		return err
	}
	t, m, res := p.mod.t, big.NewInt(p.mod.fact.m), big.NewInt(p.mod.residue())
	w := big.NewInt(p.w)
	// The tightest bound that the remainder allows, in exact arithmetic:
	// the largest value <= w with residue res for an upper bound on t, and
	// for the lower bound 0 - t <= w, the same for -t, whose residue is
	// -res.
	want := new(big.Int)
	if p.upper {
		if e.x != t || e.y != zero {
			return errors.New("the rounded edge isn't the remainder's term's upper bound")
		}
		if err := checkChain(f, sizes, refine, p.base, zero, t, w); err != nil {
			return fmt.Errorf("the bound it rounds: %v", err)
		}
		want.Sub(w, new(big.Int).Mod(new(big.Int).Sub(w, res), m))
	} else {
		if e.x != zero || e.y != t {
			return errors.New("the rounded edge isn't the remainder's term's lower bound")
		}
		if err := checkChain(f, sizes, refine, p.base, t, zero, w); err != nil {
			return fmt.Errorf("the bound it rounds: %v", err)
		}
		want.Sub(w, new(big.Int).Mod(new(big.Int).Add(w, res), m))
	}
	if big.NewInt(e.c).Cmp(want) < 0 {
		return fmt.Errorf("the edge's %d is tighter than the rounding allows, %v", e.c, want)
	}
	return nil
}

// checkModContradiction checks that remainders contradict each other.
func checkModContradiction(f facts, sizes types.Sizes, refine func(types.Type) *contract.Refinement, c modContradiction) error {
	if err := checkMod(f, sizes, refine, c.a); err != nil {
		return err
	}
	if c.b == nil {
		if c.a.t != zero || c.a.residue() == 0 {
			return errors.New("the remainder doesn't contradict a constant")
		}
		return nil
	}
	if err := checkMod(f, sizes, refine, *c.b); err != nil {
		return err
	}
	if c.a.t != c.b.t || (c.a.residue()-c.b.residue())%gcd(c.a.fact.m, c.b.fact.m) == 0 {
		return errors.New("the remainders agree")
	}
	return nil
}

// findCycle returns a negative cycle from the predecessors of a search that
// found one, or nil. Walking back as many edges as there are nodes from the
// node whose path repeated one ends on the cycle.
func (s *solved) findCycle(p *paths) []int {
	u := p.last
	for range len(s.terms) {
		e := p.pred[u] - 1
		if e < 0 {
			return nil
		}
		u = s.idx[s.edges[e].y]
	}
	var cycle []int
	for v := u; ; {
		e := p.pred[v] - 1
		if e < 0 || len(cycle) > len(s.terms) {
			return nil
		}
		cycle = append(cycle, e)
		if v = s.idx[s.edges[e].y]; v == u {
			break
		}
	}
	slices.Reverse(cycle)
	return cycle
}

// justified reports whether e, x - y <= c, follows from one fact.
func justified(f facts, sizes types.Sizes, refine func(types.Type) *contract.Refinement, e diff) bool {
	for _, d := range f.diffs {
		if d.x == e.x && d.y == e.y && d.c <= e.c {
			return true
		}
	}
	x, y := e.x, e.y
	_, maxInt, _ := contract.Range(types.Typ[types.Int], sizes)
	switch {
	case y == zero && x.kind == contract.Value:
		if _, hi, ok := contract.Range(x.r.typ(), sizes); ok && hi <= e.c {
			return true
		}
	case x == zero && y.kind == contract.Value:
		if lo, _, _ := contract.Range(y.r.typ(), sizes); lo > math.MinInt64 && -lo <= e.c {
			return true
		}
	case y == zero && (x.kind == contract.Len || x.kind == contract.Cap):
		if maxLen(x.r.typ(), sizes, maxInt) <= e.c {
			return true
		}
	case x == zero && (y.kind == contract.Len || y.kind == contract.Cap):
		if e.c >= 0 {
			return true
		}
	case x.kind == contract.Len && y == (term{contract.Cap, x.r}):
		if e.c >= 0 {
			return true
		}
	}
	// A Where bounds a value that the code didn't make.
	t := x
	if t == zero {
		t = y
	}
	if t == zero || made(t.r) {
		return false
	}
	rf := refine(t.r.typ())
	if rf == nil {
		return false
	}
	lo, hasLo, hi, hasHi := rf.Bounds(t.kind)
	switch {
	case y == zero && x == t:
		return hasHi && hi <= e.c
	case x == zero && y == t:
		return hasLo && lo > math.MinInt64 && -lo <= e.c
	}
	return false
}
