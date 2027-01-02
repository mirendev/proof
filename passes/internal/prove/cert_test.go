package prove

import (
	"go/constant"
	"go/types"
	"math/big"
	"math/rand/v2"
	"testing"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

// TestCheckerRejectsWrongCertificates gives the checker the certificates
// that the search finds for random facts, which it must accept, and each of
// them broken in ways that make it wrong for certain, which it must reject.
func TestCheckerRejectsWrongCertificates(t *testing.T) {
	Certify = true
	defer func() { Certify = false }()
	sizes := types.SizesFor("gc", "amd64")
	noWhere := func(types.Type) *contract.Refinement { return nil }
	r := rand.New(rand.NewPCG(1, 2))
	var accepted, rejected, rounds, modContras int
	for round := range 2000 {
		terms := []term{zero}
		for k := range 2 + r.IntN(5) {
			terms = append(terms, term{contract.Value, ref{v: ssa.NewConst(constant.MakeInt64(int64(k)), types.Typ[types.Int])}})
		}
		var f facts
		for range 1 + r.IntN(3*len(terms)) {
			x, y := terms[r.IntN(len(terms))], terms[r.IntN(len(terms))]
			if x != y {
				f.diffs = append(f.diffs, diff{x, y, int64(r.IntN(21) - 8)})
			}
		}
		for range r.IntN(3) {
			m := int64(2 + r.IntN(7))
			f.mods = append(f.mods, congruence{terms[1+r.IntN(len(terms)-1)], m, int64(r.IntN(int(m)))})
		}
		s := solve(f, sizes, noWhere)
		// minFact is the tightest fact between two terms that aren't zero,
		// which only facts can justify.
		minFact := func(x, y term) (int64, bool) {
			best, ok := int64(0), false
			for _, d := range f.diffs {
				if d.x == x && d.y == y && (!ok || d.c < best) {
					best, ok = d.c, true
				}
			}
			return best, ok
		}
		edges := s.certEdges
		accept := func(chain []certEdge, from, to term, most *big.Int, what string) {
			if err := checkChain(f, sizes, noWhere, chain, from, to, most); err != nil {
				t.Fatalf("round %d: rejected a right %s: %v", round, what, err)
			}
			accepted++
		}
		reject := func(chain []certEdge, from, to term, most *big.Int, what string) {
			if checkChain(f, sizes, noWhere, chain, from, to, most) == nil {
				t.Fatalf("round %d: accepted %s", round, what)
			}
			rejected++
		}
		if s.infeasible && s.modContra != nil {
			c := *s.modContra
			if err := checkModContradiction(f, sizes, noWhere, c); err != nil {
				t.Fatalf("round %d: rejected a right remainder contradiction: %v", round, err)
			}
			accepted++
			bad := c
			bad.a.k++ // the paths no longer give this distance
			if checkModContradiction(f, sizes, noWhere, bad) == nil {
				t.Fatalf("round %d: accepted a remainder contradiction with a wrong distance", round)
			}
			rejected++
			modContras++
			continue
		}
		if s.infeasible {
			cycle := s.exactCycle()
			if cycle == nil {
				t.Fatalf("round %d: infeasible, but no cycle", round)
			}
			c := edges(cycle)
			at := c[0].d.y
			accept(c, at, at, nil, "cycle")
			sum := int64(0)
			for _, e := range c {
				sum += e.d.c
			}
			heavier := append([]certEdge(nil), c...)
			heavier[0].d.c -= sum // the cycle now weighs 0
			reject(heavier, at, at, nil, "a cycle that weighs 0")
			continue
		}
		for i := range s.terms {
			p, _ := s.shortest([]int{i})
			for j := range s.terms {
				if i == j || !p.has[j] {
					continue
				}
				chain, err := s.pathTo(p, i, j)
				if err != nil {
					t.Fatalf("round %d: %v", round, err)
				}
				c := edges(chain)
				from, to := s.terms[i], s.terms[j]
				accept(c, from, to, big.NewInt(p.d[j]), "path")
				reject(c, from, to, big.NewInt(p.d[j]-1), "a bound tighter than the path")
				if len(c) >= 2 {
					for k := range c {
						short := append(append([]certEdge(nil), c[:k]...), c[k+1:]...)
						if k == 0 || k == len(c)-1 {
							// Dropping an end changes where the path
							// starts or ends.
							reject(short, from, to, big.NewInt(p.d[j]), "a path without its first or last edge")
							continue
						}
						reject(short, from, to, big.NewInt(p.d[j]), "a path with a gap")
					}
				}
				for k, ce := range c {
					e := ce.d
					if ce.round != nil {
						// A rounded edge one tighter than the rounding
						// gives, and one with its remainder's fact changed.
						tight := append([]certEdge(nil), c...)
						tight[k].d.c--
						reject(tight, from, to, big.NewInt(p.d[j]-1), "a rounded edge tighter than its remainder allows")
						other := *ce.round
						other.mod.fact.r = (other.mod.fact.r + 1) % other.mod.fact.m
						wrong := append([]certEdge(nil), c...)
						wrong[k].round = &other
						reject(wrong, from, to, big.NewInt(p.d[j]), "a rounded edge with a remainder that is no fact")
						rounds++
						continue
					}
					if e.x == zero || e.y == zero {
						continue
					}
					if m, ok := minFact(e.x, e.y); ok {
						stronger := append([]certEdge(nil), c...)
						stronger[k].d.c = m - 1
						reject(stronger, from, to, big.NewInt(p.d[j]-e.c+m-1), "an edge stronger than any fact")
					}
				}
			}
		}
	}
	t.Logf("accepted %d right certificates and rejected %d wrong ones, %d with rounded edges and %d remainder contradictions", accepted, rejected, rounds, modContras)
	if rounds == 0 || modContras == 0 {
		t.Errorf("the random facts made %d rounded edges and %d remainder contradictions", rounds, modContras)
	}
	if rejected < 1000 {
		t.Errorf("only %d wrong certificates", rejected)
	}
}
