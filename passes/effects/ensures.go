package effects

import (
	"fmt"
	"go/constant"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

// maxCandidates bounds the postconditions that inference tries per function.
const maxCandidates = 32

// maxEnsuresBlocks bounds the size of a body whose postconditions are
// inferred. The prover's cost grows quickly with size, and a large body
// rarely meets a template; the bound counts blocks, not time, so that the
// facts are the same on every machine.
const maxEnsuresBlocks = 64

type slotKind int

const (
	otherSlot slotKind = iota
	intSlot
	lenSlot // a slice or string
	ptrSlot
	boolSlot
	errSlot
)

type slotInfo struct {
	slot     contract.Slot
	name     string
	kind     slotKind
	unsigned bool // an unsigned integer, which its type keeps at least 0
}

func kindOf(t types.Type) slotKind {
	if types.Identical(t, types.Universe.Lookup("error").Type()) {
		return errSlot
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsInteger != 0:
			return intSlot
		case u.Info()&types.IsBoolean != 0:
			return boolSlot
		case u.Info()&types.IsString != 0:
			return lenSlot
		}
	case *types.Slice:
		return lenSlot
	case *types.Pointer:
		return ptrSlot
	}
	return otherSlot
}

// candidates returns the postconditions that inference tries for fn, from
// templates over its parameters and results: bounds on integer results,
// lengths of slice and string results, results that aren't nil, the usual
// found-or-minus-one result, and each of those guarded by a bool result
// being false or an error result being non-nil.
func candidates(fn *ssa.Function) []contract.Pred {
	if len(fn.Blocks) > maxEnsuresBlocks {
		return nil
	}
	var params, results []slotInfo
	for i, p := range fn.Params {
		params = append(params, slotInfo{slot: contract.Slot{Index: i}, name: p.Name(), kind: kindOf(p.Type())})
	}
	res := fn.Signature.Results()
	for i := range res.Len() {
		name := res.At(i).Name()
		if name == "" || name == "_" {
			name = fmt.Sprintf("r%d", i)
		}
		t := res.At(i).Type()
		b, ok := t.Underlying().(*types.Basic)
		results = append(results, slotInfo{contract.Slot{Result: true, Index: i}, name, kindOf(t), ok && b.Info()&types.IsUnsigned != 0})
	}
	zero := contract.Atom{Kind: contract.Zero}
	val := func(s slotInfo) contract.Atom { return contract.Atom{Kind: contract.Value, Slot: s.slot} }
	ln := func(s slotInfo) contract.Atom { return contract.Atom{Kind: contract.Len, Slot: s.slot} }
	le := func(x, y contract.Atom, c int64) contract.Diff { return contract.Diff{X: x, Y: y, C: c} }
	one := func(src string, diffs ...contract.Diff) contract.Pred {
		return contract.Pred{Src: src, Cases: []contract.Conj{{Diffs: diffs}}}
	}

	var core []contract.Pred
	for _, r := range results {
		switch r.kind {
		case intSlot:
			if !r.unsigned {
				core = append(core, one("0 <= "+r.name, le(zero, val(r), 0)))
			}
			for _, s := range append(params, results...) {
				if s.kind == lenSlot {
					core = append(core,
						one(fmt.Sprintf("%s <= len(%s)", r.name, s.name), le(val(r), ln(s), 0)),
						one(fmt.Sprintf("%s < len(%s)", r.name, s.name), le(val(r), ln(s), -1)))
				}
			}
			for _, s := range params {
				switch s.kind {
				case lenSlot:
					core = append(core, contract.Pred{
						Src: fmt.Sprintf("%s == -1 || 0 <= %s && %s < len(%s)", r.name, r.name, r.name, s.name),
						Cases: []contract.Conj{
							{Diffs: []contract.Diff{le(val(r), zero, -1), le(zero, val(r), 1)}},
							{Diffs: []contract.Diff{le(zero, val(r), 0), le(val(r), ln(s), -1)}},
						},
					})
				case intSlot:
					core = append(core, one(fmt.Sprintf("%s <= %s", r.name, s.name), le(val(r), val(s), 0)))
				}
			}
		case lenSlot:
			for _, s := range params {
				switch s.kind {
				case lenSlot:
					core = append(core,
						one(fmt.Sprintf("len(%s) == len(%s)", r.name, s.name), le(ln(r), ln(s), 0), le(ln(s), ln(r), 0)),
						one(fmt.Sprintf("len(%s) <= len(%s)", r.name, s.name), le(ln(r), ln(s), 0)))
				case intSlot:
					core = append(core,
						one(fmt.Sprintf("len(%s) == %s", r.name, s.name), le(ln(r), val(s), 0), le(val(s), ln(r), 0)),
						one(fmt.Sprintf("len(%s) <= %s", r.name, s.name), le(ln(r), val(s), 0)))
				}
			}
		case ptrSlot:
			core = append(core, contract.Pred{
				Src:   r.name + " != nil",
				Cases: []contract.Conj{{Nils: []contract.NilTest{{Slot: r.slot}}}},
			})
		}
	}

	out := core
	for _, g := range results {
		var guard contract.Conj
		var src string
		switch g.kind {
		case boolSlot:
			guard, src = contract.Conj{Diffs: []contract.Diff{le(val(g), zero, 0)}}, "!"+g.name
		case errSlot:
			guard, src = contract.Conj{Nils: []contract.NilTest{{Slot: g.slot}}}, g.name+" != nil"
			out = append(out, contract.Pred{Src: src, Cases: []contract.Conj{guard}})
		default:
			continue
		}
		for _, p := range core {
			out = append(out, contract.Pred{Src: src + " || " + p.Src, Cases: append([]contract.Conj{guard}, p.Cases...)})
		}
	}
	if len(out) > maxCandidates {
		out = out[:maxCandidates]
	}
	return out
}

// implied drops each postcondition that the others imply, so that callers
// carry fewer facts, and fewer disjunctions to split on. It reads
// implication syntactically: one bound implies a weaker bound on the same
// terms, and the single-case postconditions together imply a case of
// another. Of two that imply each other, the first stays.
func implied(ps []contract.Pred) []contract.Pred {
	var out []contract.Pred
	for i, p := range ps {
		var base contract.Conj
		drop := false
		for j, q := range ps {
			if j == i || (j > i && implies(q, p) && implies(p, q)) {
				continue // the first of two equivalent ones stays
			}
			if implies(q, p) {
				drop = true
				break
			}
			if len(q.Cases) == 1 {
				base.Diffs = append(base.Diffs, q.Cases[0].Diffs...)
				base.Nils = append(base.Nils, q.Cases[0].Nils...)
				base.Mods = append(base.Mods, q.Cases[0].Mods...)
			}
		}
		if !drop {
			for _, c := range p.Cases {
				if entails(base, c) {
					drop = true
					break
				}
			}
		}
		if !drop {
			out = append(out, p)
		}
	}
	return out
}

// implies reports whether every case of q entails some case of p.
func implies(q, p contract.Pred) bool {
	for _, qc := range q.Cases {
		ok := false
		for _, pc := range p.Cases {
			if entails(qc, pc) {
				ok = true
				break
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

// entails reports whether q has, for each constraint of p, one at least as
// strong.
func entails(q, p contract.Conj) bool {
	for _, d := range p.Diffs {
		if !slices.ContainsFunc(q.Diffs, func(e contract.Diff) bool {
			return sameAtom(e.X, d.X) && sameAtom(e.Y, d.Y) && e.C <= d.C
		}) {
			return false
		}
	}
	for _, n := range p.Nils {
		if !slices.ContainsFunc(q.Nils, func(m contract.NilTest) bool {
			return m.Slot == n.Slot && m.IsNil == n.IsNil && slices.Equal(m.Path, n.Path)
		}) {
			return false
		}
	}
	for _, d := range p.Mods {
		if !slices.ContainsFunc(q.Mods, func(e contract.Mod) bool {
			return sameAtom(e.X, d.X) && e.M%d.M == 0 && e.R%d.M == d.R
		}) {
			return false
		}
	}
	return true
}

func sameAtom(a, b contract.Atom) bool {
	if a.Kind == contract.Zero || b.Kind == contract.Zero {
		return a.Kind == b.Kind
	}
	return a.Kind == b.Kind && a.Slot == b.Slot && slices.Equal(a.Path, b.Path) && a.Method == b.Method && len(a.Args) == 0 && len(b.Args) == 0
}

// decide settles what it can of each candidate from the values that fn's
// returns give, without the prover: 1 when it holds at every return, -1 when
// it fails at one, and 0 when that takes the prover. A constant gives its
// value, nil and fresh allocations give their nil-ness, and nothing is known
// of parameters.
func decide(fn *ssa.Function, cands []contract.Pred) []int {
	out := make([]int, len(cands))
	var rets []*ssa.Return
	for _, b := range fn.Blocks {
		if r, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
			rets = append(rets, r)
		}
	}
	if len(rets) == 0 {
		return out
	}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if _, ok := instr.(*ssa.Defer); ok {
				// A deferred call may change the results after a return,
				// which the prover refuses to check.
				for i := range out {
					out[i] = -1
				}
				return out
			}
		}
	}
	for i := range out {
		out[i] = 1
	}
	for _, r := range rets {
		for i, p := range cands {
			if out[i] == -1 {
				continue
			}
			v := predAt(p, r)
			if v < out[i] {
				out[i] = v
			}
		}
	}
	return out
}

// predAt evaluates p at return r: 1 true, -1 false, 0 unknown.
func predAt(p contract.Pred, r *ssa.Return) int {
	all := -1
	for _, c := range p.Cases {
		v := 1
		for _, d := range c.Diffs {
			x, ok1 := atomAt(d.X, r)
			y, ok2 := atomAt(d.Y, r)
			switch {
			case ok1 && ok2 && x-y > d.C:
				v = -1
			case !(ok1 && ok2) && v == 1:
				v = 0
			}
		}
		for _, n := range c.Nils {
			isNil, ok := nilAt(n, r)
			switch {
			case ok && isNil != n.IsNil:
				v = -1
			case !ok && v == 1:
				v = 0
			}
		}
		if len(c.Mods) > 0 && v == 1 {
			v = 0 // the prover settles congruences
		}
		if v == 1 {
			return 1
		}
		if v == 0 {
			all = 0
		}
	}
	return all
}

func resultAt(s contract.Slot, r *ssa.Return) ssa.Value {
	if !s.Result || s.Index >= len(r.Results) {
		return nil
	}
	v := r.Results[s.Index]
	for {
		switch c := v.(type) {
		case *ssa.ChangeType:
			v = c.X
			continue
		case *ssa.MakeInterface:
			return v // an interface that holds a value isn't nil
		}
		return v
	}
}

func atomAt(a contract.Atom, r *ssa.Return) (int64, bool) {
	if a.Kind == contract.Zero {
		return 0, true
	}
	if len(a.Path) > 0 {
		return 0, false
	}
	c, ok := resultAt(a.Slot, r).(*ssa.Const)
	if !ok {
		return 0, false
	}
	switch a.Kind {
	case contract.Value:
		if c.Value == nil || c.Value.Kind() != constant.Int {
			return 0, false
		}
		return constant.Int64Val(c.Value)
	case contract.Len:
		if c.Value == nil {
			return 0, true // a nil slice
		}
		if c.Value.Kind() == constant.String {
			return int64(len(constant.StringVal(c.Value))), true
		}
	}
	return 0, false
}

func nilAt(n contract.NilTest, r *ssa.Return) (isNil, ok bool) {
	if len(n.Path) > 0 {
		return false, false
	}
	switch v := resultAt(n.Slot, r).(type) {
	case *ssa.Const:
		return v.Value == nil, true
	case *ssa.Alloc, *ssa.MakeInterface, *ssa.MakeMap, *ssa.MakeChan, *ssa.MakeClosure, *ssa.Global, *ssa.Function:
		return false, true
	}
	return false, false
}
