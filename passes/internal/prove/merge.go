package prove

import (
	"go/types"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/internal/ssavars"
)

// A merge is a value that a block takes from its predecessors: an SSA phi,
// or a local variable read at the start of a block where paths meet. go/ssa
// keeps a variable in memory, without phis, when a predicate captures it, as
// constrain.Requires(func() bool { return len(b) > 0 }) captures b; a loop
// that reassigns b still merges its values at the header, and the prover
// bounds such a merge as it bounds a phi.
type merge struct {
	phi   *ssa.Phi
	alloc *ssa.Alloc
	block *ssa.BasicBlock
}

func (m merge) Block() *ssa.BasicBlock {
	if m.phi != nil {
		return m.phi.Block()
	}
	return m.block
}

func (m merge) Type() types.Type {
	if m.phi != nil {
		return m.phi.Type()
	}
	return m.alloc.Type().(*types.Pointer).Elem()
}

// mergeRef names the merged value.
func (a *analyzer) mergeRef(m merge) ref {
	if m.phi != nil {
		return ref{v: m.phi}
	}
	return a.mem.loc(ref{v: m.alloc}, nil, memVer{block: m.block}, m.Type())
}

// incoming returns the value that m takes along its block's edge i.
func (a *analyzer) incoming(m merge, i int) (ref, bool) {
	if m.phi != nil {
		return a.canon(m.phi.Edges[i]), true
	}
	return a.varAtEnd(m.alloc, m.block.Preds[i])
}

// merges returns the values that b merges: its phis of integer, slice or
// string type, then the tracked variables that exist before b, when b has
// more than one predecessor.
func (a *analyzer) merges(b *ssa.BasicBlock) []merge {
	var out []merge
	for _, instr := range b.Instrs {
		phi, ok := instr.(*ssa.Phi)
		if !ok {
			break
		}
		if _, ok := phiKind(phi.Type()); ok {
			out = append(out, merge{phi: phi})
		}
	}
	if len(b.Preds) < 2 {
		return out
	}
	for _, alloc := range a.trackedVars() {
		if d := alloc.Block(); d != b && d.Dominates(b) {
			out = append(out, merge{alloc: alloc, block: b})
		}
	}
	return out
}

// trackedVars returns the variables that go/ssa keeps in memory only
// because predicates capture them, that the function assigns more than once,
// and whose values the prover reads: integers, slices and strings. Nothing
// else can write them, so each read sees the last store on its path.
func (a *analyzer) trackedVars() []*ssa.Alloc {
	if a.tracked != nil {
		return a.tracked
	}
	a.tracked = []*ssa.Alloc{}
	for _, b := range a.fn.Blocks {
		for _, instr := range b.Instrs {
			alloc, ok := instr.(*ssa.Alloc)
			if !ok {
				continue
			}
			if _, ok := phiKind(alloc.Type().(*types.Pointer).Elem()); !ok {
				continue
			}
			if ssavars.LocalVar(alloc, a.isPredFn) && a.frozen(alloc) == nil {
				a.tracked = append(a.tracked, alloc)
			}
		}
	}
	return a.tracked
}

func (a *analyzer) isTracked(v ssa.Value) (*ssa.Alloc, bool) {
	alloc, ok := v.(*ssa.Alloc)
	if !ok {
		return nil, false
	}
	for _, t := range a.trackedVars() {
		if t == alloc {
			return alloc, true
		}
	}
	return nil, false
}

// varBefore returns the value of a tracked variable just before instr: the
// last store to it before instr in its block, or its value at the block's
// start.
func (a *analyzer) varBefore(alloc *ssa.Alloc, instr ssa.Instruction) (ref, bool) {
	b := instr.Block()
	for i := len(b.Instrs) - 1; i >= 0; i-- {
		if b.Instrs[i] == instr {
			return a.varIn(alloc, b, i)
		}
	}
	return ref{}, false
}

// varAtEnd returns the value of a tracked variable at the end of b.
func (a *analyzer) varAtEnd(alloc *ssa.Alloc, b *ssa.BasicBlock) (ref, bool) {
	return a.varIn(alloc, b, len(b.Instrs))
}

// varIn returns the value of a tracked variable before b's instruction n.
// Reaching the variable's own allocation means no store reached the read,
// which the prover doesn't name.
func (a *analyzer) varIn(alloc *ssa.Alloc, b *ssa.BasicBlock, n int) (ref, bool) {
	for i := n - 1; i >= 0; i-- {
		switch instr := b.Instrs[i].(type) {
		case *ssa.Store:
			if instr.Addr == alloc {
				return a.canon(instr.Val), true
			}
		case *ssa.Alloc:
			if instr == alloc {
				return ref{}, false
			}
		}
	}
	switch len(b.Preds) {
	case 0:
		return ref{}, false
	case 1:
		return a.varAtEnd(alloc, b.Preds[0])
	}
	return a.mergeRef(merge{alloc: alloc, block: b}), true
}
