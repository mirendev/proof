package prove

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/internal/ssavars"
)

// A ref is what a fact talks about: an SSA value, or a read from memory.
type ref struct {
	v ssa.Value
	m *memLoc
}

func (r ref) typ() types.Type {
	if r.m != nil {
		return r.m.typ
	}
	return r.v.Type()
}

// A memLoc is the value at a field path from base, in memory state ver. When
// base is a pointer, the path starts in the memory it points to and the value
// depends on the state. When base is a struct value, the path selects fields of
// that value and ver is immutable. A path through a pointer field ends one
// memLoc and starts another whose base is the pointer.
//
// Two reads of the same path in the same state see the same value, so facts
// learned from one read hold for the other. Any write that might reach the path,
// a call, or a channel operation starts a new state.
type memLoc struct {
	base ref
	idx  ref
	path string // field indices, such as "0.2"
	seg  []int
	ver  memVer
	typ  types.Type
	// offset marks the integer base + off that a predicate passes to a
	// method, as in m.Get(i+1), which has no value of its own in code.
	offset bool
	off    int64
}

// A memVer names a memory state: the one after a writing instruction, or the
// one at the start of a block where different states meet. Like an SSA value,
// a state exists only where its instruction or block dominates.
type memVer struct {
	instr ssa.Instruction
	block *ssa.BasicBlock
}

// immutable is the version of a memLoc whose base is a value.
var immutable memVer

type locKey struct {
	base ref
	path string
	ver  memVer
}

// memory holds a function's memory states.
type memory struct {
	before map[ssa.Instruction]memVer
	entry  memVer
	locs   map[locKey]*memLoc
	idxs   map[indexKey]*memLoc
	calls  map[callKey]*memLoc
	isPred func(*ssa.Function) bool
	// noWrite reports whether a call's callee promises NoWrite.
	noWrite func(*ssa.CallCommon) bool
}

type indexKey struct {
	base ref
	idx  ref
	ver  memVer
}

// after returns the state after instr runs.
func (m *memory) after(instr ssa.Instruction) memVer {
	if m.writes(instr) {
		return memVer{instr: instr}
	}
	return m.before[instr]
}

func (m *memory) loc(base ref, seg []int, ver memVer, typ types.Type) ref {
	if len(seg) == 0 && ver == immutable {
		return base
	}
	// Keep an indexed element as the base: its index is part of its
	// identity, not a field in seg. Flattening it would equate a[i].x
	// and a[j].x even when i and j differ.
	if b := base.m; b != nil && b.path != "[]" {
		if _, ok := b.typ.Underlying().(*types.Struct); ok {
			// A field of a struct that was read from memory is a longer
			// path in the same read.
			return m.loc(b.base, append(append([]int{}, b.seg...), seg...), b.ver, typ)
		}
	}
	var path []string
	for _, i := range seg {
		path = append(path, fmt.Sprint(i))
	}
	k := locKey{base, strings.Join(path, "."), ver}
	l := m.locs[k]
	if l == nil {
		l = &memLoc{base: base, path: k.path, seg: seg, ver: ver, typ: typ}
		m.locs[k] = l
	}
	return ref{m: l}
}

// index returns the element of base at idx in memory state ver, so two reads
// of the same slice, array, or string element with no intervening write share
// facts.
func (m *memory) index(base, idx ref, ver memVer, typ types.Type) ref {
	k := indexKey{base, idx, ver}
	l := m.idxs[k]
	if l == nil {
		l = &memLoc{base: base, idx: idx, path: "[]", ver: ver, typ: typ}
		if m.idxs == nil {
			m.idxs = map[indexKey]*memLoc{}
		}
		m.idxs[k] = l
	}
	return ref{m: l}
}

// call returns the result of a pure method fn on base with args in state
// ver: a read of memory like a field's, which two calls with the same
// arguments in the same state share.
func (m *memory) call(base ref, fn *types.Func, args []callArg, ver memVer) ref {
	k := callKey{base: base, fn: fn.FullName(), ver: ver}
	copy(k.args[:], args)
	l := m.calls[k]
	if l == nil {
		l = &memLoc{base: base, path: "()" + k.fn, ver: ver, typ: fn.Signature().Results().At(0).Type()}
		if m.calls == nil {
			m.calls = map[callKey]*memLoc{}
		}
		m.calls[k] = l
	}
	return ref{m: l}
}

// offset returns the integer base + k, of type typ.
func (m *memory) offset(base ref, k int64, typ types.Type) ref {
	if k == 0 {
		return base
	}
	key := locKey{base, fmt.Sprintf("%+d", k), immutable}
	l := m.locs[key]
	if l == nil {
		l = &memLoc{base: base, path: key.path, typ: typ, offset: true, off: k}
		m.locs[key] = l
	}
	return ref{m: l}
}

// A callArg is what identifies an argument of a call: an integer as a term
// plus a constant, another constant by its value, or any other value.
type callArg struct {
	t     term
	k     int64
	konst string
}

type callKey struct {
	base ref
	fn   string
	args [contract.MaxArgs]callArg
	ver  memVer
}

// newMemory computes the memory state before each instruction of fn by
// forward dataflow: a block whose predecessors end in different states starts
// a state of its own.
func newMemory(order []*ssa.BasicBlock, isPred func(*ssa.Function) bool, noWrite func(*ssa.CallCommon) bool) *memory {
	m := &memory{before: map[ssa.Instruction]memVer{}, locs: map[locKey]*memLoc{}, isPred: isPred, noWrite: noWrite}
	if len(order) == 0 {
		return m
	}
	m.entry = memVer{block: order[0]}
	out := map[*ssa.BasicBlock]memVer{}
	for changed := true; changed; {
		changed = false
		for _, b := range order {
			in, first := m.entry, true
			if b != order[0] {
				for _, p := range b.Preds {
					v, ok := out[p]
					switch {
					case !ok:
					case first:
						in, first = v, false
					case v != in:
						in = memVer{block: b}
					}
				}
			}
			v := in
			for _, instr := range b.Instrs {
				m.before[instr] = v
				v = m.after(instr)
			}
			if old, ok := out[b]; !ok || old != v {
				out[b] = v
				changed = true
			}
		}
	}
	return m
}

// writes reports whether an instruction may change memory that a field path
// reads. Writes to a local variable whose address doesn't escape don't count,
// so storing parameters that predicates capture keeps the entry state. A
// goroutine's writes become visible only at a channel operation or a call,
// which do count; data races are out of scope.
func (m *memory) writes(instr ssa.Instruction) bool {
	switch i := instr.(type) {
	case *ssa.Store:
		alloc, ok := i.Addr.(*ssa.Alloc)
		return !ok || !ssavars.LocalVar(alloc, m.isPred)
	case *ssa.Send, *ssa.Select, *ssa.RunDefers:
		return true
	case *ssa.UnOp:
		return i.Op == token.ARROW
	case *ssa.Call:
		if b, ok := i.Call.Value.(*ssa.Builtin); ok {
			switch b.Name() {
			case "len", "cap", "min", "max", "print", "println", "real", "imag", "complex", "ssa:wrapnilchk":
				return false
			}
			return true
		}
		if fn := i.Call.StaticCallee(); fn != nil && fn.Pkg != nil && fn.Pkg.Pkg.Path() == constrainPath {
			return false
		}
		return !m.noWrite(&i.Call)
	}
	return false
}

const constrainPath = "miren.dev/proof/constrain"
