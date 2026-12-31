package prove

import (
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

type globalKind uint8

const (
	gvUnknown globalKind = iota
	gvInt                // integer or bool (bool is 0 or 1)
	gvString             // string (len is len(strVal))
	gvStruct             // struct (nil field entry = zero; unknownVal = non-constant)
	gvArray              // array (omitted elem = zero; unknownVal = non-constant)
	gvSlice              // slice (val = len, capVal = cap or -1; elems/strVal if elemsImmutable)
	gvPtr                // pointer (pointee != nil if target is immutable)
	gvOther              // map/chan/func/interface (only nilness tracked)
)

type nilState uint8

const (
	nilUnknown nilState = iota
	nilTrue
	nilFalse
)

// maxGlobalElems caps element fan-out when bounding dynamic indexes into an
// immutable global array, slice, or string.
const maxGlobalElems = 256

// globalVal holds the constant initializer value of an effectively-immutable
// package global, or a field or element inside it.
type globalVal struct {
	kind           globalKind
	typ            types.Type
	val            int64                // gvInt: value; gvSlice: len
	capVal         int64                // gvSlice: cap, or -1 if unknown
	strVal         string               // gvString, or gvSlice converted from string
	nilness        nilState             // nilTrue / nilFalse / nilUnknown
	fields         []*globalVal         // gvStruct
	elems          map[int64]*globalVal // gvArray / gvSlice
	elemsImmutable bool                 // gvSlice: backing elements cannot mutate
	pointee        *globalVal           // gvPtr: immutable target, or nil
}

var unknownVal = &globalVal{kind: gvUnknown}

func zeroVal(t types.Type) *globalVal {
	if t == nil {
		return unknownVal
	}
	if isInteger(t) || isBool(t) {
		return &globalVal{kind: gvInt, typ: t}
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if u.Info()&types.IsString != 0 {
			return &globalVal{kind: gvString, typ: t}
		}
	case *types.Struct:
		return &globalVal{kind: gvStruct, typ: t}
	case *types.Array:
		return &globalVal{kind: gvArray, typ: t}
	case *types.Slice:
		return &globalVal{kind: gvSlice, typ: t, nilness: nilTrue}
	case *types.Pointer:
		return &globalVal{kind: gvPtr, typ: t, nilness: nilTrue}
	case *types.Map, *types.Chan, *types.Signature, *types.Interface:
		return &globalVal{kind: gvOther, typ: t, nilness: nilTrue}
	}
	return unknownVal
}

// seqInfo returns the length, element type, and optional backing string for an
// indexable globalVal (string, array, or element-immutable slice).
func (v *globalVal) seqInfo() (length int64, elemType types.Type, str string, ok bool) {
	if v == nil {
		return 0, nil, "", false
	}
	switch v.kind {
	case gvString:
		return int64(len(v.strVal)), types.Typ[types.Byte], v.strVal, true
	case gvArray:
		arr := v.typ.Underlying().(*types.Array)
		return arr.Len(), arr.Elem(), "", true
	case gvSlice:
		if !v.elemsImmutable {
			return 0, nil, "", false
		}
		return v.val, v.typ.Underlying().(*types.Slice).Elem(), v.strVal, true
	}
	return 0, nil, "", false
}

func (v *globalVal) field(idx int) *globalVal {
	if v == nil || v.kind != gvStruct {
		return nil
	}
	st, ok := v.typ.Underlying().(*types.Struct)
	if !ok || idx < 0 || idx >= st.NumFields() {
		return nil
	}
	if idx < len(v.fields) && v.fields[idx] != nil {
		if v.fields[idx].kind == gvUnknown {
			return nil
		}
		return v.fields[idx]
	}
	if z := zeroVal(st.Field(idx).Type()); z.kind != gvUnknown {
		return z
	}
	return nil
}

func (v *globalVal) elem(idx int64) *globalVal {
	length, elemType, str, ok := v.seqInfo()
	if !ok || idx < 0 || idx >= length {
		return nil
	}
	if str != "" {
		return &globalVal{kind: gvInt, val: int64(str[idx]), typ: elemType}
	}
	if e, ok := v.elems[idx]; ok {
		if e == nil || e.kind == gvUnknown {
			return nil
		}
		return e
	}
	if z := zeroVal(elemType); z.kind != gvUnknown {
		return z
	}
	return nil
}

func (v *globalVal) deref() *globalVal {
	if v == nil || v.kind != gvPtr || v.pointee == nil || v.pointee.kind == gvUnknown {
		return nil
	}
	return v.pointee
}

func (v *globalVal) lenVal(kind contract.AtomKind) (int64, bool) {
	if v == nil {
		return 0, false
	}
	switch v.kind {
	case gvString:
		return int64(len(v.strVal)), kind == contract.Len
	case gvSlice:
		if kind == contract.Len {
			return v.val, true
		}
		return v.capVal, kind == contract.Cap && v.capVal >= 0
	case gvArray:
		return v.typ.Underlying().(*types.Array).Len(), kind == contract.Len || kind == contract.Cap
	}
	return 0, false
}

// A gstep is one access step from a root package global down to a ref.
type gstepKind uint8

const (
	gstepField gstepKind = iota
	gstepIndex
	gstepDynIndex
	gstepDeref
)

type gstep struct {
	kind  gstepKind
	field int
	idx   int64
}

func (v *globalVal) step(s gstep) *globalVal {
	switch s.kind {
	case gstepField:
		return v.field(s.field)
	case gstepIndex:
		return v.elem(s.idx)
	case gstepDeref:
		return v.deref()
	}
	return nil
}

// globalPath extracts the root immutable global and forward access path for r.
// When asAddr is true, r is an address pointing into storage; otherwise r is a
// value read from storage. It never calls a.canon, so chained dereferences stay
// linear.
func (a *analyzer) globalPath(r ref, asAddr bool, buf *[8]gstep) (root *globalVal, steps []gstep, hasDyn bool, ok bool) {
	if len(a.globals) == 0 || a.fn == a.initFn {
		return nil, nil, false, false
	}
	steps = buf[:0]
	finish := func(g *ssa.Global, deref bool) (*globalVal, []gstep, bool, bool) {
		root = a.globals[g]
		if root == nil {
			return nil, nil, false, false
		}
		if deref {
			steps = append(steps, gstep{kind: gstepDeref})
		}
		slices.Reverse(steps)
		return root, steps, hasDyn, true
	}
	pushIndex := func(l lin, isLin bool) {
		if isLin && l.t == zero {
			steps = append(steps, gstep{kind: gstepIndex, idx: l.k})
		} else {
			steps = append(steps, gstep{kind: gstepDynIndex})
			hasDyn = true
		}
	}

	cur, addr := r, asAddr
	for {
		if addr {
			if cur.m != nil {
				steps = append(steps, gstep{kind: gstepDeref})
				addr = false
				continue
			}
			switch x := cur.v.(type) {
			case *ssa.Global:
				return finish(x, false)
			case *ssa.ChangeType:
				cur = ref{v: x.X}
			case *ssa.FieldAddr:
				steps = append(steps, gstep{kind: gstepField, field: x.Field})
				cur = ref{v: x.X}
			case *ssa.IndexAddr:
				l, isLin := a.lin(x.Index)
				pushIndex(l, isLin)
				cur = ref{v: x.X}
				_, addr = x.X.Type().Underlying().(*types.Pointer)
			case *ssa.UnOp:
				if g, ok := x.X.(*ssa.Global); x.Op == token.MUL && ok {
					return finish(g, true)
				}
				return nil, nil, false, false
			default:
				return nil, nil, false, false
			}
			continue
		}
		if cur.m != nil {
			m := cur.m
			if m.offset || strings.HasPrefix(m.path, "()") {
				return nil, nil, false, false
			}
			if m.path == "[]" {
				l, isLin := a.linRef(m.idx)
				pushIndex(l, isLin)
				cur = m.base
				_, addr = m.base.typ().Underlying().(*types.Pointer)
				continue
			}
			for i := len(m.seg) - 1; i >= 0; i-- {
				steps = append(steps, gstep{kind: gstepField, field: m.seg[i]})
			}
			cur = m.base
			addr = m.ver != immutable
			continue
		}
		if u, ok := cur.v.(*ssa.UnOp); ok && u.Op == token.MUL {
			if g, ok := u.X.(*ssa.Global); ok {
				return finish(g, false)
			}
		}
		return nil, nil, false, false
	}
}

// globalVal returns the constant value of r along a constant path from an
// effectively-immutable global, or nil.
func (a *analyzer) globalVal(r ref) *globalVal {
	if r.m == nil {
		return nil
	}
	var buf [8]gstep
	root, steps, hasDyn, ok := a.globalPath(r, false, &buf)
	if !ok || hasDyn {
		return nil
	}
	cur := root
	for _, s := range steps {
		cur = cur.step(s)
	}
	if cur == nil || cur.kind == gvUnknown {
		return nil
	}
	return cur
}

// globalVals returns all possible constant values of r (including through
// dynamic indexes into an immutable global), or nil.
func (a *analyzer) globalVals(r ref) []*globalVal {
	if r.m == nil {
		return nil
	}
	var buf [8]gstep
	root, steps, _, ok := a.globalPath(r, false, &buf)
	if !ok || root.kind == gvUnknown {
		return nil
	}
	vals := []*globalVal{root}
	for _, s := range steps {
		if s.kind == gstepDynIndex {
			vals = expandElems(vals)
		} else {
			next := make([]*globalVal, 0, len(vals))
			for _, v := range vals {
				nv := v.step(s)
				if nv == nil || nv.kind == gvUnknown {
					return nil
				}
				next = append(next, nv)
			}
			vals = next
		}
		if len(vals) == 0 {
			return nil
		}
	}
	return vals
}

func expandElems(containers []*globalVal) []*globalVal {
	var out []*globalVal
	add := func(v *globalVal) bool {
		if v == nil || v.kind == gvUnknown || len(out) >= maxGlobalElems {
			return false
		}
		out = append(out, v)
		return true
	}
	for _, c := range containers {
		length, elemType, str, ok := c.seqInfo()
		if !ok || length <= 0 {
			return nil
		}
		if str != "" {
			var seen [256]bool
			for i := range len(str) {
				if !seen[str[i]] {
					seen[str[i]] = true
					if !add(&globalVal{kind: gvInt, val: int64(str[i]), typ: elemType}) {
						return nil
					}
				}
			}
			continue
		}
		for _, e := range c.elems {
			if !add(e) {
				return nil
			}
		}
		if int64(len(c.elems)) < length && !add(zeroVal(elemType)) {
			return nil
		}
	}
	return out
}

// immutableBase reports whether canonical address ref r points into storage of
// an effectively-immutable global whose contents cannot change after init.
func (a *analyzer) immutableBase(r ref) bool {
	var buf [8]gstep
	root, steps, _, ok := a.globalPath(r, true, &buf)
	if !ok {
		return false
	}
	if len(steps) == 0 {
		return true
	}
	if root.kind == gvSlice && !root.elemsImmutable {
		return false
	}
	for i, s := range steps {
		if s.kind == gstepDeref && (i > 0 || root.kind != gvPtr || root.pointee == nil) {
			return false
		}
	}
	return true
}

// immutableIndexBase reports whether canonical index base ref r (pointer to
// array, or slice) has effectively-immutable elements.
func (a *analyzer) immutableIndexBase(r ref) bool {
	if _, isPtr := r.typ().Underlying().(*types.Pointer); isPtr {
		return a.immutableBase(r)
	}
	gv := a.globalVal(r)
	return gv != nil && gv.kind == gvSlice && gv.elemsImmutable
}

func (a *analyzer) globalInt(r ref) (int64, bool) {
	if gv := a.globalVal(r); gv != nil && gv.kind == gvInt {
		return gv.val, true
	}
	return 0, false
}

func (a *analyzer) globalLen(r ref, kind contract.AtomKind) (int64, bool) {
	return a.globalVal(r).lenVal(kind)
}

func (a *analyzer) globalNilness(r ref) nilState {
	if r.m == nil {
		return nilUnknown
	}
	if gv := a.globalVal(r); gv != nil {
		return gv.nilness
	}
	vals := a.globalVals(r)
	if len(vals) == 0 || vals[0].nilness == nilUnknown {
		return nilUnknown
	}
	want := vals[0].nilness
	for _, v := range vals[1:] {
		if v.nilness != want {
			return nilUnknown
		}
	}
	return want
}

func (a *analyzer) globalBounds(t term) (lo int64, hasLo bool, hi int64, hasHi bool) {
	vals := a.globalVals(t.r)
	if len(vals) == 0 {
		return 0, false, 0, false
	}
	for i, v := range vals {
		var n int64
		var ok bool
		if t.kind == contract.Value {
			n, ok = v.val, v.kind == gvInt
		} else {
			n, ok = v.lenVal(t.kind)
		}
		if !ok {
			return 0, false, 0, false
		}
		if i == 0 {
			lo, hi = n, n
		} else {
			lo = min(lo, n)
			hi = max(hi, n)
		}
	}
	return lo, true, hi, true
}
