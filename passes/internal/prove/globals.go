package prove

import (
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
)

// globalVal holds the constant initializer value of an effectively-immutable
// value-type package global, or a field or element inside it.
type globalVal struct {
	kind   globalKind
	typ    types.Type
	val    int64                // gvInt
	strVal string               // gvString
	fields []*globalVal         // gvStruct
	elems  map[int64]*globalVal // gvArray
}

// unknownVal marks a composite slot explicitly written with a non-constant
// value, distinct from nil (omitted / zero-initialized).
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
	}
	return unknownVal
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
	if v == nil || idx < 0 {
		return nil
	}
	switch v.kind {
	case gvString:
		if idx >= int64(len(v.strVal)) {
			return nil
		}
		return &globalVal{kind: gvInt, val: int64(v.strVal[idx]), typ: types.Typ[types.Byte]}
	case gvArray:
		arr := v.typ.Underlying().(*types.Array)
		if idx >= arr.Len() {
			return nil
		}
		if e, ok := v.elems[idx]; ok {
			if e == nil || e.kind == gvUnknown {
				return nil
			}
			return e
		}
		if z := zeroVal(arr.Elem()); z.kind != gvUnknown {
			return z
		}
	}
	return nil
}

type gstep struct {
	isIndex bool
	field   int
	idx     int64
}

// globalVal returns the constant value of r along a constant path from an
// effectively-immutable global, or nil.
func (a *analyzer) globalVal(r ref) *globalVal {
	if len(a.globals) == 0 || a.fn == a.initFn || r.m == nil {
		return nil
	}
	var buf [8]gstep
	steps := buf[:0]
	var root *globalVal
	cur, addr := r, false
	for {
		if addr {
			switch x := cur.v.(type) {
			case *ssa.Global:
				root = a.globals[x]
			case *ssa.ChangeType:
				cur = ref{v: x.X}
				continue
			case *ssa.FieldAddr:
				steps = append(steps, gstep{field: x.Field})
				cur = ref{v: x.X}
				continue
			case *ssa.IndexAddr:
				l, ok := a.lin(x.Index)
				if !ok || l.t != zero {
					return nil
				}
				steps = append(steps, gstep{isIndex: true, idx: l.k})
				cur = ref{v: x.X}
				_, addr = x.X.Type().Underlying().(*types.Pointer)
				continue
			}
			break
		}
		m := cur.m
		if m == nil || m.offset || strings.HasPrefix(m.path, "()") {
			return nil
		}
		if m.path == "[]" {
			l, ok := a.linRef(m.idx)
			if !ok || l.t != zero {
				return nil
			}
			steps = append(steps, gstep{isIndex: true, idx: l.k})
			cur = m.base
			_, addr = m.base.typ().Underlying().(*types.Pointer)
			continue
		}
		for i := len(m.seg) - 1; i >= 0; i-- {
			steps = append(steps, gstep{field: m.seg[i]})
		}
		cur = m.base
		addr = m.ver != immutable
	}
	if root == nil {
		return nil
	}
	slices.Reverse(steps)
	v := root
	for _, s := range steps {
		if s.isIndex {
			v = v.elem(s.idx)
		} else {
			v = v.field(s.field)
		}
	}
	if v == nil || v.kind == gvUnknown {
		return nil
	}
	return v
}

func (a *analyzer) globalInt(r ref) (int64, bool) {
	if gv := a.globalVal(r); gv != nil && gv.kind == gvInt {
		return gv.val, true
	}
	return 0, false
}

func (a *analyzer) globalLen(r ref, kind contract.AtomKind) (int64, bool) {
	if kind != contract.Len {
		return 0, false
	}
	if gv := a.globalVal(r); gv != nil && gv.kind == gvString {
		return int64(len(gv.strVal)), true
	}
	return 0, false
}
