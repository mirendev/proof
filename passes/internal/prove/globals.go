package prove

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/internal/ssavars"
)

type globalKind uint8

const (
	gvUnknown globalKind = iota
	gvInt                // integer or bool (bool is 0 or 1)
	gvString             // string (intVal is byte length, strVal is contents)
	gvStruct             // struct value (fields[i] == nil means zero value of field i)
	gvArray              // array value (omitted elem key means zero value of elemType)
	gvSlice              // slice value (intVal/capVal/isNil/nonNil; elems only if elemsImmutable)
	gvPtr                // pointer value (isNil/nonNil; pointee only if pointee is immutable)
	gvOther              // map/chan/func/interface (only isNil/nonNil tracked)
)

// maxGlobalElems caps the element fan-out when bounding dynamic indexes into
// an immutable global array, slice or string.
const maxGlobalElems = 256

// globalVal holds the constant value of an effectively-immutable package
// global, or a field or element inside it, as initialized in init.
type globalVal struct {
	kind           globalKind
	typ            types.Type
	intVal         int64
	capVal         int64
	hasLen         bool
	hasCap         bool
	isNil          bool
	nonNil         bool
	strVal         string
	fields         []*globalVal
	elems          map[int64]*globalVal
	elemsImmutable bool
	arrLen         int64
	elemType       types.Type
	pointee        *globalVal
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
		return &globalVal{kind: gvArray, typ: t, arrLen: u.Len(), elemType: u.Elem()}
	case *types.Slice:
		return &globalVal{kind: gvSlice, typ: t, hasLen: true, hasCap: true, isNil: true, elemType: u.Elem()}
	case *types.Pointer:
		return &globalVal{kind: gvPtr, typ: t, isNil: true}
	case *types.Map, *types.Chan, *types.Signature, *types.Interface:
		return &globalVal{kind: gvOther, typ: t, isNil: true}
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
	z := zeroVal(st.Field(idx).Type())
	if z.kind == gvUnknown {
		return nil
	}
	return z
}

func (v *globalVal) elem(idx int64) *globalVal {
	if v == nil {
		return nil
	}
	switch v.kind {
	case gvString:
		if idx < 0 || idx >= int64(len(v.strVal)) {
			return nil
		}
		return &globalVal{kind: gvInt, intVal: int64(v.strVal[idx]), typ: types.Typ[types.Byte]}
	case gvArray:
		if idx < 0 || idx >= v.arrLen {
			return nil
		}
	case gvSlice:
		if !v.elemsImmutable || idx < 0 || idx >= v.arrLen {
			return nil
		}
	default:
		return nil
	}
	if e, ok := v.elems[idx]; ok {
		if e == nil || e.kind == gvUnknown {
			return nil
		}
		return e
	}
	z := zeroVal(v.elemType)
	if z.kind == gvUnknown {
		return nil
	}
	return z
}

// initGlobals finds unexported package globals (and all globals in package
// main) that are initialized once in init and never mutated or address-escaped
// anywhere in the package, and records their constant initializer values.
func (p *Prover) initGlobals(ssaRes *buildssa.SSA) {
	if ssaRes == nil || ssaRes.Pkg == nil {
		return
	}
	initFn := ssaRes.Pkg.Func("init")
	p.initFn = initFn
	if initFn == nil {
		return
	}

	isMain := ssaRes.Pkg.Pkg.Name() == "main"
	cands := map[*ssa.Global]bool{}
	for _, m := range ssaRes.Pkg.Members {
		g, ok := m.(*ssa.Global)
		if !ok || g.Pkg != ssaRes.Pkg {
			continue
		}
		obj, ok := g.Object().(*types.Var)
		if !ok || (!isMain && obj.Exported()) {
			continue
		}
		cands[g] = true
	}
	if len(cands) == 0 {
		return
	}

	// Collect every function and closure in the package, skipping predicate
	// closures which never run.
	var allFuncs []*ssa.Function
	seen := map[*ssa.Function]bool{}
	var addFunc func(fn *ssa.Function)
	addFunc = func(fn *ssa.Function) {
		if fn == nil || seen[fn] {
			return
		}
		seen[fn] = true
		if lit, ok := fn.Syntax().(*ast.FuncLit); ok && p.cres.Predicates[lit] {
			return
		}
		allFuncs = append(allFuncs, fn)
		for _, anon := range fn.AnonFuncs {
			addFunc(anon)
		}
	}
	addFunc(initFn)
	for _, fn := range ssaRes.SrcFuncs {
		addFunc(fn)
	}

	initStore := map[*ssa.Global]*ssa.Store{}
	bad := map[*ssa.Global]bool{}
	loads := map[*ssa.Global][]*ssa.UnOp{}
	var opBuf [8]*ssa.Value

	for _, fn := range allFuncs {
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				ops := instr.Operands(opBuf[:0])
				for _, op := range ops {
					if op == nil || *op == nil {
						continue
					}
					g, ok := (*op).(*ssa.Global)
					if !ok || !cands[g] || bad[g] {
						continue
					}
					if fn == initFn {
						if st, ok := instr.(*ssa.Store); ok && st.Addr == g && st.Val != g {
							if initStore[g] != nil {
								bad[g] = true
							} else {
								initStore[g] = st
							}
							continue
						}
					}
					switch i := instr.(type) {
					case *ssa.DebugRef:
					case *ssa.UnOp:
						if i.Op == token.MUL && i.X == g {
							loads[g] = append(loads[g], i)
						} else {
							bad[g] = true
						}
					case *ssa.FieldAddr:
						if i.X != g || !readOnlyAddr(i, false) {
							bad[g] = true
						}
					case *ssa.IndexAddr:
						if i.X != g || !readOnlyAddr(i, false) {
							bad[g] = true
						}
					case *ssa.Call:
						if !isLenCapCall(i, g) {
							bad[g] = true
						}
					default:
						bad[g] = true
					}
				}
			}
		}
	}

	p.globals = map[*ssa.Global]*globalVal{}
	visiting := map[*ssa.Global]bool{}
	var evalGlobal func(g *ssa.Global) *globalVal
	evalGlobal = func(g *ssa.Global) *globalVal {
		if gv, ok := p.globals[g]; ok {
			return gv
		}
		if bad[g] || visiting[g] {
			return nil
		}
		st := initStore[g]
		if st == nil {
			return nil
		}
		visiting[g] = true
		defer delete(visiting, g)

		allowIndir := false
		elemType := g.Type().Underlying().(*types.Pointer).Elem()
		switch elemType.Underlying().(type) {
		case *types.Slice:
			allowIndir = true
			for _, u := range loads[g] {
				if !readOnlySlice(u) {
					allowIndir = false
					break
				}
			}
		case *types.Pointer:
			allowIndir = true
			for _, u := range loads[g] {
				if !readOnlyAddr(u, true) {
					allowIndir = false
					break
				}
			}
		}
		gv := p.evalInitVal(st.Val, st, allowIndir, evalGlobal, initStore)
		if gv == nil || gv.kind == gvUnknown {
			// Keep a marker even for non-constant initializers so reads of
			// this global stay invariant across calls.
			gv = &globalVal{kind: gvUnknown, typ: elemType}
		}
		p.globals[g] = gv
		return gv
	}

	for g := range cands {
		if !bad[g] && initStore[g] != nil {
			evalGlobal(g)
		}
	}
}

func isLenCapCall(c *ssa.Call, v ssa.Value) bool {
	b, ok := c.Call.Value.(*ssa.Builtin)
	return ok && (b.Name() == "len" || b.Name() == "cap") && len(c.Call.Args) == 1 && c.Call.Args[0] == v
}

// readOnlyAddr reports whether an address is only ever read from, indexed or
// field-addressed for reading, passed to len/cap, or (when allowCmp is true)
// compared with == or !=.
func readOnlyAddr(v ssa.Value, allowCmp bool) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, r := range *refs {
		switch r := r.(type) {
		case *ssa.DebugRef:
		case *ssa.UnOp:
			if r.Op != token.MUL || r.X != v {
				return false
			}
		case *ssa.FieldAddr:
			if r.X != v || !readOnlyAddr(r, false) {
				return false
			}
		case *ssa.IndexAddr:
			if r.X != v || !readOnlyAddr(r, false) {
				return false
			}
		case *ssa.Call:
			if !isLenCapCall(r, v) {
				return false
			}
		case *ssa.BinOp:
			if !allowCmp || (r.Op != token.EQL && r.Op != token.NEQ) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// readOnlySlice reports whether a loaded slice value is only ever read from,
// sliced into another read-only slice, passed to len/cap, or compared with ==
// or !=.
func readOnlySlice(v ssa.Value) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, r := range *refs {
		switch r := r.(type) {
		case *ssa.DebugRef:
		case *ssa.IndexAddr:
			if r.X != v || !readOnlyAddr(r, false) {
				return false
			}
		case *ssa.Slice:
			if r.X != v || !readOnlySlice(r) {
				return false
			}
		case *ssa.Call:
			if !isLenCapCall(r, v) {
				return false
			}
		case *ssa.BinOp:
			if r.Op != token.EQL && r.Op != token.NEQ {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func (p *Prover) evalInitVal(v ssa.Value, consumer ssa.Instruction, allowIndir bool, evalGlobal func(*ssa.Global) *globalVal, initStore map[*ssa.Global]*ssa.Store) *globalVal {
	switch x := v.(type) {
	case *ssa.Const:
		if x.Value == nil {
			return zeroVal(x.Type())
		}
		if x.Value.Kind() == constant.Bool {
			var n int64
			if constant.BoolVal(x.Value) {
				n = 1
			}
			return &globalVal{kind: gvInt, intVal: n, typ: x.Type()}
		}
		if isInteger(x.Type()) {
			if n, ok := constant.Int64Val(constant.ToInt(x.Value)); ok {
				return &globalVal{kind: gvInt, intVal: n, typ: x.Type()}
			}
			return unknownVal
		}
		if x.Value.Kind() == constant.String {
			s := constant.StringVal(x.Value)
			return &globalVal{kind: gvString, intVal: int64(len(s)), strVal: s, typ: x.Type()}
		}
		return unknownVal

	case *ssa.ChangeType:
		gv := p.evalInitVal(x.X, x, allowIndir, evalGlobal, initStore)
		if gv == nil || gv.kind == gvUnknown {
			return unknownVal
		}
		cp := *gv
		cp.typ = x.Type()
		return &cp

	case *ssa.Convert:
		if contract.Lossless(x.X.Type(), x.Type(), p.pass.TypesSizes) {
			gv := p.evalInitVal(x.X, x, allowIndir, evalGlobal, initStore)
			if gv == nil || gv.kind == gvUnknown {
				return unknownVal
			}
			cp := *gv
			cp.typ = x.Type()
			return &cp
		}
		if sl, ok := x.Type().Underlying().(*types.Slice); ok {
			if b, ok := sl.Elem().Underlying().(*types.Basic); ok && b.Kind() == types.Uint8 {
				if gv := p.evalInitVal(x.X, x, false, evalGlobal, initStore); gv != nil && gv.kind == gvString {
					out := &globalVal{
						kind:     gvSlice,
						typ:      x.Type(),
						intVal:   gv.intVal,
						hasLen:   true,
						nonNil:   gv.intVal > 0,
						arrLen:   gv.intVal,
						elemType: sl.Elem(),
					}
					if allowIndir && len(gv.strVal) <= maxGlobalElems {
						out.elems = make(map[int64]*globalVal, len(gv.strVal))
						for i := range len(gv.strVal) {
							out.elems[int64(i)] = &globalVal{kind: gvInt, intVal: int64(gv.strVal[i]), typ: sl.Elem()}
						}
						out.elemsImmutable = true
					}
					return out
				}
			}
		}
		return unknownVal

	case *ssa.UnOp:
		if x.Op != token.MUL {
			return unknownVal
		}
		if alloc, ok := x.X.(*ssa.Alloc); ok {
			return p.evalInitAlloc(alloc, x, evalGlobal, initStore)
		}
		if other := p.evalInitAddr(x.X, x, evalGlobal, initStore); other != nil && other.kind != gvUnknown {
			// Copying from another global aliases any slice/pointer target it
			// holds, so keep only value-level facts on the copy.
			cp := *other
			cp.elemsImmutable = false
			cp.pointee = nil
			return &cp
		}
		return unknownVal

	case *ssa.Alloc:
		out := &globalVal{kind: gvPtr, typ: x.Type(), nonNil: true}
		if allowIndir {
			if pt := p.evalInitAlloc(x, consumer, evalGlobal, initStore); pt != nil && pt.kind != gvUnknown {
				out.pointee = pt
			}
		}
		return out

	case *ssa.Slice:
		if x.Low != nil || x.High != nil || x.Max != nil {
			return unknownVal
		}
		sl, ok := x.Type().Underlying().(*types.Slice)
		if !ok {
			return unknownVal
		}
		ptr, ok := x.X.Type().Underlying().(*types.Pointer)
		if !ok {
			return unknownVal
		}
		arr, ok := ptr.Elem().Underlying().(*types.Array)
		if !ok {
			return unknownVal
		}
		out := &globalVal{
			kind:     gvSlice,
			typ:      x.Type(),
			intVal:   arr.Len(),
			capVal:   arr.Len(),
			hasLen:   true,
			hasCap:   true,
			nonNil:   true,
			arrLen:   arr.Len(),
			elemType: sl.Elem(),
		}
		if allowIndir {
			if alloc, ok := x.X.(*ssa.Alloc); ok {
				if arrVal := p.evalInitAlloc(alloc, x, evalGlobal, initStore); arrVal != nil && arrVal.kind == gvArray {
					out.elems = arrVal.elems
					out.elemsImmutable = true
				}
			}
		}
		return out

	case *ssa.MakeSlice:
		sl, ok := x.Type().Underlying().(*types.Slice)
		if !ok {
			return unknownVal
		}
		lc, ok1 := x.Len.(*ssa.Const)
		cc, ok2 := x.Cap.(*ssa.Const)
		if !ok1 || !ok2 || lc.Value == nil || cc.Value == nil {
			return unknownVal
		}
		l, ok1 := constant.Int64Val(constant.ToInt(lc.Value))
		c, ok2 := constant.Int64Val(constant.ToInt(cc.Value))
		if !ok1 || !ok2 || l < 0 || l > c {
			return unknownVal
		}
		out := &globalVal{
			kind:           gvSlice,
			typ:            x.Type(),
			intVal:         l,
			capVal:         c,
			hasLen:         true,
			hasCap:         true,
			nonNil:         true,
			arrLen:         l,
			elemType:       sl.Elem(),
			elemsImmutable: allowIndir,
		}
		return out

	case *ssa.MakeMap, *ssa.MakeChan, *ssa.MakeClosure, *ssa.Function, *ssa.MakeInterface:
		return &globalVal{kind: gvOther, typ: x.Type(), nonNil: true}
	}
	return unknownVal
}

func (p *Prover) evalInitAddr(addr ssa.Value, at ssa.Instruction, evalGlobal func(*ssa.Global) *globalVal, initStore map[*ssa.Global]*ssa.Store) *globalVal {
	switch x := addr.(type) {
	case *ssa.Global:
		st := initStore[x]
		if st == nil || !ssavars.Before(st, at) {
			return nil
		}
		return evalGlobal(x)
	case *ssa.FieldAddr:
		return p.evalInitAddr(x.X, at, evalGlobal, initStore).field(x.Field)
	case *ssa.IndexAddr:
		c, ok := x.Index.(*ssa.Const)
		if !ok || c.Value == nil {
			return nil
		}
		idx, ok := constant.Int64Val(constant.ToInt(c.Value))
		if !ok {
			return nil
		}
		if _, isPtr := x.X.Type().Underlying().(*types.Pointer); isPtr {
			return p.evalInitAddr(x.X, at, evalGlobal, initStore).elem(idx)
		}
		return p.evalInitVal(x.X, at, false, evalGlobal, initStore).elem(idx)
	}
	return nil
}

// initStep is one field or constant-index step from a composite literal Alloc.
type initStep struct {
	isIndex bool
	field   int
	index   int64
}

type initWrite struct {
	path []initStep
	val  ssa.Value
}

// evalInitAlloc evaluates a composite literal or new(T) allocation in init
// whose fields and elements are populated by constant-path stores before
// consumer and whose address does not escape elsewhere.
func (p *Prover) evalInitAlloc(alloc *ssa.Alloc, consumer ssa.Instruction, evalGlobal func(*ssa.Global) *globalVal, initStore map[*ssa.Global]*ssa.Store) *globalVal {
	if alloc.Parent() != p.initFn || consumer == nil || consumer.Parent() != p.initFn || !ssavars.Before(alloc, consumer) {
		return unknownVal
	}
	elemType := alloc.Type().Underlying().(*types.Pointer).Elem()
	var writes []initWrite
	var collect func(addr ssa.Value, path []initStep) bool
	collect = func(addr ssa.Value, path []initStep) bool {
		refs := addr.Referrers()
		if refs == nil {
			return false
		}
		for _, r := range *refs {
			if addr == alloc && r == consumer {
				continue
			}
			switch r := r.(type) {
			case *ssa.DebugRef:
			case *ssa.Store:
				if r.Addr != addr || !ssavars.Before(r, consumer) {
					return false
				}
				cp := append([]initStep(nil), path...)
				writes = append(writes, initWrite{path: cp, val: r.Val})
			case *ssa.FieldAddr:
				if r.X != addr || !collect(r, append(path, initStep{field: r.Field})) {
					return false
				}
			case *ssa.IndexAddr:
				if r.X != addr {
					return false
				}
				c, ok := r.Index.(*ssa.Const)
				if !ok || c.Value == nil {
					return false
				}
				idx, ok := constant.Int64Val(constant.ToInt(c.Value))
				if !ok || idx < 0 {
					return false
				}
				if !collect(r, append(path, initStep{isIndex: true, index: idx})) {
					return false
				}
			default:
				return false
			}
		}
		return true
	}
	if !collect(alloc, nil) {
		return unknownVal
	}

	root := zeroVal(elemType)
	if len(writes) == 0 {
		return root
	}
	written := false
	for _, w := range writes {
		if len(w.path) == 0 {
			if written || len(writes) > 1 {
				return unknownVal
			}
			written = true
			root = p.evalInitVal(w.val, consumer, false, evalGlobal, initStore)
			continue
		}
		val := p.evalInitVal(w.val, consumer, false, evalGlobal, initStore)
		if !placeInitVal(root, w.path, val) {
			return unknownVal
		}
	}
	return root
}

// placeInitVal writes val at path inside dst, rejecting duplicate or
// conflicting writes to the same slot.
func placeInitVal(dst *globalVal, path []initStep, val *globalVal) bool {
	cur := dst
	for i, step := range path {
		last := i == len(path)-1
		if step.isIndex {
			if cur.kind != gvArray || step.index < 0 || step.index >= cur.arrLen {
				return false
			}
			if cur.elems == nil {
				cur.elems = map[int64]*globalVal{}
			}
			if last {
				if cur.elems[step.index] != nil {
					return false
				}
				cur.elems[step.index] = val
				return true
			}
			next := cur.elems[step.index]
			if next == nil {
				next = zeroVal(cur.elemType)
				cur.elems[step.index] = next
			}
			cur = next
		} else {
			if cur.kind != gvStruct {
				return false
			}
			st, ok := cur.typ.Underlying().(*types.Struct)
			if !ok || step.field < 0 || step.field >= st.NumFields() {
				return false
			}
			if cur.fields == nil {
				cur.fields = make([]*globalVal, st.NumFields())
			}
			if last {
				if cur.fields[step.field] != nil {
					return false
				}
				cur.fields[step.field] = val
				return true
			}
			next := cur.fields[step.field]
			if next == nil {
				next = zeroVal(st.Field(step.field).Type())
				cur.fields[step.field] = next
			}
			cur = next
		}
	}
	return false
}

// immutableBase reports whether canonical address ref r points into storage of
// an effectively-immutable global whose contents cannot change after init.
func (a *analyzer) immutableBase(r ref) bool {
	if len(a.globals) == 0 || a.fn == a.initFn {
		return false
	}
	if r.m == nil {
		switch x := r.v.(type) {
		case *ssa.Global:
			return a.globals[x] != nil
		case *ssa.FieldAddr:
			return a.immutableSSAAddr(x.X)
		case *ssa.IndexAddr:
			if _, isPtr := x.X.Type().Underlying().(*types.Pointer); isPtr {
				return a.immutableSSAAddr(x.X)
			}
			return a.immutableSSASlice(x.X)
		}
		return false
	}
	gv := a.globalVal(r)
	return gv != nil && gv.kind == gvPtr && gv.pointee != nil
}

// immutableIndexBase reports whether canonical index base ref r (pointer to
// array, or slice) has effectively-immutable elements.
func (a *analyzer) immutableIndexBase(r ref) bool {
	if len(a.globals) == 0 || a.fn == a.initFn {
		return false
	}
	if _, isPtr := r.typ().Underlying().(*types.Pointer); isPtr {
		return a.immutableBase(r)
	}
	gv := a.globalVal(r)
	return gv != nil && gv.kind == gvSlice && gv.elemsImmutable
}

// immutableSSAAddr checks an uncanonicalized SSA address (inside FieldAddr or
// IndexAddr chains) without recursing through arbitrary a.canon calls.
func (a *analyzer) immutableSSAAddr(v ssa.Value) bool {
	for {
		switch x := v.(type) {
		case *ssa.Global:
			return a.globals[x] != nil
		case *ssa.FieldAddr:
			v = x.X
		case *ssa.IndexAddr:
			if _, isPtr := x.X.Type().Underlying().(*types.Pointer); isPtr {
				v = x.X
				continue
			}
			return a.immutableSSASlice(x.X)
		case *ssa.UnOp:
			if x.Op == token.MUL {
				if g, ok := x.X.(*ssa.Global); ok {
					gv := a.globals[g]
					return gv != nil && gv.kind == gvPtr && gv.pointee != nil
				}
			}
			return false
		default:
			return false
		}
	}
}

func (a *analyzer) immutableSSASlice(v ssa.Value) bool {
	if u, ok := v.(*ssa.UnOp); ok && u.Op == token.MUL {
		if g, ok := u.X.(*ssa.Global); ok {
			gv := a.globals[g]
			return gv != nil && gv.kind == gvSlice && gv.elemsImmutable
		}
	}
	return false
}

// globalVal returns the constant value of r when r reads a constant path
// inside an effectively-immutable package global, or nil.
func (a *analyzer) globalVal(r ref) *globalVal {
	if len(a.globals) == 0 || a.fn == a.initFn || r.m == nil {
		return nil
	}
	m := r.m
	if m.offset || strings.HasPrefix(m.path, "()") {
		return nil
	}
	if m.path == "[]" {
		var container *globalVal
		if _, isPtr := m.base.typ().Underlying().(*types.Pointer); isPtr {
			container = a.globalAddr(m.base)
		} else {
			container = a.globalVal(m.base)
		}
		if container == nil {
			return nil
		}
		l, ok := a.linRef(m.idx)
		if !ok || l.t != zero {
			return nil
		}
		return container.elem(l.k)
	}
	var v *globalVal
	if m.ver != immutable {
		v = a.globalAddr(m.base)
	} else {
		v = a.globalVal(m.base)
	}
	for _, f := range m.seg {
		v = v.field(f)
	}
	if v == nil || v.kind == gvUnknown {
		return nil
	}
	return v
}

// globalAddr returns the globalVal stored at address r, or nil.
func (a *analyzer) globalAddr(r ref) *globalVal {
	if r.m == nil {
		return a.globalSSAAddr(r.v)
	}
	gv := a.globalVal(r)
	if gv != nil && gv.kind == gvPtr && gv.pointee != nil && gv.pointee.kind != gvUnknown {
		return gv.pointee
	}
	return nil
}

func (a *analyzer) globalSSAAddr(v ssa.Value) *globalVal {
	switch x := v.(type) {
	case *ssa.Global:
		return a.globals[x]
	case *ssa.FieldAddr:
		return a.globalSSAAddr(x.X).field(x.Field)
	case *ssa.IndexAddr:
		var container *globalVal
		if _, isPtr := x.X.Type().Underlying().(*types.Pointer); isPtr {
			container = a.globalSSAAddr(x.X)
		} else if u, ok := x.X.(*ssa.UnOp); ok && u.Op == token.MUL {
			if g, ok := u.X.(*ssa.Global); ok {
				container = a.globals[g]
			}
		}
		if container == nil {
			return nil
		}
		l, ok := a.lin(x.Index)
		if !ok || l.t != zero {
			return nil
		}
		return container.elem(l.k)
	case *ssa.UnOp:
		if x.Op == token.MUL {
			if g, ok := x.X.(*ssa.Global); ok {
				if gv := a.globals[g]; gv != nil && gv.kind == gvPtr && gv.pointee != nil && gv.pointee.kind != gvUnknown {
					return gv.pointee
				}
			}
		}
	}
	return nil
}

// globalVals returns all possible constant values of r when r reads through
// one or more dynamic indexes into an effectively-immutable global, or nil.
func (a *analyzer) globalVals(r ref) []*globalVal {
	if len(a.globals) == 0 || a.fn == a.initFn || r.m == nil {
		return nil
	}
	m := r.m
	if m.offset || strings.HasPrefix(m.path, "()") {
		return nil
	}
	if m.path == "[]" {
		var containers []*globalVal
		if _, isPtr := m.base.typ().Underlying().(*types.Pointer); isPtr {
			containers = a.globalAddrVals(m.base)
		} else {
			containers = a.globalVals(m.base)
		}
		if len(containers) == 0 {
			return nil
		}
		if l, ok := a.linRef(m.idx); ok && l.t == zero {
			return mapElemsConst(containers, l.k)
		}
		return mapElemsAll(containers)
	}
	var vals []*globalVal
	if m.ver != immutable {
		vals = a.globalAddrVals(m.base)
	} else {
		vals = a.globalVals(m.base)
	}
	if len(vals) == 0 {
		return nil
	}
	for _, f := range m.seg {
		next := make([]*globalVal, 0, len(vals))
		for _, v := range vals {
			fv := v.field(f)
			if fv == nil {
				return nil
			}
			next = append(next, fv)
		}
		vals = next
	}
	return vals
}

func (a *analyzer) globalAddrVals(r ref) []*globalVal {
	if r.m == nil {
		return a.globalSSAAddrVals(r.v)
	}
	vals := a.globalVals(r)
	if len(vals) == 0 {
		return nil
	}
	out := make([]*globalVal, 0, len(vals))
	for _, gv := range vals {
		if gv.kind != gvPtr || gv.pointee == nil || gv.pointee.kind == gvUnknown {
			return nil
		}
		out = append(out, gv.pointee)
	}
	return out
}

func (a *analyzer) globalSSAAddrVals(v ssa.Value) []*globalVal {
	switch x := v.(type) {
	case *ssa.Global:
		if gv := a.globals[x]; gv != nil && gv.kind != gvUnknown {
			return []*globalVal{gv}
		}
		return nil
	case *ssa.FieldAddr:
		base := a.globalSSAAddrVals(x.X)
		if len(base) == 0 {
			return nil
		}
		out := make([]*globalVal, 0, len(base))
		for _, gv := range base {
			fv := gv.field(x.Field)
			if fv == nil {
				return nil
			}
			out = append(out, fv)
		}
		return out
	case *ssa.IndexAddr:
		var containers []*globalVal
		if _, isPtr := x.X.Type().Underlying().(*types.Pointer); isPtr {
			containers = a.globalSSAAddrVals(x.X)
		} else if u, ok := x.X.(*ssa.UnOp); ok && u.Op == token.MUL {
			if g, ok := u.X.(*ssa.Global); ok {
				if gv := a.globals[g]; gv != nil && gv.kind != gvUnknown {
					containers = []*globalVal{gv}
				}
			}
		}
		if len(containers) == 0 {
			return nil
		}
		if l, ok := a.lin(x.Index); ok && l.t == zero {
			return mapElemsConst(containers, l.k)
		}
		return mapElemsAll(containers)
	case *ssa.UnOp:
		if x.Op == token.MUL {
			if g, ok := x.X.(*ssa.Global); ok {
				if gv := a.globals[g]; gv != nil && gv.kind == gvPtr && gv.pointee != nil && gv.pointee.kind != gvUnknown {
					return []*globalVal{gv.pointee}
				}
			}
		}
	}
	return nil
}

func mapElemsConst(containers []*globalVal, k int64) []*globalVal {
	out := make([]*globalVal, 0, len(containers))
	for _, c := range containers {
		e := c.elem(k)
		if e == nil {
			return nil
		}
		out = append(out, e)
	}
	return out
}

func mapElemsAll(containers []*globalVal) []*globalVal {
	var out []*globalVal
	for _, c := range containers {
		switch c.kind {
		case gvArray, gvSlice:
			if c.kind == gvSlice && !c.elemsImmutable {
				return nil
			}
			if c.arrLen <= 0 {
				return nil
			}
			for _, e := range c.elems {
				if e == nil || e.kind == gvUnknown {
					return nil
				}
				out = append(out, e)
				if len(out) > maxGlobalElems {
					return nil
				}
			}
			if int64(len(c.elems)) < c.arrLen {
				z := zeroVal(c.elemType)
				if z.kind == gvUnknown {
					return nil
				}
				out = append(out, z)
				if len(out) > maxGlobalElems {
					return nil
				}
			}
		case gvString:
			if len(c.strVal) == 0 {
				return nil
			}
			var seen [256]bool
			for i := range len(c.strVal) {
				b := c.strVal[i]
				if !seen[b] {
					seen[b] = true
					out = append(out, &globalVal{kind: gvInt, intVal: int64(b), typ: types.Typ[types.Byte]})
					if len(out) > maxGlobalElems {
						return nil
					}
				}
			}
		default:
			return nil
		}
	}
	return out
}

// globalBounds returns constant [lo, hi] bounds for term t when t reads
// through a dynamic index into an effectively-immutable global.
func (a *analyzer) globalBounds(t term) (lo int64, hasLo bool, hi int64, hasHi bool) {
	if len(a.globals) == 0 || a.fn == a.initFn || t.r.m == nil {
		return 0, false, 0, false
	}
	vals := a.globalVals(t.r)
	if len(vals) == 0 {
		return 0, false, 0, false
	}
	for i, v := range vals {
		var n int64
		switch t.kind {
		case contract.Value:
			if v.kind != gvInt {
				return 0, false, 0, false
			}
			n = v.intVal
		case contract.Len:
			switch v.kind {
			case gvString:
				n = v.intVal
			case gvSlice:
				if !v.hasLen {
					return 0, false, 0, false
				}
				n = v.intVal
			case gvArray:
				n = v.arrLen
			default:
				return 0, false, 0, false
			}
		case contract.Cap:
			switch v.kind {
			case gvSlice:
				if !v.hasCap {
					return 0, false, 0, false
				}
				n = v.capVal
			case gvArray:
				n = v.arrLen
			default:
				return 0, false, 0, false
			}
		default:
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

// globalNonNil reports whether every possible value of r (through a dynamic
// index into an effectively-immutable global) is provably non-nil.
func (a *analyzer) globalNonNil(r ref) bool {
	if len(a.globals) == 0 || a.fn == a.initFn || r.m == nil {
		return false
	}
	vals := a.globalVals(r)
	if len(vals) == 0 {
		return false
	}
	for _, v := range vals {
		if !v.nonNil {
			return false
		}
	}
	return true
}
