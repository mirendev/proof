package prove

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/internal/ssavars"
)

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
		if obj, ok := g.Object().(*types.Var); ok && (isMain || !obj.Exported()) {
			cands[g] = true
		}
	}
	if len(cands) == 0 {
		return
	}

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

	b := &globalBuilder{
		p:         p,
		initFn:    initFn,
		initStore: map[*ssa.Global]*ssa.Store{},
		bad:       map[*ssa.Global]bool{},
		loads:     map[*ssa.Global][]*ssa.UnOp{},
		visiting:  map[*ssa.Global]bool{},
	}
	var opBuf [8]*ssa.Value
	for _, fn := range allFuncs {
		for _, blk := range fn.Blocks {
			for _, instr := range blk.Instrs {
				for _, op := range instr.Operands(opBuf[:0]) {
					if op == nil || *op == nil {
						continue
					}
					g, ok := (*op).(*ssa.Global)
					if !ok || !cands[g] || b.bad[g] {
						continue
					}
					if fn == initFn {
						if st, ok := instr.(*ssa.Store); ok && st.Addr == g && st.Val != g {
							if b.initStore[g] != nil {
								b.bad[g] = true
							} else {
								b.initStore[g] = st
							}
							continue
						}
					}
					if !readOnlyUse(g, instr, false, func(u *ssa.UnOp) { b.loads[g] = append(b.loads[g], u) }) {
						b.bad[g] = true
					}
				}
			}
		}
	}

	p.globals = map[*ssa.Global]*globalVal{}
	for g := range cands {
		if !b.bad[g] && b.initStore[g] != nil {
			b.evalGlobal(g)
		}
	}
}

type globalBuilder struct {
	p         *Prover
	initFn    *ssa.Function
	initStore map[*ssa.Global]*ssa.Store
	bad       map[*ssa.Global]bool
	loads     map[*ssa.Global][]*ssa.UnOp
	visiting  map[*ssa.Global]bool
}

func (b *globalBuilder) evalGlobal(g *ssa.Global) *globalVal {
	if gv, ok := b.p.globals[g]; ok {
		return gv
	}
	st := b.initStore[g]
	if b.bad[g] || b.visiting[g] || st == nil {
		return nil
	}
	b.visiting[g] = true
	defer delete(b.visiting, g)

	allowIndir := false
	elemType := g.Type().Underlying().(*types.Pointer).Elem()
	switch elemType.Underlying().(type) {
	case *types.Slice:
		allowIndir = !slices.ContainsFunc(b.loads[g], func(u *ssa.UnOp) bool { return !readOnlySlice(u) })
	case *types.Pointer:
		allowIndir = !slices.ContainsFunc(b.loads[g], func(u *ssa.UnOp) bool { return !readOnlyAddr(u, true) })
	}
	gv := b.evalVal(st.Val, st, allowIndir)
	if gv == nil || gv.kind == gvUnknown {
		// Keep a marker even for non-constant initializers so reads of this
		// global stay invariant across calls.
		gv = &globalVal{kind: gvUnknown, typ: elemType}
	}
	b.p.globals[g] = gv
	return gv
}

func isLenCapCall(c *ssa.Call, v ssa.Value) bool {
	bi, ok := c.Call.Value.(*ssa.Builtin)
	return ok && (bi.Name() == "len" || bi.Name() == "cap") && len(c.Call.Args) == 1 && c.Call.Args[0] == v
}

func readOnlyUse(v ssa.Value, r ssa.Instruction, allowCmp bool, onLoad func(*ssa.UnOp)) bool {
	switch r := r.(type) {
	case *ssa.DebugRef:
		return true
	case *ssa.UnOp:
		if r.Op != token.MUL || r.X != v {
			return false
		}
		if onLoad != nil {
			onLoad(r)
		}
		return true
	case *ssa.FieldAddr:
		return r.X == v && readOnlyAddr(r, false)
	case *ssa.IndexAddr:
		return r.X == v && readOnlyAddr(r, false)
	case *ssa.Call:
		return isLenCapCall(r, v)
	case *ssa.BinOp:
		return allowCmp && (r.Op == token.EQL || r.Op == token.NEQ)
	}
	return false
}

func readOnlyAddr(v ssa.Value, allowCmp bool) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, r := range *refs {
		if !readOnlyUse(v, r, allowCmp, nil) {
			return false
		}
	}
	return true
}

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

func constInt(v ssa.Value) (int64, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil {
		return 0, false
	}
	return constant.Int64Val(constant.ToInt(c.Value))
}

func (b *globalBuilder) evalVal(v ssa.Value, consumer ssa.Instruction, allowIndir bool) *globalVal {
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
			return &globalVal{kind: gvInt, val: n, typ: x.Type()}
		}
		if isInteger(x.Type()) {
			if n, ok := constant.Int64Val(constant.ToInt(x.Value)); ok {
				return &globalVal{kind: gvInt, val: n, typ: x.Type()}
			}
			return unknownVal
		}
		if x.Value.Kind() == constant.String {
			return &globalVal{kind: gvString, strVal: constant.StringVal(x.Value), typ: x.Type()}
		}
		return unknownVal

	case *ssa.ChangeType:
		return b.retype(b.evalVal(x.X, x, allowIndir), x.Type())

	case *ssa.Convert:
		if contract.Lossless(x.X.Type(), x.Type(), b.p.pass.TypesSizes) {
			return b.retype(b.evalVal(x.X, x, allowIndir), x.Type())
		}
		if sl, ok := x.Type().Underlying().(*types.Slice); ok {
			if bs, ok := sl.Elem().Underlying().(*types.Basic); ok && bs.Kind() == types.Uint8 {
				if gv := b.evalVal(x.X, x, false); gv.kind == gvString {
					nilness := nilUnknown
					if len(gv.strVal) > 0 {
						nilness = nilFalse
					}
					return &globalVal{
						kind:           gvSlice,
						typ:            x.Type(),
						val:            int64(len(gv.strVal)),
						capVal:         -1,
						strVal:         gv.strVal,
						nilness:        nilness,
						elemsImmutable: allowIndir,
					}
				}
			}
		}
		return unknownVal

	case *ssa.UnOp:
		if x.Op != token.MUL {
			return unknownVal
		}
		if alloc, ok := x.X.(*ssa.Alloc); ok {
			return b.evalAlloc(alloc, x)
		}
		if other := b.evalAddr(x.X, x); other != nil && other.kind != gvUnknown {
			// Copying from another global aliases any slice/pointer target it
			// holds, so keep only value-level facts on the copy.
			cp := *other
			cp.elemsImmutable = false
			cp.pointee = nil
			return &cp
		}
		return unknownVal

	case *ssa.Alloc:
		out := &globalVal{kind: gvPtr, typ: x.Type(), nilness: nilFalse}
		if allowIndir {
			if pt := b.evalAlloc(x, consumer); pt.kind != gvUnknown {
				out.pointee = pt
			}
		}
		return out

	case *ssa.Slice:
		if x.Low != nil || x.High != nil || x.Max != nil {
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
		out := &globalVal{kind: gvSlice, typ: x.Type(), val: arr.Len(), capVal: arr.Len(), nilness: nilFalse}
		if allowIndir {
			if alloc, ok := x.X.(*ssa.Alloc); ok {
				if av := b.evalAlloc(alloc, x); av.kind == gvArray {
					out.elems = av.elems
					out.elemsImmutable = true
				}
			}
		}
		return out

	case *ssa.MakeSlice:
		l, ok1 := constInt(x.Len)
		c, ok2 := constInt(x.Cap)
		if !ok1 || !ok2 || l < 0 || l > c {
			return unknownVal
		}
		return &globalVal{kind: gvSlice, typ: x.Type(), val: l, capVal: c, nilness: nilFalse, elemsImmutable: allowIndir}

	case *ssa.MakeMap, *ssa.MakeChan, *ssa.MakeClosure, *ssa.Function, *ssa.MakeInterface:
		return &globalVal{kind: gvOther, typ: x.Type(), nilness: nilFalse}
	}
	return unknownVal
}

func (b *globalBuilder) retype(gv *globalVal, t types.Type) *globalVal {
	if gv == nil || gv.kind == gvUnknown {
		return unknownVal
	}
	cp := *gv
	cp.typ = t
	return &cp
}

func (b *globalBuilder) evalAddr(addr ssa.Value, at ssa.Instruction) *globalVal {
	switch x := addr.(type) {
	case *ssa.Global:
		if st := b.initStore[x]; st == nil || !ssavars.Before(st, at) {
			return nil
		}
		return b.evalGlobal(x)
	case *ssa.FieldAddr:
		return b.evalAddr(x.X, at).field(x.Field)
	case *ssa.IndexAddr:
		idx, ok := constInt(x.Index)
		if !ok {
			return nil
		}
		if _, isPtr := x.X.Type().Underlying().(*types.Pointer); isPtr {
			return b.evalAddr(x.X, at).elem(idx)
		}
		return b.evalVal(x.X, at, false).elem(idx)
	}
	return nil
}

// evalAlloc evaluates a composite literal or new(T) allocation in init whose
// fields and elements are populated by constant-path stores before consumer
// and whose address does not escape elsewhere.
func (b *globalBuilder) evalAlloc(alloc *ssa.Alloc, consumer ssa.Instruction) *globalVal {
	if alloc.Parent() != b.initFn || consumer == nil || consumer.Parent() != b.initFn || !ssavars.Before(alloc, consumer) {
		return unknownVal
	}
	elemType := alloc.Type().Underlying().(*types.Pointer).Elem()
	var root *globalVal
	// partial marks freshly created container nodes so subfield/subelement
	// writes never conflict with or mutate a whole-value store.
	partial := map[*globalVal]bool{}
	ensurePartial := func(slot **globalVal, typ types.Type) *globalVal {
		if *slot == nil {
			z := zeroVal(typ)
			partial[z] = true
			*slot = z
			return z
		}
		if !partial[*slot] {
			return nil
		}
		return *slot
	}
	var fill func(addr ssa.Value, slot **globalVal, typ types.Type) bool
	fill = func(addr ssa.Value, slot **globalVal, typ types.Type) bool {
		refs := addr.Referrers()
		if refs == nil {
			return false
		}
		hasStore, hasSub := false, false
		for _, r := range *refs {
			if addr == alloc && r == consumer {
				continue
			}
			switch r := r.(type) {
			case *ssa.DebugRef:
			case *ssa.Store:
				if r.Addr != addr || !ssavars.Before(r, consumer) || hasStore || hasSub || *slot != nil {
					return false
				}
				hasStore = true
				*slot = b.evalVal(r.Val, consumer, false)
			case *ssa.FieldAddr:
				if r.X != addr || hasStore {
					return false
				}
				hasSub = true
				cur := ensurePartial(slot, typ)
				if cur == nil || cur.kind != gvStruct {
					return false
				}
				st, ok := cur.typ.Underlying().(*types.Struct)
				if !ok || r.Field < 0 || r.Field >= st.NumFields() {
					return false
				}
				if cur.fields == nil {
					cur.fields = make([]*globalVal, st.NumFields())
				}
				if !fill(r, &cur.fields[r.Field], st.Field(r.Field).Type()) {
					return false
				}
			case *ssa.IndexAddr:
				idx, ok := constInt(r.Index)
				if r.X != addr || hasStore || !ok {
					return false
				}
				hasSub = true
				cur := ensurePartial(slot, typ)
				if cur == nil || cur.kind != gvArray {
					return false
				}
				arr := cur.typ.Underlying().(*types.Array)
				if idx < 0 || idx >= arr.Len() {
					return false
				}
				if cur.elems == nil {
					cur.elems = map[int64]*globalVal{}
				}
				entry := cur.elems[idx]
				if !fill(r, &entry, arr.Elem()) {
					return false
				}
				cur.elems[idx] = entry
			default:
				return false
			}
		}
		return true
	}
	if !fill(alloc, &root, elemType) {
		return unknownVal
	}
	if root == nil {
		return zeroVal(elemType)
	}
	return root
}
