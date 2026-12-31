package prove

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/internal/ssavars"
)

// initGlobals finds unexported package globals (and all globals in package
// main) that are initialized once in init and never mutated or address-escaped
// anywhere in the package, and records their constant value initializers.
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

	b := &globalBuilder{
		p:         p,
		initFn:    initFn,
		initStore: map[*ssa.Global]*ssa.Store{},
		bad:       map[*ssa.Global]bool{},
		visiting:  map[*ssa.Global]bool{},
	}
	b.scan(p.pkgFuncs(ssaRes, initFn), cands)

	p.globals = map[*ssa.Global]*globalVal{}
	for g := range cands {
		if !b.bad[g] && b.initStore[g] != nil {
			b.evalGlobal(g)
		}
	}
}

func (p *Prover) pkgFuncs(ssaRes *buildssa.SSA, initFn *ssa.Function) []*ssa.Function {
	var out []*ssa.Function
	seen := map[*ssa.Function]bool{}
	var add func(fn *ssa.Function)
	add = func(fn *ssa.Function) {
		if fn == nil || seen[fn] {
			return
		}
		seen[fn] = true
		if lit, ok := fn.Syntax().(*ast.FuncLit); ok && p.cres.Predicates[lit] {
			return
		}
		out = append(out, fn)
		for _, anon := range fn.AnonFuncs {
			add(anon)
		}
	}
	add(initFn)
	for _, fn := range ssaRes.SrcFuncs {
		add(fn)
	}
	return out
}

type globalBuilder struct {
	p         *Prover
	initFn    *ssa.Function
	initStore map[*ssa.Global]*ssa.Store
	bad       map[*ssa.Global]bool
	visiting  map[*ssa.Global]bool
}

func (b *globalBuilder) scan(funcs []*ssa.Function, cands map[*ssa.Global]bool) {
	var opBuf [8]*ssa.Value
	for _, fn := range funcs {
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
					if fn == b.initFn {
						if st, ok := instr.(*ssa.Store); ok && st.Addr == g && st.Val != g {
							if b.initStore[g] != nil {
								b.bad[g] = true
							} else {
								b.initStore[g] = st
							}
							continue
						}
					}
					if !readOnlyUse(g, instr) {
						b.bad[g] = true
					}
				}
			}
		}
	}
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

	gv := b.evalVal(st.Val)
	if gv == nil || gv.kind == gvUnknown {
		return nil
	}
	b.p.globals[g] = gv
	return gv
}

func isLenCapCall(c *ssa.Call, v ssa.Value) bool {
	bi, ok := c.Call.Value.(*ssa.Builtin)
	return ok && (bi.Name() == "len" || bi.Name() == "cap") && len(c.Call.Args) == 1 && c.Call.Args[0] == v
}

func readOnlyUse(v ssa.Value, r ssa.Instruction) bool {
	switch r := r.(type) {
	case *ssa.DebugRef:
		return true
	case *ssa.UnOp:
		return r.Op == token.MUL && r.X == v
	case *ssa.FieldAddr:
		return r.X == v && readOnlyAddr(r)
	case *ssa.IndexAddr:
		return r.X == v && readOnlyAddr(r)
	case *ssa.Call:
		return isLenCapCall(r, v)
	}
	return false
}

func readOnlyAddr(v ssa.Value) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, r := range *refs {
		if !readOnlyUse(v, r) {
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

func (b *globalBuilder) evalVal(v ssa.Value) *globalVal {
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
			if n, ok := constInt(x); ok {
				return &globalVal{kind: gvInt, val: n, typ: x.Type()}
			}
			return unknownVal
		}
		if x.Value.Kind() == constant.String {
			return &globalVal{kind: gvString, strVal: constant.StringVal(x.Value), typ: x.Type()}
		}
		return unknownVal
	case *ssa.ChangeType:
		return b.retype(b.evalVal(x.X), x.Type())
	case *ssa.Convert:
		if contract.Lossless(x.X.Type(), x.Type(), b.p.pass.TypesSizes) {
			return b.retype(b.evalVal(x.X), x.Type())
		}
		return unknownVal
	case *ssa.UnOp:
		if x.Op == token.MUL {
			if alloc, ok := x.X.(*ssa.Alloc); ok {
				return b.evalAlloc(alloc, x)
			}
		}
		return unknownVal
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

func (b *globalBuilder) evalAlloc(alloc *ssa.Alloc, consumer ssa.Instruction) *globalVal {
	if alloc.Parent() != b.initFn || consumer == nil || consumer.Parent() != b.initFn || !ssavars.Before(alloc, consumer) {
		return unknownVal
	}
	elemType := alloc.Type().Underlying().(*types.Pointer).Elem()
	var root *globalVal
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
		for _, r := range *refs {
			if addr == alloc && r == consumer {
				continue
			}
			switch r := r.(type) {
			case *ssa.DebugRef:
			case *ssa.Store:
				if r.Addr != addr || !ssavars.Before(r, consumer) || *slot != nil {
					return false
				}
				*slot = b.evalVal(r.Val)
			case *ssa.FieldAddr:
				if r.X != addr {
					return false
				}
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
				if r.X != addr || !ok {
					return false
				}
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
