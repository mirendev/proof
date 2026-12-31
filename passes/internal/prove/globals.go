package prove

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

// globalConst holds constant scalar values extracted from a read-only package
// global's AST initializer, keyed by dot/bracket path (e.g. "", ".0", "[2].0").
// A nil entry in values marks a path explicitly written with a non-constant
// expression; an omitted path under a composite literal in literals is zero.
type globalConst struct {
	values   map[string]constant.Value
	literals map[string]bool
}

func (gc *globalConst) lookup(path string, typ types.Type) constant.Value {
	if v, ok := gc.values[path]; ok {
		return v
	}
	for p := path; p != ""; {
		i := strings.LastIndexAny(p, ".[")
		if i < 0 {
			break
		}
		p = p[:i]
		if v, ok := gc.values[p]; ok && v == nil {
			return nil
		}
		if gc.literals[p] {
			switch {
			case isInteger(typ):
				return constant.MakeInt64(0)
			case isBool(typ):
				return constant.MakeBool(false)
			case isStringType(typ):
				return constant.MakeString("")
			}
			return nil
		}
	}
	return nil
}

// initGlobals finds unexported package globals (and all globals in package
// main) initialized once in init and never mutated or address-escaped anywhere
// in the package, and extracts their constant AST initializer values.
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
	cands := map[*ssa.Global]*types.Var{}
	for _, m := range ssaRes.Pkg.Members {
		g, ok := m.(*ssa.Global)
		if !ok || g.Pkg != ssaRes.Pkg {
			continue
		}
		if obj, ok := g.Object().(*types.Var); ok && (isMain || !obj.Exported()) {
			cands[g] = obj
		}
	}
	if len(cands) == 0 {
		return
	}

	initStore, bad := p.scanGlobals(ssaRes, initFn, cands)
	initExprs := p.varInitExprs()

	p.globals = map[*ssa.Global]*globalConst{}
	for g, obj := range cands {
		if bad[g] || initStore[g] == nil || initExprs[obj] == nil {
			continue
		}
		gc := &globalConst{values: map[string]constant.Value{}, literals: map[string]bool{}}
		collectInitExpr(initExprs[obj], "", gc, p.pass.TypesInfo)
		if len(gc.literals) > 0 || gc.values[""] != nil {
			p.globals[g] = gc
		}
	}
}

// scanGlobals walks every function and closure in the package (skipping
// predicate closures) and records each candidate's init store and whether any
// use may mutate or escape its address.
func (p *Prover) scanGlobals(ssaRes *buildssa.SSA, initFn *ssa.Function, cands map[*ssa.Global]*types.Var) (initStore map[*ssa.Global]*ssa.Store, bad map[*ssa.Global]bool) {
	seen := map[*ssa.Function]bool{}
	initStore = map[*ssa.Global]*ssa.Store{}
	bad = map[*ssa.Global]bool{}
	var opBuf [8]*ssa.Value
	var scan func(fn *ssa.Function)
	scan = func(fn *ssa.Function) {
		if fn == nil || seen[fn] {
			return
		}
		seen[fn] = true
		if lit, ok := fn.Syntax().(*ast.FuncLit); ok && p.cres.Predicates[lit] {
			return
		}
		for _, blk := range fn.Blocks {
			for _, instr := range blk.Instrs {
				for _, op := range instr.Operands(opBuf[:0]) {
					if op == nil || *op == nil {
						continue
					}
					g, ok := (*op).(*ssa.Global)
					if !ok || cands[g] == nil || bad[g] {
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
					if !readOnlyUse(g, instr) {
						bad[g] = true
					}
				}
			}
		}
		for _, anon := range fn.AnonFuncs {
			scan(anon)
		}
	}
	scan(initFn)
	for _, fn := range ssaRes.SrcFuncs {
		scan(fn)
	}
	return initStore, bad
}

func (p *Prover) varInitExprs() map[*types.Var]ast.Expr {
	out := map[*types.Var]ast.Expr{}
	for _, f := range p.pass.Files {
		for _, decl := range f.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, spec := range gd.Specs {
				vs := spec.(*ast.ValueSpec)
				if len(vs.Values) != len(vs.Names) {
					continue
				}
				for i, name := range vs.Names {
					if v, ok := p.pass.TypesInfo.Defs[name].(*types.Var); ok {
						out[v] = vs.Values[i]
					}
				}
			}
		}
	}
	return out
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
		bi, ok := r.Call.Value.(*ssa.Builtin)
		return ok && (bi.Name() == "len" || bi.Name() == "cap") && len(r.Call.Args) == 1 && r.Call.Args[0] == v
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

func collectInitExpr(expr ast.Expr, path string, gc *globalConst, info *types.Info) {
	expr = ast.Unparen(expr)
	tv := info.Types[expr]
	if tv.Value != nil {
		switch {
		case tv.Value.Kind() == constant.Bool || tv.Value.Kind() == constant.String:
			gc.values[path] = tv.Value
		case isInteger(tv.Type):
			if v := constant.ToInt(tv.Value); v.Kind() == constant.Int {
				if _, ok := constant.Int64Val(v); ok {
					gc.values[path] = v
					return
				}
			}
			gc.values[path] = nil
		default:
			gc.values[path] = nil
		}
		return
	}
	lit, ok := expr.(*ast.CompositeLit)
	if !ok || tv.Type == nil {
		gc.values[path] = nil
		return
	}
	switch u := tv.Type.Underlying().(type) {
	case *types.Struct:
		for i, elt := range lit.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				id, ok := kv.Key.(*ast.Ident)
				if !ok {
					gc.values[path] = nil
					return
				}
				fidx := -1
				for j := range u.NumFields() {
					if u.Field(j).Name() == id.Name {
						fidx = j
						break
					}
				}
				if fidx < 0 {
					gc.values[path] = nil
					return
				}
				collectInitExpr(kv.Value, fmt.Sprintf("%s.%d", path, fidx), gc, info)
			} else {
				collectInitExpr(elt, fmt.Sprintf("%s.%d", path, i), gc, info)
			}
		}
		gc.literals[path] = true
	case *types.Array:
		var nextIdx int64
		for _, elt := range lit.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				ktv := info.Types[kv.Key]
				if ktv.Value == nil {
					gc.values[path] = nil
					return
				}
				idx, ok := constant.Int64Val(constant.ToInt(ktv.Value))
				if !ok || idx < 0 {
					gc.values[path] = nil
					return
				}
				nextIdx = idx + 1
				collectInitExpr(kv.Value, fmt.Sprintf("%s[%d]", path, idx), gc, info)
			} else {
				collectInitExpr(elt, fmt.Sprintf("%s[%d]", path, nextIdx), gc, info)
				nextIdx++
			}
		}
		gc.literals[path] = true
	default:
		gc.values[path] = nil
	}
}

type pathStep struct {
	isIndex bool
	idx     int64
}

func inArrayBounds(t types.Type, idx int64) bool {
	if idx < 0 {
		return false
	}
	u := t.Underlying()
	if p, ok := u.(*types.Pointer); ok {
		u = p.Elem().Underlying()
	}
	arr, ok := u.(*types.Array)
	return ok && idx < arr.Len()
}

func isStringType(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

func (a *analyzer) globalConstVal(r ref) constant.Value {
	if len(a.globals) == 0 || a.fn == a.initFn || r.m == nil {
		return nil
	}
	// Indexing a constant global string (e.g. msg[1] or bases[2].Name[0])
	// yields a constant byte.
	if r.m.path == "[]" && isStringType(r.m.base.typ()) {
		l, ok := a.linRef(r.m.idx)
		if !ok || l.t != zero || l.k < 0 {
			return nil
		}
		sv := a.globalConstVal(r.m.base)
		if sv == nil || sv.Kind() != constant.String {
			return nil
		}
		s := constant.StringVal(sv)
		if l.k >= int64(len(s)) {
			return nil
		}
		return constant.MakeInt64(int64(s[l.k]))
	}
	var buf [8]pathStep
	steps := buf[:0]
	var gc *globalConst
	cur, addr := r, false
	for {
		if addr {
			switch x := cur.v.(type) {
			case *ssa.Global:
				gc = a.globals[x]
			case *ssa.ChangeType:
				cur = ref{v: x.X}
				continue
			case *ssa.FieldAddr:
				steps = append(steps, pathStep{idx: int64(x.Field)})
				cur = ref{v: x.X}
				continue
			case *ssa.IndexAddr:
				l, ok := a.lin(x.Index)
				if !ok || l.t != zero || !inArrayBounds(x.X.Type(), l.k) {
					return nil
				}
				steps = append(steps, pathStep{isIndex: true, idx: l.k})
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
			if !ok || l.t != zero || !inArrayBounds(m.base.typ(), l.k) {
				return nil
			}
			steps = append(steps, pathStep{isIndex: true, idx: l.k})
			cur = m.base
			_, addr = m.base.typ().Underlying().(*types.Pointer)
			continue
		}
		for i := len(m.seg) - 1; i >= 0; i-- {
			steps = append(steps, pathStep{idx: int64(m.seg[i])})
		}
		cur = m.base
		addr = m.ver != immutable
	}
	if gc == nil {
		return nil
	}
	slices.Reverse(steps)
	var sb strings.Builder
	for _, s := range steps {
		if s.isIndex {
			fmt.Fprintf(&sb, "[%d]", s.idx)
		} else {
			fmt.Fprintf(&sb, ".%d", s.idx)
		}
	}
	return gc.lookup(sb.String(), r.typ())
}

func (a *analyzer) globalInt(r ref) (int64, bool) {
	v := a.globalConstVal(r)
	if v == nil {
		return 0, false
	}
	if v.Kind() == constant.Bool {
		if constant.BoolVal(v) {
			return 1, true
		}
		return 0, true
	}
	if v.Kind() == constant.Int {
		return constant.Int64Val(v)
	}
	return 0, false
}

func (a *analyzer) globalLen(r ref, kind contract.AtomKind) (int64, bool) {
	if kind != contract.Len {
		return 0, false
	}
	if v := a.globalConstVal(r); v != nil && v.Kind() == constant.String {
		return int64(len(constant.StringVal(v))), true
	}
	return 0, false
}
