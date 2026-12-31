package contract

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
)

// LockReq is a Holds, Acquires or Releases clause about the lock at Path from
// Slot. The path stays inside the struct the slot points to. Read means the
// clause's Read form: at least a read lock rather than the write lock.
type LockReq struct {
	Kind LockKind
	Slot Slot
	Path []int
	Read bool
	Src  string
}

type LockKind uint8

const (
	LockHolds    LockKind = iota // held on entry and on return
	LockAcquires                 // not held on entry, held on return
	LockReleases                 // held on entry, not held on return
)

var lockClauses = map[string]struct {
	kind LockKind
	read bool
}{
	"Holds": {LockHolds, false}, "HoldsRead": {LockHolds, true},
	"Acquires": {LockAcquires, false}, "AcquiresRead": {LockAcquires, true},
	"Releases": {LockReleases, false}, "ReleasesRead": {LockReleases, true},
}

// TypeContract is the fact exported for a type that a func _() block gives
// lock rules or a refinement.
type TypeContract struct {
	Guards []Guard
	Levels []Level
	Where  *Refinement
	// Release names the methods that release a value of the type, or of
	// a pointer to it when Ptr is set, which code that gets one must call.
	Release *Release
}

// Release is a MustRelease rule.
type Release struct {
	Ptr     bool
	Methods []string
}

// Guard states that the field at Field is guarded by the lock at Mu, both
// paths inside the type. When Ptr is set, Mu is a field that points to the
// lock.
type Guard struct {
	Field, Mu []int
	Ptr       bool
	Src       string
}

// Level gives the lock at Mu inside the type a level.
type Level struct {
	Mu    []int
	Level int
}

func (*TypeContract) AFact() {}

func (t *TypeContract) String() string {
	s := fmt.Sprintf("types(guards=%d levels=%d", len(t.Guards), len(t.Levels))
	if t.Where != nil {
		s += " where=" + t.Where.Pred.Src
	}
	if t.Release != nil {
		ptr := ""
		if t.Release.Ptr {
			ptr = "*"
		}
		s += " release=" + ptr + strings.Join(t.Release.Methods, ",")
	}
	return s + ")"
}

// IsLock reports whether t is sync.Mutex or sync.RWMutex.
func IsLock(t types.Type) bool {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "sync" {
		return false
	}
	return n.Obj().Name() == "Mutex" || n.Obj().Name() == "RWMutex"
}

// inside checks that a path from a value of type t stays inside one struct,
// without following a pointer, and returns the type at its end.
func inside(t types.Type, path []int) (types.Type, bool) {
	for _, i := range path {
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			return nil, false
		}
		t = st.Field(i).Type()
	}
	return t, true
}

// readHolds reads a Holds or HoldsRead clause, whose closure returns the
// address of a lock in a parameter: &c.mu.
func readHolds(pass *analysis.Pass, res *Result, sig *types.Signature, c *Contract, call *ast.CallExpr, name string) {
	clause := lockClauses[name]
	lit, ok := ast.Unparen(call.Args[0]).(*ast.FuncLit)
	if !ok {
		pass.Reportf(call.Args[0].Pos(), "constrain.%s needs a function literal", name)
		return
	}
	res.Predicates[lit] = true
	ret, ok := singleReturn(lit)
	addr, ok2 := ast.Expr(nil), false
	if ok {
		addr, ok2 = lockAddr(ret.Results[0])
	}
	if !ok2 {
		pass.Reportf(lit.Pos(), "constrain.%s needs a function that returns the address of a lock, as in func() *sync.Mutex { return &c.mu }", name)
		return
	}
	comp := &compiler{info: pass.TypesInfo, sizes: pass.TypesSizes, resolve: params(sig)}
	slot, path, err := comp.ref(addr)
	if err != nil {
		pass.Reportf(addr.Pos(), "%v", err)
		return
	}
	root := pass.TypesInfo.TypeOf(rootIdent(addr))
	p, isPtr := root.Underlying().(*types.Pointer)
	if !isPtr || len(path) == 0 {
		pass.Reportf(addr.Pos(), "constrain.%s needs a lock field of a pointer parameter", name)
		return
	}
	if t, ok := inside(p.Elem(), path); !ok || !IsLock(t) {
		pass.Reportf(addr.Pos(), "%s is not a lock in the struct that %s points to", types.ExprString(addr), types.ExprString(rootIdent(addr)))
		return
	}
	for _, h := range c.Holds {
		if h.Slot == slot && slices.Equal(h.Path, path) {
			pass.Reportf(call.Pos(), "constrain.%s repeats a clause about %s", name, types.ExprString(addr))
			return
		}
	}
	c.Holds = append(c.Holds, LockReq{Kind: clause.kind, Slot: slot, Path: path, Read: clause.read, Src: types.ExprString(addr)})
}

func lockAddr(e ast.Expr) (ast.Expr, bool) {
	u, ok := ast.Unparen(e).(*ast.UnaryExpr)
	if !ok || u.Op != token.AND {
		return nil, false
	}
	return u.X, true
}

func rootIdent(e ast.Expr) *ast.Ident {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			return x
		case *ast.SelectorExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		default:
			return nil
		}
	}
}

// typeBlock reads a func _() block of GuardedBy and LockLevel calls about
// variables that it declares.
func typeBlock(pass *analysis.Pass, res *Result, decl *ast.FuncDecl) {
	// A func _() without constrain calls is someone else's, such as the
	// compile-time checks that stringer generates.
	uses := false
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		if call, _ := constrainCall(pass.TypesInfo, n); call != nil {
			uses = true
		}
		return !uses
	})
	if !uses {
		return
	}
	for _, stmt := range decl.Body.List {
		switch s := stmt.(type) {
		case *ast.DeclStmt:
			continue
		case *ast.ExprStmt:
			call, name := constrainCall(pass.TypesInfo, s.X)
			switch name {
			case "GuardedBy":
				typeRule(pass, res, decl, call, true)
				continue
			case "LockLevel":
				typeRule(pass, res, decl, call, false)
				continue
			case "Method":
				methodRule(pass, res, decl, call)
				continue
			case "Where":
				whereRule(pass, res, call)
				continue
			case "MustRelease":
				releaseRule(pass, res, decl, call)
				continue
			case "Needs":
				if res.PackageNeeds.Declared() {
					pass.Reportf(call.Pos(), "the package already has a default constrain.Needs")
				}
				res.PackageNeeds |= readNeeds(pass, call)
				continue
			}
		}
		pass.Reportf(stmt.Pos(), "a func _() block may only declare variables and call constrain.GuardedBy, constrain.LockLevel, constrain.Method, constrain.MustRelease, constrain.Needs and constrain.Where")
	}
}

// methodRule reads constrain.Method(v.M, effects...), where v is a variable of
// this block whose type is a named interface, and gives the interface method M
// those effects. For an interface of another package, the effects hold only
// in this package, and the rule is listed as trusted for the implementations
// that other packages convert to it.
func methodRule(pass *analysis.Pass, res *Result, decl *ast.FuncDecl, call *ast.CallExpr) {
	sel, ok := ast.Unparen(call.Args[0]).(*ast.SelectorExpr)
	var m *types.Func
	if ok {
		id, _ := ast.Unparen(sel.X).(*ast.Ident)
		v, _ := pass.TypesInfo.Uses[id].(*types.Var)
		s := pass.TypesInfo.Selections[sel]
		if v != nil && v.Pos() >= decl.Body.Pos() && v.Pos() < decl.Body.End() && s != nil && s.Kind() == types.MethodVal && types.IsInterface(v.Type()) {
			if _, named := types.Unalias(v.Type()).(*types.Named); !named {
				pass.Reportf(sel.Pos(), "constrain.Method needs a named interface type")
				return
			}
			m, _ = s.Obj().(*types.Func)
		}
	}
	if m == nil {
		pass.Reportf(call.Args[0].Pos(), "constrain.Method needs a method of a variable of interface type declared in this block, as in r.Read")
		return
	}
	m = m.Origin()
	effects := effectArgs(pass, "constrain.Method", call.Args[1:])
	c := res.Contracts[m]
	if m.Pkg() != pass.Pkg {
		// Copy the declaring package's contract, which other packages share.
		local := &Contract{}
		if c != nil {
			*local = *c
		}
		local.Effects |= effects
		res.Contracts[m] = local
		if res.Foreign == nil {
			res.Foreign = map[*types.Func]token.Pos{}
		}
		if _, seen := res.Foreign[m]; !seen {
			res.Foreign[m] = sel.Pos()
		}
		return
	}
	if c == nil {
		c = &Contract{}
		res.Contracts[m] = c
		res.methods = append(res.methods, m)
	}
	c.Effects |= effects
}

// effectArgs reads effects passed as values, such as constrain.NoBlock.
func effectArgs(pass *analysis.Pass, name string, args []ast.Expr) Effect {
	var all Effect
	for _, arg := range args {
		var e Effect
		if s, ok := ast.Unparen(arg).(*ast.SelectorExpr); ok {
			if fn, ok := pass.TypesInfo.Uses[s.Sel].(*types.Func); ok && fn.Pkg() != nil && fn.Pkg().Path() == constrainPath {
				e = effectNames[fn.Name()]
			}
		}
		if e == 0 {
			pass.Reportf(arg.Pos(), "%s takes effects such as constrain.NoBlock", name)
			continue
		}
		if e == Scoped && name != "constrain.Func" {
			pass.Reportf(arg.Pos(), "%s can't promise Scoped, which only describes a func parameter", name)
			continue
		}
		if e == Terminates {
			// The implementation could call back into its caller, so
			// each side's proof would assume the other's.
			pass.Reportf(arg.Pos(), "%s can't promise Terminates, because a call through it could recurse", name)
			continue
		}
		if e == NoOverflow {
			pass.Reportf(arg.Pos(), "%s can't promise NoOverflow, which describes only a function's own arithmetic", name)
			continue
		}
		all |= e
	}
	return all
}

// readFunc reads constrain.Func(f, effects...), where f is a parameter of
// func type.
func readFunc(pass *analysis.Pass, sig *types.Signature, c *Contract, call *ast.CallExpr) {
	id, _ := ast.Unparen(call.Args[0]).(*ast.Ident)
	v, _ := pass.TypesInfo.Uses[id].(*types.Var)
	var slot Slot
	ok := v != nil
	if ok {
		slot, ok = params(sig)(v)
	}
	if !ok {
		pass.Reportf(call.Args[0].Pos(), "constrain.Func needs a parameter")
		return
	}
	if _, isFunc := v.Type().Underlying().(*types.Signature); !isFunc {
		pass.Reportf(call.Args[0].Pos(), "constrain.Func needs a parameter of func type, and %s is %s", v.Name(), v.Type())
		return
	}
	e := effectArgs(pass, "constrain.Func", call.Args[1:])
	if c.Funcs == nil {
		c.Funcs = map[int]Effect{}
	}
	c.Funcs[slot.Index] |= e
}

func typeRule(pass *analysis.Pass, res *Result, decl *ast.FuncDecl, call *ast.CallExpr, guard bool) {
	name := "constrain.LockLevel"
	if guard {
		name = "constrain.GuardedBy"
	}
	// fieldOf reads &v.path, or v.path itself when ptr is set, where v is
	// a variable of this block.
	fieldOf := func(e ast.Expr, ptr bool) (*types.Var, types.Type, []int, bool) {
		x, ok := lockAddr(e)
		if ptr {
			x, ok = e, true
		}
		id := rootIdent(x)
		var v *types.Var
		if ok && id != nil {
			v, _ = pass.TypesInfo.Uses[id].(*types.Var)
		}
		if v == nil || v.Pos() < decl.Body.Pos() || v.Pos() >= decl.Body.End() {
			pass.Reportf(e.Pos(), "%s needs the address of a field of a variable declared in this block", name)
			return nil, nil, nil, false
		}
		named, ok := types.Unalias(v.Type()).(*types.Named)
		if !ok || named.Obj().Pkg() != pass.Pkg {
			pass.Reportf(id.Pos(), "%s needs a variable of a named type declared in this package", name)
			return nil, nil, nil, false
		}
		comp := &compiler{info: pass.TypesInfo, sizes: pass.TypesSizes, resolve: func(w *types.Var) (Slot, bool) { return Slot{}, w == v }}
		_, path, err := comp.ref(x)
		if err != nil || len(path) == 0 {
			pass.Reportf(e.Pos(), "%s needs the address of a field of a variable declared in this block", name)
			return nil, nil, nil, false
		}
		t, ok := inside(v.Type(), path)
		if !ok {
			pass.Reportf(x.Pos(), "%s can't follow a pointer", name)
			return nil, nil, nil, false
		}
		return v, t, path, true
	}
	src := strings.TrimPrefix(types.ExprString(call), "constrain.")
	v, ft, field, ok := fieldOf(call.Args[0], false)
	if !ok {
		return
	}
	tn := types.Unalias(v.Type()).(*types.Named).Obj()
	tc := res.Types[tn]
	if tc == nil {
		tc = &TypeContract{}
		res.Types[tn] = tc
	}
	if !guard {
		if !IsLock(ft) {
			pass.Reportf(call.Args[0].Pos(), "%s needs a lock", name)
			return
		}
		tv := pass.TypesInfo.Types[call.Args[1]]
		n, exact := int64(0), false
		if tv.Value != nil {
			n, exact = constant.Int64Val(constant.ToInt(tv.Value))
		}
		if !exact || n < 0 {
			pass.Reportf(call.Args[1].Pos(), "%s needs a constant level of at least 0", name)
			return
		}
		tc.Levels = append(tc.Levels, Level{Mu: field, Level: int(n)})
		return
	}
	// A lock that the variable points to, as in GuardedBy(&s.n, s.mu)
	// where mu is a *sync.Mutex, is named by the field that holds it.
	_, ptr := lockAddr(call.Args[1])
	ptr = !ptr
	mv, _, mu, ok := fieldOf(call.Args[1], ptr)
	if !ok {
		return
	}
	if mv != v {
		pass.Reportf(call.Args[1].Pos(), "%s needs a lock in the same variable", name)
		return
	}
	tc.Guards = append(tc.Guards, Guard{Field: field, Mu: mu, Ptr: ptr, Src: src})
}
