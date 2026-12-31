// Package locks proves that guarded fields are only accessed with their lock
// held, that functions with Holds are only called with the lock held, that
// every function releases what it acquires, and that leveled locks are
// acquired from the highest level to the lowest, which rules out deadlock
// among them.
//
// The pass tracks, at each point of each function, the locks that are held on
// every path there (to allow an access) and on some path (to catch a second
// Lock, a leak and a level inversion). A lock is a path of fields from a
// pointer, so c.mu and d.mu are different locks unless c and d are the same
// SSA value.
package locks

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/internal/ssavars"
)

var Analyzer = &analysis.Analyzer{
	Name:      "locks",
	Doc:       "prove GuardedBy, Holds and LockLevel contracts",
	Requires:  []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer, effects.Infer},
	FactTypes: []analysis.Fact{(*Acquires)(nil)},
	Run:       run,
}

// Acquires is the fact exported for each function that may acquire a leveled
// lock, itself or through its calls, or that makes a call whose target is
// unknown, which may acquire anything.
type Acquires struct {
	Max     int // highest level acquired, or -1
	Unknown bool
}

func (*Acquires) AFact() {}

func (a *Acquires) String() string {
	return fmt.Sprintf("acquires(max=%d unknown=%v)", a.Max, a.Unknown)
}

type mode uint8

const (
	read  mode = 1
	write mode = 2
)

// A lock is the lock at a field path from a pointer.
type lock struct {
	base ssa.Value
	path string
}

type lockInfo struct {
	level int // -1 if unleveled
	name  string
	// named is whether name comes from the source. When it doesn't, the
	// first Lock or Unlock call on the lock names it by its receiver.
	named bool
}

type state struct {
	must     map[lock]mode // held on every path, in at least this mode
	may      map[lock]bool // held on some path
	deferred map[lock]bool // released by a deferred Unlock on every path that may hold it
}

func (s state) clone() state {
	return state{maps.Clone(s.must), maps.Clone(s.may), maps.Clone(s.deferred)}
}

func (s state) equal(t state) bool {
	return maps.Equal(s.must, t.must) && maps.Equal(s.may, t.may) && maps.Equal(s.deferred, t.deferred)
}

// meet joins the states at the end of two predecessors.
func meet(s, t state) state {
	r := state{must: map[lock]mode{}, may: maps.Clone(s.may), deferred: map[lock]bool{}}
	for l, m := range s.must {
		if n, ok := t.must[l]; ok {
			r.must[l] = min(m, n)
		}
	}
	for l := range t.may {
		r.may[l] = true
	}
	// A deferred Unlock covers a lock when every path that may hold it
	// deferred one, as in if c { mu.Lock(); defer mu.Unlock() }. A path that
	// never took the lock needs none.
	covers := func(x state, l lock) bool { return x.deferred[l] || !x.may[l] }
	for _, x := range []state{s, t} {
		for l := range x.deferred {
			if r.may[l] && covers(s, l) && covers(t, l) {
				r.deferred[l] = true
			}
		}
	}
	return r
}

type checker struct {
	pass      *analysis.Pass
	cres      *contract.Result
	infs      *effects.Inferences
	info      map[lock]lockInfo
	summaries map[*ssa.Function]*Acquires
	accessed  map[string]bool // guarded accesses already reported
	// inherit holds, for a closure passed only to a Scoped parameter, the
	// locks its creator holds at that call, in the closure's own terms.
	inherit map[*ssa.Function]map[lock]mode
	// releases holds, for a closure that its creator returns or defers to
	// hand off locks it holds, those locks in the closure's own terms. The
	// closure starts holding them and must release them.
	releases map[*ssa.Function]map[lock]mode
	// contracts is whether the package is checked: it imports constrain or
	// matches -checked. Without it there
	// is no way to state a lock handoff, such as a helper that locks for
	// its caller, so lock balance isn't checked.
	contracts bool
	prog      *ssa.Program
	// loads names each pointer loaded from a field path, as in f.d, by the
	// first load of that path from the same base, so that f.d.mu.Lock()
	// and a later f.d.mu.Unlock() name one lock.
	loads map[loadKey]ssa.Value
	// stored holds, for each top-level function, the fields that it or its
	// closures assign; a load of such a field names only itself.
	stored map[*ssa.Function]map[*types.Var]bool
}

type loadKey struct {
	base ssa.Value
	path string
}

func run(pass *analysis.Pass) (any, error) {
	c := &checker{
		pass:      pass,
		cres:      pass.ResultOf[contract.Analyzer].(*contract.Result),
		infs:      pass.ResultOf[effects.Infer].(*effects.Inferences),
		info:      map[lock]lockInfo{},
		summaries: map[*ssa.Function]*Acquires{},
		inherit:   map[*ssa.Function]map[lock]mode{},
		releases:  map[*ssa.Function]map[lock]mode{},
		loads:     map[loadKey]ssa.Value{},
		stored:    map[*ssa.Function]map[*types.Var]bool{},
	}
	c.contracts = c.cres.Checked
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	c.prog = ssaRes.Pkg.Prog
	var funcs []*ssa.Function
	for _, fn := range ssaRes.SrcFuncs {
		if !c.isPred(fn) && !inBlank(fn) {
			funcs = append(funcs, fn)
		}
	}
	c.summarize(funcs)
	// A closure is checked after the function that creates it, which finds
	// the locks it inherits.
	in := map[*ssa.Function]bool{}
	for _, fn := range funcs {
		in[fn] = true
	}
	var visit func(fn *ssa.Function)
	visit = func(fn *ssa.Function) {
		c.check(fn)
		for _, anon := range fn.AnonFuncs {
			if in[anon] {
				visit(anon)
			}
		}
	}
	for _, fn := range funcs {
		if fn.Parent() == nil {
			visit(fn)
		}
	}
	// NoLock promises, where they are made and where values are handed to
	// interfaces and func parameters that rely on them. Conversions also
	// happen in the package initializer.
	all := slices.Clone(funcs)
	if init := ssaRes.Pkg.Func("init"); init != nil {
		all = append(all, init)
	}
	for _, fn := range all {
		if obj, ok := fn.Object().(*types.Func); ok && fn.Parent() == nil {
			if ct := c.cres.Contracts[obj]; ct != nil && ct.Effects&contract.NoLock != 0 && ct.Trusted == "" {
				c.checkNoLock(fn)
			}
		}
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				c.noLockConversion(instr, convPos(instr, fn))
				c.noLockArgs(instr)
			}
		}
	}
	return nil, nil
}

// takesLocks describes what a summary may acquire, or returns "" when it
// acquires no leveled lock.
func takesLocks(a *Acquires) string {
	switch {
	case a.Unknown:
		return "may acquire any lock through a call whose target is unknown"
	case a.Max >= 0:
		return fmt.Sprintf("may acquire a lock of level %d", a.Max)
	}
	return ""
}

// checkNoLock reports what a NoLock function does that may acquire a leveled
// lock: a Lock itself, or a call that may.
func (c *checker) checkNoLock(fn *ssa.Function) {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			call, ok := instr.(ssa.CallInstruction)
			if !ok {
				continue
			}
			if _, isGo := instr.(*ssa.Go); isGo {
				continue // another goroutine's locks
			}
			common := call.Common()
			if op, l := lockOp(common); op == "Lock" || op == "RLock" {
				base, path := c.fieldPath(l)
				lk := c.lockAt(base, path)
				if lv := c.info[lk].level; lv >= 0 {
					c.pass.Reportf(call.Pos(), "NoLock: locks %s (level %d)", c.info[lk].name, lv)
				}
				continue
			}
			if why := takesLocks(c.withArgs(common, c.summary(common))); why != "" {
				c.pass.Reportf(call.Pos(), "NoLock: calls %s, which %s", calleeName(common), why)
			}
		}
	}
}

func calleeName(common *ssa.CallCommon) string {
	if common.IsInvoke() {
		return common.Method.FullName()
	}
	if fn := common.StaticCallee(); fn != nil {
		if obj, ok := fn.Object().(*types.Func); ok {
			return obj.Origin().FullName()
		}
		return fn.String()
	}
	return "a func value of type " + common.Value.Type().String()
}

// noLockConversion checks that a value converted to an interface whose
// methods promise NoLock keeps it.
func (c *checker) noLockConversion(instr ssa.Instruction, pos token.Pos) {
	var src, dst types.Type
	switch i := instr.(type) {
	case *ssa.MakeInterface:
		src, dst = i.X.Type(), i.Type()
	case *ssa.ChangeInterface:
		src, dst = i.X.Type(), i.Type()
	case *ssa.ChangeType:
		src, dst = i.X.Type(), i.Type()
	default:
		return
	}
	iface, ok := dst.Underlying().(*types.Interface)
	if !ok {
		return
	}
	_, isParam := types.Unalias(src).(*types.TypeParam)
	_, fromIface := src.Underlying().(*types.Interface)
	for m := range iface.Methods() {
		m = m.Origin()
		ct := c.cres.Contracts[m]
		if ct == nil || ct.Effects&contract.NoLock == 0 || ct.Effects&contract.NoBlock != 0 {
			continue // NoBlock, which implies NoLock, is proved by effects
		}
		if isParam {
			c.pass.Reportf(pos, "NoLock: converting type parameter %s to %s can't check that every instantiation keeps %s's contract", src, dst, m.Name())
			continue
		}
		obj, _, _ := types.LookupFieldOrMethod(src, false, m.Pkg(), m.Name())
		impl, ok := obj.(*types.Func)
		if !ok {
			continue
		}
		impl = impl.Origin()
		if fromIface {
			if sc := c.cres.Contracts[impl]; sc == nil || sc.Effects&(contract.NoLock|contract.NoBlock) == 0 {
				c.pass.Reportf(pos, "NoLock: converts %s to %s, but %s does not promise NoLock", src, dst, impl.FullName())
			}
			continue
		}
		fv := c.prog.FuncValue(impl)
		if fv == nil {
			continue
		}
		if why := takesLocks(c.summary(&ssa.CallCommon{Value: fv})); why != "" {
			c.pass.Reportf(pos, "NoLock: converts %s to %s, but %s %s", src, dst, impl.FullName(), why)
		}
	}
}

// convPos finds a source position for a conversion. An implicit one has
// none, so it falls back to the instruction that uses the value.
func convPos(instr ssa.Instruction, fn *ssa.Function) token.Pos {
	if p := instr.Pos(); p.IsValid() {
		return p
	}
	if v, ok := instr.(ssa.Value); ok && v.Referrers() != nil {
		for _, r := range *v.Referrers() {
			if p := r.Pos(); p.IsValid() {
				return p
			}
		}
	}
	return fn.Pos()
}

// noLockArgs checks that what a call passes for a func parameter whose Func
// contract promises NoLock keeps it.
func (c *checker) noLockArgs(instr ssa.Instruction) {
	call, ok := instr.(ssa.CallInstruction)
	if !ok {
		return
	}
	common := call.Common()
	fn := common.StaticCallee()
	if fn == nil {
		return
	}
	obj, ok := fn.Object().(*types.Func)
	if !ok {
		return
	}
	ct := c.cres.Contracts[obj.Origin()]
	if ct == nil {
		return
	}
	for i, want := range ct.Funcs {
		if want&contract.NoLock == 0 || want&contract.NoBlock != 0 || i >= len(common.Args) {
			continue
		}
		if why := takesLocks(c.funcValue(common.Args[i])); why != "" {
			c.pass.Reportf(instr.Pos(), "NoLock: passes a function for %s that %s", paramName(obj, i), why)
		}
	}
}

// paramName names parameter i of fn, counting the receiver as 0.
func paramName(fn *types.Func, i int) string {
	sig := fn.Signature()
	if sig.Recv() != nil {
		if i == 0 {
			return sig.Recv().Name()
		}
		i--
	}
	return sig.Params().At(i).Name()
}

// inBlank reports whether fn is, or is inside, a func _(), which never runs.
func inBlank(fn *ssa.Function) bool {
	for fn.Parent() != nil {
		fn = fn.Parent()
	}
	decl, ok := fn.Syntax().(*ast.FuncDecl)
	return ok && decl.Name.Name == "_"
}

func (c *checker) isPred(fn *ssa.Function) bool {
	lit, ok := fn.Syntax().(*ast.FuncLit)
	return ok && c.cres.Predicates[lit]
}

// canon sees through type changes and variables stored once.
func (c *checker) canon(v ssa.Value) ssa.Value {
	for {
		switch x := v.(type) {
		case *ssa.ChangeType:
			v = x.X
			continue
		case *ssa.UnOp:
			if x.Op != token.MUL {
				break
			}
			switch addr := x.X.(type) {
			case *ssa.FieldAddr:
				if f := field(addr); f != nil && !c.assigns(x.Parent())[f] {
					base, path := c.fieldPath(addr)
					k := loadKey{base, key(path)}
					if first, ok := c.loads[k]; ok {
						return first
					}
					c.loads[k] = x
				}
			case *ssa.Alloc:
				if s := ssavars.Frozen(addr, c.isPred); s != nil {
					v = s
					continue
				}
			case *ssa.Global:
				// Every read of a package variable that the function
				// doesn't assign sees one value, as a field's does, so
				// the first read names them all.
				if first := c.globalLoad(x.Parent(), addr); first != nil {
					return first
				}
			case *ssa.FreeVar:
				// Every read of a frozen captured variable sees one value,
				// so the first read names them all.
				if ssavars.FrozenFree(addr, c.isPred) {
					for _, r := range *addr.Referrers() {
						if u, ok := r.(*ssa.UnOp); ok && u.Op == token.MUL {
							return u
						}
					}
				}
			}
		}
		return v
	}
}

// globalLoad returns the first load of g in fn, or nil when the top-level
// function around fn, or a closure in it, assigns g.
func (c *checker) globalLoad(fn *ssa.Function, g *ssa.Global) ssa.Value {
	top := fn
	for top.Parent() != nil {
		top = top.Parent()
	}
	assigned := false
	var walk func(f *ssa.Function)
	walk = func(f *ssa.Function) {
		for _, b := range f.Blocks {
			for _, instr := range b.Instrs {
				if st, ok := instr.(*ssa.Store); ok && st.Addr == g {
					assigned = true
				}
			}
		}
		for _, anon := range f.AnonFuncs {
			walk(anon)
		}
	}
	walk(top)
	if assigned {
		return nil
	}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if u, ok := instr.(*ssa.UnOp); ok && u.Op == token.MUL && u.X == g {
				return u
			}
		}
	}
	return nil
}

// field returns the struct field that fa addresses.
func field(fa *ssa.FieldAddr) *types.Var {
	p, ok := fa.X.Type().Underlying().(*types.Pointer)
	if !ok {
		return nil
	}
	st, ok := p.Elem().Underlying().(*types.Struct)
	if !ok {
		return nil
	}
	return st.Field(fa.Field).Origin()
}

// assigns returns the fields that the top-level function around fn, or any
// closure in it, stores to, apart from initializing a composite literal.
// Reloading any other field reads the value of the first load, unless a
// callee assigns it, which the pass assumes doesn't happen while a lock
// taken through it is held.
func (c *checker) assigns(fn *ssa.Function) map[*types.Var]bool {
	for fn != nil && fn.Parent() != nil {
		fn = fn.Parent()
	}
	if out, ok := c.stored[fn]; ok {
		return out
	}
	out := map[*types.Var]bool{}
	c.stored[fn] = out
	var walk func(f *ssa.Function)
	walk = func(f *ssa.Function) {
		for _, b := range f.Blocks {
			for _, instr := range b.Instrs {
				st, ok := instr.(*ssa.Store)
				if !ok {
					continue
				}
				fa, ok := st.Addr.(*ssa.FieldAddr)
				if !ok {
					continue
				}
				if a, ok := fa.X.(*ssa.Alloc); ok && a.Comment == "complit" {
					continue
				}
				if v := field(fa); v != nil {
					out[v] = true
				}
			}
		}
		for _, anon := range f.AnonFuncs {
			walk(anon)
		}
	}
	if fn != nil {
		walk(fn)
	}
	return out
}

// fieldPath splits an address into a base pointer and a path of fields.
func (c *checker) fieldPath(addr ssa.Value) (ssa.Value, []int) {
	var path []int
	for {
		fa, ok := addr.(*ssa.FieldAddr)
		if !ok {
			return c.canon(addr), path
		}
		path = append([]int{fa.Field}, path...)
		addr = fa.X
	}
}

// structs returns the struct types along a path from base, which points to
// the first: structs[k] holds the field path[k].
func structs(base ssa.Value, path []int) []types.Type {
	p, ok := base.Type().Underlying().(*types.Pointer)
	if !ok {
		return nil
	}
	t := p.Elem()
	var out []types.Type
	for _, i := range path {
		out = append(out, t)
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			return out
		}
		t = st.Field(i).Type()
	}
	return append(out, t)
}

func (c *checker) typeContract(t types.Type) *contract.TypeContract {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok {
		return nil
	}
	return c.cres.Types[n.Origin().Obj()]
}

func key(path []int) string {
	var b strings.Builder
	for i, n := range path {
		if i > 0 {
			b.WriteByte('.')
		}
		fmt.Fprint(&b, n)
	}
	return b.String()
}

// lockAt names the lock at path from base and records its level.
func (c *checker) lockAt(base ssa.Value, path []int) lock {
	l := lock{base, key(path)}
	if _, ok := c.info[l]; ok {
		return l
	}
	info := lockInfo{level: -1, name: describe(base, path), named: sourceName(base) != ""}
	ts := structs(base, path)
	for k := range path {
		if k >= len(ts) {
			break
		}
		if tc := c.typeContract(ts[k]); tc != nil {
			for _, lv := range tc.Levels {
				if slices.Equal(lv.Mu, path[k:]) {
					info.level = lv.Level
				}
			}
		}
	}
	c.info[l] = info
	return l
}

// guardLock names the lock that guards a field: the lock at path from base,
// or, when ptr is set, the lock that the pointer at path points to. That lock
// is named by the first load of the pointer, as a Lock call through it is; a
// function that hasn't loaded the pointer can't hold the lock, so it gets a
// name of its own.
func (c *checker) guardLock(base ssa.Value, path []int, ptr bool) lock {
	if !ptr {
		return c.lockAt(base, path)
	}
	if first, ok := c.loads[loadKey{base, key(path)}]; ok {
		return c.lockAt(first, nil)
	}
	l := lock{base, key(path) + "*"}
	if _, ok := c.info[l]; !ok {
		c.info[l] = lockInfo{level: -1, name: describe(base, path), named: true}
	}
	return l
}

// nameAt names l, when its name doesn't come from the source, by the receiver
// of the Lock, Unlock or TryLock call at pos, such as rt.mu in rt.mu.Unlock(),
// instead of the SSA value it was reached through.
func (c *checker) nameAt(l lock, pos token.Pos) {
	info := c.info[l]
	if info.named || !pos.IsValid() {
		return
	}
	for _, f := range c.pass.Files {
		if pos < f.FileStart || pos >= f.FileEnd {
			continue
		}
		path, _ := astutil.PathEnclosingInterval(f, pos, pos)
		for _, n := range path {
			var call *ast.CallExpr
			switch n := n.(type) {
			case *ast.CallExpr:
				call = n
			case *ast.DeferStmt:
				call = n.Call
			case *ast.GoStmt:
				call = n.Call
			}
			if call == nil {
				continue
			}
			if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok {
				info.name, info.named = types.ExprString(sel.X), true
				c.info[l] = info
			}
			return
		}
	}
}

func describe(base ssa.Value, path []int) string {
	name := sourceName(base)
	if name == "" {
		name = "(" + base.String() + ")"
	}
	ts := structs(base, path)
	for k, i := range path {
		if k < len(ts) {
			if st, ok := ts[k].Underlying().(*types.Struct); ok {
				name += "." + st.Field(i).Name()
				continue
			}
		}
		name += fmt.Sprintf(".%d", i)
	}
	return name
}

// sourceName names v as the source does, when go/ssa recorded the variable it
// came from: a parameter, a captured or global variable, the value of a local
// variable, or a variable merged at a phi. It returns "" otherwise.
func sourceName(v ssa.Value) string {
	switch x := v.(type) {
	case *ssa.Parameter, *ssa.FreeVar, *ssa.Global:
		return x.Name()
	case *ssa.Phi:
		return x.Comment
	case *ssa.Alloc:
		if x.Comment == "complit" {
			return "" // a composite literal, not a variable
		}
		return x.Comment
	case *ssa.UnOp:
		if x.Op != token.MUL {
			return ""
		}
		switch y := x.X.(type) {
		case *ssa.FieldAddr:
			if f := field(y); f != nil {
				if n := sourceName(y.X); n != "" {
					return n + "." + f.Name() // a pointer loaded from a field
				}
			}
		case *ssa.Alloc, *ssa.FreeVar, *ssa.Global:
			return sourceName(y) // the variable's value
		case *ssa.Parameter:
			return "(*" + y.Name() + ")"
		}
	}
	return ""
}

// lockOp reports which sync method a call is, if any.
func lockOp(common *ssa.CallCommon) (op string, l ssa.Value) {
	callee := common.StaticCallee()
	if callee == nil || len(common.Args) == 0 {
		return "", nil
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return "", nil
	}
	switch obj.FullName() {
	case "(*sync.Mutex).Lock", "(*sync.RWMutex).Lock":
		return "Lock", common.Args[0]
	case "(*sync.RWMutex).RLock":
		return "RLock", common.Args[0]
	case "(*sync.Mutex).TryLock", "(*sync.RWMutex).TryLock":
		return "TryLock", common.Args[0]
	case "(*sync.RWMutex).TryRLock":
		return "TryRLock", common.Args[0]
	case "(*sync.Mutex).Unlock", "(*sync.RWMutex).Unlock", "(*sync.RWMutex).RUnlock":
		return "Unlock", common.Args[0]
	}
	return "", nil
}

func (c *checker) contractOf(common *ssa.CallCommon) *contract.Contract {
	callee := common.StaticCallee()
	if callee == nil {
		return nil
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return nil
	}
	return c.cres.Contracts[obj.Origin()]
}

// paramEffects reports what a called func parameter promises: its Func
// contract, or Scoped when inference found that the body keeps it so.
func (c *checker) paramEffects(v ssa.Value) (contract.Effect, bool) {
	if e, ok := c.cres.FuncEffects(v); ok {
		return e, true
	}
	p, ok := v.(*ssa.Parameter)
	if !ok || p.Parent().Parent() != nil {
		return 0, false
	}
	obj, ok := p.Parent().Object().(*types.Func)
	if !ok {
		return 0, false
	}
	i := slices.Index(p.Parent().Params, p)
	if e := c.infs.FuncsOf(obj)[i]; e&contract.Scoped != 0 {
		return e, true
	}
	return 0, false
}

// summary returns what a call may acquire.
func (c *checker) summary(common *ssa.CallCommon) *Acquires {
	if _, ok := common.Value.(*ssa.Builtin); ok {
		return &Acquires{Max: -1}
	}
	if e, ok := c.paramEffects(common.Value); ok {
		// A Scoped parameter's locks are charged to the call that passes
		// it, by withArgs.
		if e&(contract.NoBlock|contract.NoLock|contract.Scoped) != 0 {
			return &Acquires{Max: -1}
		}
		return &Acquires{Max: -1, Unknown: true}
	}
	if common.IsInvoke() {
		// Acquiring a lock blocks, and effects proves that every type
		// converted to the interface keeps its method's NoBlock; this pass
		// proves NoLock the same way.
		if ct := c.cres.Contracts[common.Method.Origin()]; ct != nil && ct.Effects&(contract.NoBlock|contract.NoLock) != 0 {
			return &Acquires{Max: -1}
		}
		return &Acquires{Max: -1, Unknown: true}
	}
	if fr, ok := c.infs.FuncResult(common.Value); ok {
		// A func result that keeps NoBlock, such as an iterator, takes no
		// locks; withArgs charges what its Scoped parameters take.
		if fr.Effects&contract.NoBlock != 0 {
			return &Acquires{Max: -1}
		}
		return &Acquires{Max: -1, Unknown: true}
	}
	callee := common.StaticCallee()
	if callee == nil {
		return &Acquires{Max: -1, Unknown: true}
	}
	if obj, ok := callee.Object().(*types.Func); ok {
		// effects proves NoBlock, by contract or by inference, or the callee
		// is Trusted for it.
		if c.infs.Effects(obj)&contract.NoBlock != 0 {
			return &Acquires{Max: -1}
		}
		// NoLock is proved where it is declared.
		if ct := c.cres.Contracts[obj.Origin()]; ct != nil && ct.Effects&contract.NoLock != 0 {
			return &Acquires{Max: -1}
		}
	}
	if s := c.summaries[callee]; s != nil {
		return s
	}
	if obj, ok := callee.Object().(*types.Func); ok && obj.Pkg() == c.pass.Pkg {
		// A method value's wrapper, or an instance of a generic function,
		// runs the body of the function it was made from.
		if fv := c.prog.FuncValue(obj.Origin()); fv != nil && fv != callee {
			if s := c.summaries[fv]; s != nil {
				return s
			}
		}
	}
	if obj, ok := callee.Object().(*types.Func); ok {
		fact := new(Acquires)
		if c.pass.ImportObjectFact(obj.Origin(), fact) {
			return fact
		}
	}
	// A function in a package without facts, such as the standard library,
	// acquires only its own locks, which have no levels.
	return &Acquires{Max: -1}
}

// withArgs adds to sub, the summary of a call, what the functions it passes to
// Scoped parameters may acquire, since they run during the call.
func (c *checker) withArgs(common *ssa.CallCommon, sub *Acquires) *Acquires {
	funcs := c.funcsOf(common)
	if funcs == nil {
		return sub
	}
	out := *sub
	for k, arg := range common.Args {
		if funcs[k]&contract.Scoped == 0 {
			continue
		}
		a := c.funcValue(arg)
		out.Max = max(out.Max, a.Max)
		out.Unknown = out.Unknown || a.Unknown
	}
	return &out
}

// funcsOf returns what a static callee's func parameters promise, from its
// contract, the standard library tables, or inference. A func result, such as
// an iterator, has Scoped parameters from the table or inference too.
func (c *checker) funcsOf(common *ssa.CallCommon) map[int]contract.Effect {
	if fr, ok := c.infs.FuncResult(common.Value); ok {
		return fr.Funcs
	}
	if common.IsInvoke() || common.StaticCallee() == nil {
		return nil
	}
	obj, ok := common.StaticCallee().Object().(*types.Func)
	if !ok {
		return nil
	}
	return c.infs.FuncsOf(obj)
}

// funcValue summarizes what calling the func value v may acquire.
func (c *checker) funcValue(v ssa.Value) *Acquires {
	for {
		ct, ok := v.(*ssa.ChangeType)
		if !ok {
			break
		}
		v = ct.X
	}
	switch x := v.(type) {
	case *ssa.Const:
		return &Acquires{Max: -1} // calling nil takes no locks
	case *ssa.MakeClosure:
		v = x.Fn
	}
	if fn, ok := v.(*ssa.Function); ok {
		return c.summary(&ssa.CallCommon{Value: fn})
	}
	if fr, ok := c.infs.FuncResult(v); ok && fr.Effects&contract.NoBlock != 0 {
		// Whoever calls it supplies its Scoped arguments and is charged
		// for them.
		return &Acquires{Max: -1}
	}
	return c.summary(&ssa.CallCommon{Value: v})
}

// summarize computes what each function may acquire, to a fixed point over
// calls within the package, and exports it.
func (c *checker) summarize(funcs []*ssa.Function) {
	for _, fn := range funcs {
		c.summaries[fn] = &Acquires{Max: -1}
	}
	for changed := true; changed; {
		changed = false
		for _, fn := range funcs {
			s := c.summaries[fn]
			old := *s
			for _, b := range fn.Blocks {
				for _, instr := range b.Instrs {
					call, ok := instr.(ssa.CallInstruction)
					if !ok {
						continue
					}
					if _, isGo := instr.(*ssa.Go); isGo {
						continue // another goroutine's locks
					}
					common := call.Common()
					if op, l := lockOp(common); op == "Lock" || op == "RLock" {
						base, path := c.fieldPath(l)
						s.Max = max(s.Max, c.info[c.lockAt(base, path)].level)
						continue
					}
					sub := c.withArgs(common, c.summary(common))
					s.Max = max(s.Max, sub.Max)
					s.Unknown = s.Unknown || sub.Unknown
				}
			}
			changed = changed || *s != old
		}
	}
	// A package without contracts, such as the standard library, is taken to
	// acquire only its own locks, as summary assumes for packages without
	// facts. Exporting Unknown for it would flag every call to fmt.Errorf.
	for _, fn := range funcs {
		if obj, ok := fn.Object().(*types.Func); ok && fn.Parent() == nil {
			if s := c.summaries[fn]; s.Max >= 0 || s.Unknown && c.contracts {
				c.pass.ExportObjectFact(obj, s)
			}
		}
	}
}

// check analyzes one function: a forward dataflow of held locks, then one
// pass over the instructions to report.
func (c *checker) check(fn *ssa.Function) {
	if len(fn.Blocks) == 0 {
		return
	}
	var own *contract.Contract
	if obj, ok := fn.Object().(*types.Func); ok && fn.Parent() == nil {
		own = c.cres.Contracts[obj]
	}
	// A Trusted function's closures are trusted with it, such as a
	// callback that releases a lock the function took.
	top := fn
	for top.Parent() != nil {
		top = top.Parent()
	}
	if obj, ok := top.Object().(*types.Func); ok {
		if ct := c.cres.Contracts[obj]; ct != nil && ct.Trusted != "" {
			return
		}
	}
	// entry is what the caller holds; exit is what it must hold on return,
	// and nothing else.
	entry := state{must: map[lock]mode{}, may: map[lock]bool{}, deferred: map[lock]bool{}}
	exit := map[lock]reqInfo{}
	for l, m := range c.inherit[fn] {
		entry.must[l] = m
		entry.may[l] = true
		exit[l] = reqInfo{m, contract.LockHolds}
	}
	for l, m := range c.releases[fn] {
		entry.must[l] = m
		entry.may[l] = true
	}
	if own != nil {
		for _, h := range own.Holds {
			if h.Slot.Index >= len(fn.Params) {
				continue
			}
			l := c.lockAt(c.canon(fn.Params[h.Slot.Index]), h.Path)
			m := reqMode(h)
			if h.Kind != contract.LockAcquires {
				entry.must[l] = m
				entry.may[l] = true
			}
			if h.Kind != contract.LockReleases {
				exit[l] = reqInfo{m, h.Kind}
			}
		}
	}

	in := map[*ssa.BasicBlock]state{}
	out := map[*ssa.BasicBlock]state{}
	for changed := true; changed; {
		changed = false
		for _, b := range fn.Blocks {
			s, ok := c.blockIn(fn, b, entry, out)
			if !ok {
				continue
			}
			in[b] = s
			s = s.clone()
			for _, instr := range b.Instrs {
				c.step(instr, &s, nil)
			}
			if old, ok := out[b]; !ok || !old.equal(s) {
				out[b] = s
				changed = true
			}
		}
	}

	seen := map[string]bool{}
	c.accessed = map[string]bool{}
	end := fn.Pos()
	switch syn := fn.Syntax().(type) {
	case *ast.FuncDecl:
		end = syn.Body.Rbrace
	case *ast.FuncLit:
		end = syn.Body.Rbrace
	}
	report := func(pos token.Pos, format string, args ...any) {
		if !pos.IsValid() {
			pos = end // an implicit return
		}
		msg := fmt.Sprintf(format, args...)
		if k := fmt.Sprint(pos, msg); !seen[k] {
			seen[k] = true
			c.pass.Reportf(pos, "%s", msg)
		}
	}
	for _, b := range fn.Blocks {
		s, ok := in[b]
		if !ok {
			continue
		}
		s = s.clone()
		for _, instr := range b.Instrs {
			if r, ok := instr.(*ssa.Return); ok {
				c.balance(r, s, exit, report)
			}
			c.step(instr, &s, report)
		}
	}
}

func (c *checker) blockIn(fn *ssa.Function, b *ssa.BasicBlock, entry state, out map[*ssa.BasicBlock]state) (state, bool) {
	if b == fn.Blocks[0] {
		return entry.clone(), true
	}
	var s state
	found := false
	for _, p := range b.Preds {
		o, ok := out[p]
		if ok {
			o = c.tried(p, b, o)
		}
		switch {
		case !ok:
		case !found:
			s, found = o.clone(), true
		default:
			s = meet(s, o)
		}
	}
	return s, found
}

// tried returns s, the state at the end of p, as it reaches b. When p ends by
// branching on a TryLock or TryRLock and b is where it succeeded, the lock is
// held there. A TryLock never waits, so it can't break the lock order, and
// on the other branch nothing was taken.
func (c *checker) tried(p, b *ssa.BasicBlock, s state) state {
	br, ok := p.Instrs[len(p.Instrs)-1].(*ssa.If)
	if !ok || p.Succs[0] != b || p.Succs[1] == b {
		return s
	}
	call, ok := br.Cond.(*ssa.Call)
	if !ok {
		return s
	}
	op, arg := lockOp(&call.Call)
	if op != "TryLock" && op != "TryRLock" {
		return s
	}
	l := c.lockAt(c.fieldPath(arg))
	c.nameAt(l, call.Pos())
	s = s.clone()
	s.must[l] = write
	if op == "TryRLock" {
		s.must[l] = read
	}
	s.may[l] = true
	return s
}

type reporter func(pos token.Pos, format string, args ...any)

// step applies an instruction to the held locks, reporting what it breaks
// when report is set.
func (c *checker) step(instr ssa.Instruction, s *state, report reporter) {
	if report != nil {
		c.accesses(instr, *s, report)
	}
	call, ok := instr.(ssa.CallInstruction)
	if !ok {
		return
	}
	common := call.Common()
	if at := contract.CallPos(call); report != nil && !instr.Pos().IsValid() && at.IsValid() {
		inner := report
		report = func(pos token.Pos, format string, args ...any) {
			if !pos.IsValid() {
				pos = at
			}
			inner(pos, format, args...)
		}
	}
	op, arg := lockOp(common)
	var l lock
	if op != "" {
		base, path := c.fieldPath(arg)
		l = c.lockAt(base, path)
		c.nameAt(l, call.Pos())
	}
	ct := c.contractOf(common)
	var reqs []contract.LockReq
	if ct != nil {
		reqs = ct.Holds
	}
	reqLock := func(h contract.LockReq) (lock, bool) {
		if h.Slot.Index >= len(common.Args) {
			return lock{}, false
		}
		return c.lockAt(c.canon(common.Args[h.Slot.Index]), h.Path), true
	}
	switch instr.(type) {
	case *ssa.Defer:
		if report != nil {
			c.deferClosure(common, *s)
		}
		if op == "Unlock" {
			s.deferred[l] = true
		}
		// A deferred closure that unlocks, as in defer func() { mu.Unlock() }().
		// The closure is checked as starting with the lock held.
		if len(common.Args) == 0 && !common.IsInvoke() {
			for l := range c.releasedBy(common.Value, *s, report != nil) {
				s.deferred[l] = true
			}
		}
		for _, h := range reqs {
			if l, ok := reqLock(h); ok && h.Kind == contract.LockReleases {
				s.deferred[l] = true
			}
		}
		return
	case *ssa.Call:
		// A closure or method value called here that unlocks, as in
		// abort := func() { mu.Unlock() } or func() { defer mu.Unlock() }().
		// The closure is checked as starting with the lock held.
		if op == "" && ct == nil && !common.IsInvoke() {
			for l := range c.releasedBy(common.Value, *s, report != nil) {
				delete(s.must, l)
				delete(s.may, l)
			}
		}
	case *ssa.Go:
		if report != nil && len(reqs) > 0 {
			report(instr.Pos(), "a goroutine doesn't share its creator's locks, but %s has a lock clause about %s", common.StaticCallee().Name(), reqs[0].Src)
		}
		return
	}
	switch op {
	case "Lock", "RLock":
		if report != nil {
			c.acquire(instr, l, *s, report)
		}
		s.must[l] = write
		if op == "RLock" {
			s.must[l] = read
		}
		s.may[l] = true
		return
	case "TryLock", "TryRLock":
		return // tried adds the lock where the call returned true
	case "Unlock":
		if report != nil && c.contracts && !s.may[l] {
			report(instr.Pos(), "unlocks %s, which it doesn't hold", c.info[l].name)
		}
		delete(s.must, l)
		delete(s.may, l)
		return
	}
	before := *s
	if len(reqs) > 0 {
		before = s.clone()
	}
	acquired := -1 // highest level that the callee's Acquires take
	for _, h := range reqs {
		l, ok := reqLock(h)
		if !ok {
			continue
		}
		switch h.Kind {
		case contract.LockHolds, contract.LockReleases:
			if report != nil && before.must[l] < reqMode(h) {
				report(instr.Pos(), "calls %s without holding %s", common.StaticCallee().Name(), h.Src)
			}
			if h.Kind == contract.LockReleases {
				delete(s.must, l)
				delete(s.may, l)
			}
		case contract.LockAcquires:
			if report != nil {
				c.acquire(instr, l, before, report)
			}
			s.must[l] = reqMode(h)
			s.may[l] = true
			acquired = max(acquired, c.info[l].level)
		}
	}
	if report == nil {
		return
	}
	if report != nil {
		c.passClosures(common, before)
	}
	if lowest, held := c.lowestHeld(before); held {
		sub := c.withArgs(common, c.summary(common))
		if e, ok := c.paramEffects(common.Value); ok && e&contract.Scoped != 0 && e&contract.NoBlock == 0 {
			// The callback was charged to our caller, who can't see the
			// locks held here.
			sub = &Acquires{Max: -1, Unknown: true}
		}
		switch {
		case !sub.Unknown && acquired >= 0 && sub.Max <= acquired:
			// acquire already checked the order of what the callee takes.
		case sub.Unknown:
			report(instr.Pos(), "calls through an unknown target while holding %s (level %d), which may acquire any lock", c.info[lowest].name, c.info[lowest].level)
		case sub.Max >= c.info[lowest].level:
			name := "a func value"
			if fr, ok := c.infs.FuncResult(common.Value); ok {
				name = fr.Name
			} else if callee := common.StaticCallee(); callee != nil {
				name = callee.Name()
			}
			report(instr.Pos(), "calls %s, which may acquire a lock of level %d, while holding %s (level %d)", name, sub.Max, c.info[lowest].name, c.info[lowest].level)
		}
	}
}

// lowestHeld returns the leveled lock with the lowest level that may be held.
func (c *checker) lowestHeld(s state) (lock, bool) {
	var best lock
	found := false
	for l := range s.may {
		if lv := c.info[l].level; lv >= 0 && (!found || lv < c.info[best].level) {
			best, found = l, true
		}
	}
	return best, found
}

func (c *checker) acquire(instr ssa.Instruction, l lock, s state, report reporter) {
	if s.may[l] {
		if c.contracts {
			report(instr.Pos(), "locks %s, which it may already hold", c.info[l].name)
		}
		return
	}
	lv := c.info[l].level
	if lowest, held := c.lowestHeld(s); held && lv >= 0 && lv >= c.info[lowest].level {
		report(instr.Pos(), "locks %s (level %d) while holding %s (level %d); take locks from the highest level to the lowest", c.info[l].name, lv, c.info[lowest].name, c.info[lowest].level)
	}
}

type reqInfo struct {
	mode mode
	kind contract.LockKind
}

func reqMode(h contract.LockReq) mode {
	if h.Read {
		return read
	}
	return write
}

// balance checks that a return holds exactly the locks that the function's
// contract says it returns with.
func (c *checker) balance(r *ssa.Return, s state, exit map[lock]reqInfo, report reporter) {
	if !c.contracts {
		// Without contracts a handoff can't be stated. A closure that
		// inherits its creator's locks may still release them around
		// user code, as go/token's FileSet.Iterate does.
		return
	}
	handed := c.handOff(r, s)
	for l := range s.may {
		if _, ok := exit[l]; !ok && !s.deferred[l] && !handed[l] {
			report(r.Pos(), "may return holding %s", c.info[l].name)
		}
	}
	for l, want := range exit {
		if s.must[l] < want.mode || s.deferred[l] {
			why := "which its caller holds"
			if want.kind == contract.LockAcquires {
				why = "which it promises to acquire"
			}
			report(r.Pos(), "may return without %s, %s", c.info[l].name, why)
		}
	}
}

// handOff returns the locks that a return hands to its caller along with a
// func that releases them, as in
//
//	mu.Lock()
//	return func() { mu.Unlock() }
//
// The closure is then checked as starting with the lock held, so it must
// release it on every path. Whether the caller calls the func isn't checked.
func (c *checker) handOff(r *ssa.Return, s state) map[lock]bool {
	out := map[lock]bool{}
	for _, v := range r.Results {
		for {
			ct, ok := v.(*ssa.ChangeType)
			if !ok {
				break
			}
			v = ct.X
		}
		for l := range c.releasedBy(v, s, true) {
			out[l] = true
		}
	}
	return out
}

// releasedBy returns the locks held in s that the func value v releases when
// called: a method value such as mu.Unlock, or of a method whose contract
// Releases the lock, or a closure that unlocks a lock it captures or a
// package variable. When record is set, a closure is noted to start holding
// those locks, and to start holding only what every such use handed it.
func (c *checker) releasedBy(v ssa.Value, s state, record bool) map[lock]bool {
	out := map[lock]bool{}
	// A func literal that captures nothing is its function.
	mc, ok := v.(*ssa.MakeClosure)
	if !ok {
		fn, ok := v.(*ssa.Function)
		if !ok || fn.Parent() == nil {
			return out
		}
		mc = &ssa.MakeClosure{Fn: fn}
	}
	fn := mc.Fn.(*ssa.Function)
	if strings.HasSuffix(fn.Name(), "$bound") && len(mc.Bindings) == 1 {
		// The wrapper's object is the method it binds.
		for _, l := range c.released(&ssa.CallCommon{Value: fn, Args: mc.Bindings}) {
			if s.must[l] != 0 {
				out[l] = true
			}
		}
		return out
	}
	got := map[lock]mode{}
	for l, m := range s.must {
		base, ok := l.base, false
		switch x := base.(type) {
		case *ssa.Global:
		case *ssa.UnOp:
			// A pointer loaded from a package variable: the closure's
			// own load of it.
			g, isGlobal := x.X.(*ssa.Global)
			if !isGlobal {
				if base, ok = c.captured(mc, l.base); !ok {
					continue
				}
				break
			}
			if base = c.globalLoad(fn, g); base == nil {
				continue
			}
		default:
			if base, ok = c.captured(mc, l.base); !ok {
				continue
			}
		}
		cl := lock{base, l.path}
		if !c.unlocks(fn, cl) {
			continue
		}
		if _, ok := c.info[cl]; !ok {
			c.info[cl] = c.info[l]
		}
		got[cl] = m
		out[l] = true
	}
	if !record {
		return out
	}
	if old, seen := c.releases[fn]; seen {
		for l, m := range got {
			if n, ok := old[l]; ok {
				got[l] = min(m, n)
			} else {
				delete(got, l)
			}
		}
	}
	c.releases[fn] = got
	return out
}

// released returns the locks a call releases: an Unlock, or a call to a
// function whose contract Releases a lock.
func (c *checker) released(common *ssa.CallCommon) []lock {
	if op, arg := lockOp(common); op == "Unlock" {
		base, path := c.fieldPath(arg)
		return []lock{{base, key(path)}}
	}
	var out []lock
	if ct := c.contractOf(common); ct != nil {
		for _, h := range ct.Holds {
			if h.Kind == contract.LockReleases && h.Slot.Index < len(common.Args) {
				out = append(out, lock{c.canon(common.Args[h.Slot.Index]), key(h.Path)})
			}
		}
	}
	return out
}

// unlocks reports whether fn releases l itself, directly or by a defer.
func (c *checker) unlocks(fn *ssa.Function, l lock) bool {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if call, ok := instr.(ssa.CallInstruction); ok && slices.Contains(c.released(call.Common()), l) {
				return true
			}
		}
	}
	return false
}

// passClosures records the locks that a closure inherits when it is passed to
// a Scoped parameter of this call and used nowhere else. s holds the locks
// before the call, less any that the callee's lock clauses name, since it may
// release those before calling the closure.
func (c *checker) passClosures(common *ssa.CallCommon, s state) {
	funcs := c.funcsOf(common)
	if funcs == nil {
		return
	}
	named := map[lock]bool{}
	if ct := c.contractOf(common); ct != nil {
		callee := common.StaticCallee()
		keeps := callee != nil && len(callee.Blocks) > 0 && c.neverUnlocks(callee, map[*ssa.Function]bool{})
		for _, h := range ct.Holds {
			if h.Kind == contract.LockHolds && keeps {
				continue
			}
			if h.Slot.Index < len(common.Args) {
				named[c.lockAt(c.canon(common.Args[h.Slot.Index]), h.Path)] = true
			}
		}
	}
	for k, arg := range common.Args {
		// The closure, perhaps converted to a named func type, must have
		// no other use.
		used := func(v ssa.Value) bool {
			refs := v.Referrers() // nil for constants and functions
			return refs != nil && len(*refs) == 1
		}
		only := used(arg)
		for {
			conv, ok := arg.(*ssa.ChangeType)
			if !ok {
				break
			}
			arg = conv.X
			only = only && used(arg)
		}
		mc, ok := arg.(*ssa.MakeClosure)
		if !ok || !only || funcs[k]&contract.Scoped == 0 {
			continue
		}
		held := map[lock]mode{}
		for l, m := range s.must {
			if !named[l] {
				held[l] = m
			}
		}
		c.inheritAt(mc, held)
	}
}

// deferClosure records the locks that a closure deferred here, and used
// nowhere else, starts holding: those held here whose Unlock was deferred
// earlier, since deferred calls run last first.
func (c *checker) deferClosure(common *ssa.CallCommon, s state) {
	mc, ok := common.Value.(*ssa.MakeClosure)
	if !ok || len(common.Args) != 0 || len(*mc.Referrers()) != 1 {
		return
	}
	held := map[lock]mode{}
	for l, m := range s.must {
		if s.deferred[l] {
			held[l] = m
		}
	}
	c.inheritAt(mc, held)
}

// inheritAt records that mc's closure starts holding, and must still hold
// on return, the locks in held that it captures. A closure made at several
// places inherits only what all of them hold.
func (c *checker) inheritAt(mc *ssa.MakeClosure, held map[lock]mode) {
	fn := mc.Fn.(*ssa.Function)
	got := map[lock]mode{}
	for l, m := range held {
		if base, ok := c.captured(mc, l.base); ok {
			cl := lock{base, l.path}
			if _, ok := c.info[cl]; !ok {
				c.info[cl] = c.info[l]
			}
			got[cl] = m
		}
	}
	if old, seen := c.inherit[fn]; seen {
		for l, m := range old { // held at every call that passes it
			if n, ok := got[l]; ok {
				got[l] = min(m, n)
			}
		}
		for l := range got {
			if _, ok := old[l]; !ok {
				delete(got, l)
			}
		}
	}
	c.inherit[fn] = got
}

// neverUnlocks reports whether fn, a function in this package, releases no
// lock directly or through a callee that names a lock in its contract.
func (c *checker) neverUnlocks(fn *ssa.Function, seen map[*ssa.Function]bool) bool {
	if seen[fn] {
		return true
	}
	seen[fn] = true
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			call, ok := instr.(ssa.CallInstruction)
			if !ok {
				continue
			}
			common := call.Common()
			if op, _ := lockOp(common); op == "Unlock" || op == "RUnlock" {
				return false
			}
			if ct := c.contractOf(common); ct != nil && len(ct.Holds) > 0 {
				sub := common.StaticCallee()
				if sub == nil || len(sub.Blocks) == 0 || !c.neverUnlocks(sub, seen) {
					return false
				}
			}
		}
	}
	return true
}

// captured returns the value inside mc's closure that names base, a value of
// its creator, when the closure captures it.
func (c *checker) captured(mc *ssa.MakeClosure, base ssa.Value) (ssa.Value, bool) {
	fn := mc.Fn.(*ssa.Function)
	for j, b := range mc.Bindings {
		fv := fn.FreeVars[j]
		alloc, isAlloc := b.(*ssa.Alloc)
		if !isAlloc {
			if c.canon(b) == base {
				return fv, true
			}
			continue
		}
		if v := ssavars.Frozen(alloc, c.isPred); v == nil || c.canon(v) != base {
			// A variable stored more than once, but never after base was
			// loaded from it or the closure was made, holds base there.
			u, ok := base.(*ssa.UnOp)
			if !ok || u.X != alloc || !ssavars.Settled(alloc, u, c.isPred) || !ssavars.Settled(alloc, mc, c.isPred) {
				continue
			}
		}
		for _, r := range *fv.Referrers() {
			if u, ok := r.(*ssa.UnOp); ok && u.Op == token.MUL {
				return c.canon(u), true
			}
		}
	}
	return nil, false
}

// accesses checks the guarded fields that an instruction reads or writes.
func (c *checker) accesses(instr ssa.Instruction, s state, report reporter) {
	switch i := instr.(type) {
	case *ssa.UnOp:
		if i.Op == token.MUL {
			// Loading a map or slice from a field and writing what it
			// holds writes the field's data, which its lock guards.
			m := read
			if writesThrough(i) {
				m = write
			}
			c.access(instr, element(i.X), m, s, report)
		}
		return
	case *ssa.Store:
		c.access(instr, element(i.Addr), write, s, report)
		if _, ok := i.Val.(*ssa.FieldAddr); ok {
			c.access(instr, i.Val, write, s, report)
		}
		return
	case *ssa.FieldAddr, *ssa.IndexAddr, *ssa.DebugRef:
		return
	}
	if call, ok := instr.(ssa.CallInstruction); ok {
		if op, _ := lockOp(call.Common()); op != "" {
			return
		}
	}
	// Any other use of a field's address, such as passing it to a
	// function, may read or write the field. Passing the address of a
	// struct that holds a guarded field, as in e.cats.assign(), lets the
	// callee reach the field only through that struct's type, whose guard
	// the callee's body is checked against.
	_, isCall := instr.(ssa.CallInstruction)
	for _, op := range instr.Operands(nil) {
		switch a := (*op).(type) {
		case *ssa.FieldAddr:
			c.accessIn(instr, a, write, isCall, s, report)
		case *ssa.IndexAddr:
			c.access(instr, element(a), write, s, report)
		}
	}
}

// element returns the field that holds addr: addr itself, or for an element
// of an array field, such as &t.arr[i], the array field.
func element(addr ssa.Value) ssa.Value {
	for {
		ia, ok := addr.(*ssa.IndexAddr)
		if !ok {
			return addr
		}
		if _, isArray := ia.X.Type().Underlying().(*types.Pointer); !isArray {
			return addr // indexes a slice value, whose load is checked
		}
		addr = ia.X
	}
}

// writesThrough reports whether the map or slice v is written through: a
// map assignment, delete, clear or copy into it, a store to one of its
// elements, or an element address used for anything other than a load. A
// subslice of v counts as v.
func writesThrough(v ssa.Value) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, r := range *refs {
		switch r := r.(type) {
		case *ssa.MapUpdate:
			if r.Map == v {
				return true
			}
		case *ssa.IndexAddr:
			if r.X != v {
				continue
			}
			for _, u := range *r.Referrers() {
				if st, ok := u.(*ssa.Store); ok && st.Addr == r {
					return true
				}
				if ld, ok := u.(*ssa.UnOp); !ok || ld.Op != token.MUL {
					return true // the address goes somewhere else
				}
			}
		case *ssa.Slice, *ssa.ChangeType:
			if writesThrough(r.(ssa.Value)) {
				return true
			}
		case *ssa.Call:
			if b, ok := r.Call.Value.(*ssa.Builtin); ok && len(r.Call.Args) > 0 && r.Call.Args[0] == v {
				switch b.Name() {
				case "delete", "clear", "copy":
					return true
				}
			}
		}
	}
	return false
}

func (c *checker) access(instr ssa.Instruction, addr ssa.Value, m mode, s state, report reporter) {
	c.accessIn(instr, addr, m, false, s, report)
}

// accessIn checks an access to the fields at addr. When enclosing is set, it
// skips guarded fields that lie inside the struct at addr rather than at or
// above it.
func (c *checker) accessIn(instr ssa.Instruction, addr ssa.Value, m mode, enclosing bool, s state, report reporter) {
	base, path := c.fieldPath(addr)
	if alloc, ok := base.(*ssa.Alloc); ok && (!alloc.Heap || c.initializes(alloc, instr)) {
		return // no other goroutine can see it yet
	}
	ts := structs(base, path)
	for k := range len(path) + 1 {
		if k >= len(ts) {
			break
		}
		tc := c.typeContract(ts[k])
		if tc == nil {
			continue
		}
		for _, g := range tc.Guards {
			rest := path[k:]
			if enclosing && len(rest) < len(g.Field) {
				continue
			}
			n := min(len(rest), len(g.Field))
			if !slices.Equal(rest[:n], g.Field[:n]) {
				continue
			}
			l := c.guardLock(base, slices.Concat(path[:k], g.Mu), g.Ptr)
			held := s.must[l]
			field := describe(base, slices.Concat(path[:k], g.Field))
			if held >= m {
				continue
			}
			// x.n++ reads and then writes; report it once.
			if k := fmt.Sprint(instr.Pos(), field); c.accessed[k] {
				continue
			} else {
				c.accessed[k] = true
			}
			switch {
			case held == 0 && m == read:
				report(instr.Pos(), "reads %s without holding %s", field, c.info[l].name)
			case held == 0:
				report(instr.Pos(), "writes %s without holding %s", field, c.info[l].name)
			case held == read && m == write:
				report(instr.Pos(), "writes %s holding only a read lock on %s", field, c.info[l].name)
			}
		}
	}
}

// initializes reports whether instr is a store into a composite literal
// before the literal's address is used for anything else, or the first
// store of a whole value into a local variable, as in x := T{...}, before
// its address is used at all.
func (c *checker) initializes(alloc *ssa.Alloc, instr ssa.Instruction) bool {
	st, ok := instr.(*ssa.Store)
	if !ok || st.Block() != alloc.Block() {
		return false
	}
	if alloc.Comment != "complit" {
		if st.Addr != alloc {
			return false
		}
		for _, i := range alloc.Block().Instrs {
			if i == instr {
				return true
			}
			for _, op := range i.Operands(nil) {
				if *op == ssa.Value(alloc) {
					return false
				}
			}
		}
		return false
	}
	uses := map[ssa.Instruction]bool{}
	for _, r := range *alloc.Referrers() {
		if _, ok := r.(*ssa.FieldAddr); !ok {
			uses[r] = true
		}
	}
	for _, i := range alloc.Block().Instrs {
		if i == instr {
			return true
		}
		if uses[i] {
			return false
		}
	}
	return false
}
