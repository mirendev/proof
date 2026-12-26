// Package fails checks Fails error sets and reports error tests that can
// never be true.
//
// The pass infers, for every function in every package whose last result
// is an error, the kinds of non-nil error it may return: sentinel
// variables, such as io.EOF, and error types, such as *fs.PathError. An
// error from a callee counts as the callee's set, fmt.Errorf's %w and
// errors.Join keep the sets of what they wrap, and fmt.Errorf without %w,
// like errors.New, makes an error that no test can match. An error from a
// call through an interface or func value, a parameter or memory is of
// unknown kind, and so is a set that holds one. Sets are exported as facts.
//
// A function with a Fails clause must return only the kinds it lists. In
// packages that import constrain, errors.Is, errors.As and == tests on an
// error whose set is known are reported when no kind in it can match.
package fails

import (
	"go/constant"
	"go/token"
	"go/types"
	"reflect"
	"slices"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

var Analyzer = &analysis.Analyzer{
	Name:       "fails",
	Doc:        "check Fails error sets and report error tests that can never be true",
	Requires:   []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer},
	FactTypes:  []analysis.Fact{(*Set)(nil), (*Sentinel)(nil)},
	ResultType: reflect.TypeOf((*Result)(nil)),
	Run:        run,
}

// Result is empty; the pass reports through diagnostics and facts.
type Result struct{}

// Set is the fact for a function whose last result is an error: the kinds
// of non-nil error it may return, sorted, and whether it may also return
// one of unknown kind.
type Set struct {
	Unknown bool
	Kinds   []contract.ErrKind
}

func (*Set) AFact() {}

func (s *Set) String() string {
	var names []string
	for _, k := range s.Kinds {
		names = append(names, k.String())
	}
	if s.Unknown {
		names = append(names, "unknown")
	}
	return "fails(" + strings.Join(names, ", ") + ")"
}

func (s *Set) equal(o *Set) bool {
	return s.Unknown == o.Unknown && slices.Equal(s.Kinds, o.Kinds)
}

// Sentinel is the fact for a package-level error variable: the kind its
// value counts as, which is another sentinel when it is initialized to one,
// as os.ErrNotExist is to fs.ErrNotExist.
type Sentinel struct{ Kind contract.ErrKind }

func (*Sentinel) AFact() {}

func (s *Sentinel) String() string { return "sentinel(" + s.Kind.String() + ")" }

// errorString is the kind of what errors.New makes, and of fmt.Errorf
// without %w.
var errorString = contract.ErrKind{Pkg: "errors", Name: "errorString", Ptr: true}

// A source is where a returned error may come from: a kind, or why its kind
// isn't known.
type source struct {
	kind    contract.ErrKind
	unknown string
	via     string // the callee it comes from, if any
	pos     token.Pos
	ret     token.Pos // the return statement that returns it
}

type checker struct {
	pass      *analysis.Pass
	cres      *contract.Result
	sets      map[*types.Func]*Set
	sentinels map[*types.Var]contract.ErrKind
	stores    map[*types.Var][]*ssa.Store // stores to this package's error variables
	inits     map[*ssa.Store]bool         // those made by the package initializer
	closures  map[*ssa.Function][]source  // sets of closures called directly
	budget    int                         // steps left in this walk
	solving   map[*types.Func]bool        // this package's functions with bodies
	report    bool
}

func run(pass *analysis.Pass) (any, error) {
	c := &checker{
		pass:      pass,
		cres:      pass.ResultOf[contract.Analyzer].(*contract.Result),
		sets:      map[*types.Func]*Set{},
		sentinels: map[*types.Var]contract.ErrKind{},
		stores:    map[*types.Var][]*ssa.Store{},
		inits:     map[*ssa.Store]bool{},
		solving:   map[*types.Func]bool{},
	}
	for _, imp := range pass.Pkg.Imports() {
		c.report = c.report || imp.Path() == "miren.dev/proof/constrain"
	}
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	init := ssaRes.Pkg.Func("init")
	var fns, all []*ssa.Function
	srcFuncs := ssaRes.SrcFuncs
	if init != nil && !slices.Contains(srcFuncs, init) {
		srcFuncs = append(srcFuncs[:len(srcFuncs):len(srcFuncs)], init)
	}
	for _, fn := range srcFuncs {
		if fn == nil || len(fn.Blocks) == 0 {
			continue
		}
		all = append(all, fn)
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				st, ok := instr.(*ssa.Store)
				if !ok {
					continue
				}
				if g, ok := st.Addr.(*ssa.Global); ok {
					if v, ok := g.Object().(*types.Var); ok && contract.IsError(v.Type()) {
						c.stores[v] = append(c.stores[v], st)
						c.inits[st] = fn == init
					}
				}
			}
		}
		if obj, ok := fn.Object().(*types.Func); ok && fn.Parent() == nil && obj.Name() != "_" && lastIsError(fn.Signature) {
			fns = append(fns, fn)
			c.solving[obj] = true
		}
	}
	for v := range c.stores {
		c.sentinels[v] = contract.ErrKind{Pkg: v.Pkg().Path(), Name: v.Name(), Var: true}
	}
	for _, name := range ssaRes.Pkg.Members {
		if g, ok := name.(*ssa.Global); ok {
			if v, ok := g.Object().(*types.Var); ok && contract.IsError(v.Type()) {
				if _, ok := c.sentinels[v]; !ok {
					c.sentinels[v] = contract.ErrKind{Pkg: v.Pkg().Path(), Name: v.Name(), Var: true, Wraps: true}
				}
			}
		}
	}

	// Sets grow as callees' and sentinels' do, so solve them before
	// reporting. A package that doesn't settle gets unknown sets.
	settled := false
	for range 10 {
		changed := c.solveSentinels()
		c.closures = map[*ssa.Function][]source{}
		for _, fn := range fns {
			obj := fn.Object().(*types.Func)
			c.budget = walkBudget
			s := toSet(c.returns(fn))
			if d := toSet(c.declared(obj)); d != nil && (c.cres.Contracts[obj].Trusted != "" || !within(s, d)) {
				s = d // the contract, until the body keeps it
			}
			if old := c.sets[obj]; old == nil || !old.equal(s) {
				c.sets[obj], changed = s, true
			}
		}
		if !changed {
			settled = true
			break
		}
	}
	if !settled {
		for obj, s := range c.sets {
			if c.declared(obj) == nil {
				s.Unknown = true
			}
		}
	}
	c.closures = map[*ssa.Function][]source{}

	for _, fn := range fns {
		obj := fn.Object().(*types.Func)
		if k := c.cres.Contracts[obj]; k != nil && k.HasFails && k.Trusted == "" {
			c.checkFails(fn)
		}
	}
	if c.report {
		for _, fn := range all {
			c.checkTests(fn)
		}
	}
	for obj, s := range c.sets {
		pass.ExportObjectFact(obj, s)
	}
	for v, k := range c.sentinels {
		pass.ExportObjectFact(v, &Sentinel{Kind: k})
	}
	return &Result{}, nil
}

func lastIsError(sig *types.Signature) bool {
	n := sig.Results().Len()
	return n > 0 && contract.IsError(sig.Results().At(n-1).Type())
}

// within reports whether every kind in s is one of d's.
func within(s, d *Set) bool {
	if s.Unknown {
		return false
	}
	for _, k := range s.Kinds {
		if !slices.ContainsFunc(d.Kinds, k.Same) {
			return false
		}
	}
	return true
}

func toSet(srcs []source) *Set {
	if srcs == nil {
		return nil
	}
	s := &Set{Kinds: []contract.ErrKind{}}
	for _, src := range srcs {
		if src.unknown != "" {
			s.Unknown = true
		} else {
			s.Kinds = append(s.Kinds, src.kind)
		}
	}
	s.Kinds = contract.SortKinds(s.Kinds)
	return s
}

// declared returns the sources a local function's Fails clause allows, or
// nil without one.
func (c *checker) declared(obj *types.Func) []source {
	k := c.cres.Contracts[obj]
	if k == nil || !k.HasFails {
		return nil
	}
	srcs := []source{}
	for _, kind := range k.Fails {
		srcs = append(srcs, source{kind: c.canon(kind)})
	}
	return srcs
}

// canon resolves a sentinel kind that a Fails clause names to the kind its
// value counts as.
func (c *checker) canon(k contract.ErrKind) contract.ErrKind {
	if !k.Var {
		return k
	}
	pkg := c.pass.Pkg
	if pkg.Path() != k.Pkg {
		pkg = nil
		for _, imp := range c.pass.Pkg.Imports() {
			if imp.Path() == k.Pkg {
				pkg = imp
			}
		}
	}
	if pkg == nil {
		return k
	}
	if v, ok := pkg.Scope().Lookup(k.Name).(*types.Var); ok {
		return c.sentinel(v)
	}
	return k
}

// sentinel returns the kind a package-level error variable's value counts
// as.
func (c *checker) sentinel(v *types.Var) contract.ErrKind {
	if k, ok := c.sentinels[v]; ok {
		return k
	}
	var fact Sentinel
	if v.Pkg() != c.pass.Pkg && c.pass.ImportObjectFact(v, &fact) {
		return fact.Kind
	}
	return contract.ErrKind{Pkg: v.Pkg().Path(), Name: v.Name(), Var: true, Wraps: true}
}

// solveSentinels works out what each of this package's error variables
// counts as from the one store the initializer makes to it: itself, when
// that is a plain errors.New error, the sentinel it copies, or itself with
// Wraps for anything else.
func (c *checker) solveSentinels() bool {
	changed := false
	for v, stores := range c.stores {
		self := contract.ErrKind{Pkg: v.Pkg().Path(), Name: v.Name(), Var: true}
		k := self
		k.Wraps = true
		if len(stores) == 1 && c.inits[stores[0]] {
			c.budget = walkBudget
			srcs := c.eval(stores[0].Val, map[ssa.Value]bool{}, stores[0].Pos())
			switch {
			case len(srcs) == 1 && srcs[0].unknown == "" && srcs[0].kind.Var && !srcs[0].kind.Same(self) && !srcs[0].kind.Wrapped:
				k = srcs[0].kind
			case len(srcs) == 1 && srcs[0].unknown == "" && srcs[0].kind == errorString:
				k = self
			}
		}
		if c.sentinels[v] != k {
			c.sentinels[v], changed = k, true
		}
	}
	return changed
}

// walkBudget bounds the steps of each walk over one function's values.
const walkBudget = 100000

// returns lists the sources of the errors fn returns. The caller sets the
// budget, which a closure's returns share with its caller's.
func (c *checker) returns(fn *ssa.Function) []source {
	srcs := []source{}
	for _, b := range fn.Blocks {
		// The block a recovered panic returns from returns the named
		// results, which only a deferred closure that captures them can
		// set, and the other returns already count those as unknown.
		if b == fn.Recover {
			continue
		}
		if ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok && len(ret.Results) > 0 {
			for _, src := range c.eval(ret.Results[len(ret.Results)-1], map[ssa.Value]bool{}, ret.Pos()) {
				src.ret = ret.Pos()
				srcs = append(srcs, src)
			}
		}
	}
	return srcs
}

func unknown(why string, pos token.Pos) []source {
	return []source{{unknown: why, pos: pos}}
}

// eval lists the sources of the non-nil errors that v may hold. Pos is
// where to report one that has no position of its own.
//
// Seen holds the values on the path to v, so a value reached again around
// a loop adds nothing, while one reached along two paths, say once wrapped
// and once not, counts on both. Each walk has a budget of steps, past which
// an error is of unknown kind.
func (c *checker) eval(v ssa.Value, seen map[ssa.Value]bool, pos token.Pos) []source {
	if seen[v] {
		return nil
	}
	if c.budget--; c.budget < 0 {
		return unknown("an error too far to follow", pos)
	}
	seen[v] = true
	defer delete(seen, v)
	if p := v.Pos(); p.IsValid() {
		pos = p
	}
	switch v := v.(type) {
	case *ssa.Const:
		return nil
	case *ssa.MakeInterface:
		if p := v.X.Pos(); p.IsValid() && !v.Pos().IsValid() {
			pos = p
		}
		if k, ok := contract.KindOfType(v.X.Type()); ok {
			return []source{{kind: k, pos: pos}}
		}
		return unknown("an error of type "+v.X.Type().String()+", which isn't named", pos)
	case *ssa.ChangeInterface:
		return c.eval(v.X, seen, pos)
	case *ssa.Phi:
		var srcs []source
		for _, e := range v.Edges {
			srcs = append(srcs, c.eval(e, seen, pos)...)
		}
		return srcs
	case *ssa.UnOp:
		if v.Op != token.MUL {
			break
		}
		switch x := v.X.(type) {
		case *ssa.Global:
			if obj, ok := x.Object().(*types.Var); ok && contract.IsError(obj.Type()) {
				return []source{{kind: c.sentinel(obj), pos: pos}}
			}
		case *ssa.Alloc:
			return c.local(x, seen, pos)
		}
		return unknown("an error loaded from memory", pos)
	case *ssa.Call:
		return c.call(v.Common(), seen, pos)
	case *ssa.Extract:
		if call, ok := v.Tuple.(*ssa.Call); ok && v.Index == v.Tuple.Type().(*types.Tuple).Len()-1 {
			return c.call(call.Common(), seen, pos)
		}
	case *ssa.Parameter:
		return unknown("the parameter "+v.Name(), pos)
	case *ssa.FreeVar:
		return unknown("the captured variable "+v.Name(), pos)
	}
	return unknown("an error of unknown kind", pos)
}

// local lists the sources of a variable that only this function's stores
// set. A variable a closure captures, such as a named result a deferred
// call may set, is unknown.
func (c *checker) local(alloc *ssa.Alloc, seen map[ssa.Value]bool, pos token.Pos) []source {
	var srcs []source
	for _, r := range *alloc.Referrers() {
		switch r := r.(type) {
		case *ssa.Store:
			if r.Addr == alloc {
				srcs = append(srcs, c.eval(r.Val, seen, pos)...)
				continue
			}
		case *ssa.UnOp, *ssa.DebugRef:
			continue
		}
		return unknown("a variable that a closure or call may set", pos)
	}
	return srcs
}

// call lists the sources of the error a call returns.
func (c *checker) call(common *ssa.CallCommon, seen map[ssa.Value]bool, pos token.Pos) []source {
	if p := common.Pos(); p.IsValid() {
		pos = p
	}
	if common.IsInvoke() {
		return unknown("an error from a call to the interface method "+common.Method.Name(), pos)
	}
	callee := common.StaticCallee()
	if callee == nil {
		return unknown("an error from a call through a func value", pos)
	}
	if callee.Parent() != nil {
		return c.closure(callee, pos)
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return unknown("an error from a call to "+callee.Name(), pos)
	}
	obj = obj.Origin()
	name := obj.FullName()
	switch name {
	case "fmt.Errorf":
		return c.errorf(common, seen, pos)
	case "errors.Join":
		vals, ok := varargs(common.Args[0])
		if !ok {
			return unknown("errors.Join of a slice", pos)
		}
		return c.wrapped(vals, seen, pos)
	}
	var set *Set
	if obj.Pkg() == c.pass.Pkg {
		if !c.solving[obj] {
			return unknown("an error from "+name+", which has no body to follow", pos)
		}
		set = c.sets[obj]
		if set == nil {
			return nil // not solved yet
		}
	} else {
		set = &Set{}
		if !c.pass.ImportObjectFact(obj, set) {
			return unknown("an error from "+name+", whose kinds aren't known", pos)
		}
	}
	var srcs []source
	for _, k := range set.Kinds {
		srcs = append(srcs, source{kind: k, via: name, pos: pos})
	}
	if set.Unknown {
		srcs = append(srcs, source{unknown: "an error from " + name + " of unknown kind", pos: pos})
	}
	return srcs
}

// closure lists the sources of a closure called directly.
func (c *checker) closure(fn *ssa.Function, pos token.Pos) []source {
	srcs, ok := c.closures[fn]
	if !ok {
		c.closures[fn] = nil // a recursive call adds nothing
		srcs = c.returns(fn)
		c.closures[fn] = srcs
	}
	out := make([]source, len(srcs))
	for i, s := range srcs {
		s.pos = pos
		s.via = "a closure"
		out[i] = s
	}
	return out
}

// errorf lists the sources of fmt.Errorf's error: what its %w arguments
// hold, wrapped, or a plain error without one.
func (c *checker) errorf(common *ssa.CallCommon, seen map[ssa.Value]bool, pos token.Pos) []source {
	format, ok := common.Args[0].(*ssa.Const)
	if !ok || format.Value == nil || format.Value.Kind() != constant.String {
		return unknown("fmt.Errorf with a format that isn't constant", pos)
	}
	args, ok := varargs(common.Args[1])
	verbs, okv := wrapVerbs(constant.StringVal(format.Value))
	if !ok || !okv {
		return unknown("fmt.Errorf with arguments it can't follow", pos)
	}
	var wrapped []ssa.Value
	for _, i := range verbs {
		if i < len(args) {
			wrapped = append(wrapped, args[i])
		}
	}
	if len(wrapped) == 0 {
		return []source{{kind: errorString, via: "fmt.Errorf", pos: pos}}
	}
	return c.wrapped(wrapped, seen, pos)
}

// wrapped lists the sources of the errors vals hold, wrapped by another.
func (c *checker) wrapped(vals []ssa.Value, seen map[ssa.Value]bool, pos token.Pos) []source {
	var srcs []source
	for _, v := range vals {
		for _, s := range c.eval(v, seen, pos) {
			s.kind.Wrapped = s.unknown == ""
			s.pos = pos
			srcs = append(srcs, s)
		}
	}
	return srcs
}

// varargs returns the values a variadic call passes in its slice argument.
func varargs(v ssa.Value) ([]ssa.Value, bool) {
	if k, ok := v.(*ssa.Const); ok && k.IsNil() {
		return nil, true
	}
	sl, ok := v.(*ssa.Slice)
	if !ok {
		return nil, false
	}
	alloc, ok := sl.X.(*ssa.Alloc)
	if !ok {
		return nil, false
	}
	n := int(alloc.Type().(*types.Pointer).Elem().(*types.Array).Len())
	vals := make([]ssa.Value, n)
	for _, r := range *alloc.Referrers() {
		ia, ok := r.(*ssa.IndexAddr)
		if !ok {
			continue
		}
		i, ok := ia.Index.(*ssa.Const)
		if !ok {
			return nil, false
		}
		for _, rr := range *ia.Referrers() {
			if st, ok := rr.(*ssa.Store); ok && st.Addr == ia {
				vals[i.Int64()] = st.Val
			}
		}
	}
	if slices.Contains(vals, nil) {
		return nil, false
	}
	return vals, true
}

// wrapVerbs returns the indexes of the arguments that a format's %w verbs
// take, or false for a format with explicit argument indexes.
func wrapVerbs(f string) ([]int, bool) {
	var ws []int
	arg := 0
	for i := 0; i < len(f); i++ {
		if f[i] != '%' {
			continue
		}
		i++
		for i < len(f) && strings.IndexByte("+-# 0", f[i]) >= 0 {
			i++
		}
		for _, part := range []bool{true, false} { // width, then precision
			if !part {
				if i >= len(f) || f[i] != '.' {
					break
				}
				i++
			}
			if i < len(f) && f[i] == '*' {
				arg++
				i++
			}
			for i < len(f) && '0' <= f[i] && f[i] <= '9' {
				i++
			}
		}
		if i >= len(f) {
			break
		}
		switch f[i] {
		case '[':
			return nil, false
		case '%':
			continue
		}
		r, size := utf8.DecodeRuneInString(f[i:])
		if r == 'w' {
			ws = append(ws, arg)
		}
		arg++
		i += size - 1
	}
	return ws, true
}
