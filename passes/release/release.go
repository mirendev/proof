// Package release proves that code releases what it must: values of types
// with a MustRelease rule, and files, database rows, statements,
// transactions and connections, network connections and listeners, and
// errgroup Groups, which must be waited for.
//
// A function that gets such a value, from a call that hands it over or by
// making it, must on every path that returns call a method that releases
// it, defer that call, return the value, or hand it on: store it anywhere,
// send it, start a goroutine with it, capture it in a closure, or pass it
// to a function that releases it on every path. A function that starts a
// goroutine which only uses the value, as a constructor does with go s.run(),
// and then returns the value hands it to its caller. On a path where the call
// that made it returned a non-nil error, or where the value is nil, there
// is nothing to release. A Group that a function declares needs Wait once
// Go or TryGo starts a goroutine on it, and one from errgroup.WithContext
// needs it from the start, since Wait cancels its context.
//
// The pass infers, for every function in every package, which results hand
// the caller a value to release and which parameters it releases, and
// exports them as facts. It reports only in packages that import
// constrain or match -checked, as lock balance does.
package release

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"reflect"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

var Analyzer = &analysis.Analyzer{
	Name:       "release",
	Doc:        "prove that values with a MustRelease rule, files and connections are released",
	Requires:   []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer},
	FactTypes:  []analysis.Fact{(*Owns)(nil)},
	ResultType: reflect.TypeOf((*Result)(nil)),
	Run:        run,
}

// Result is empty; the pass reports through diagnostics and facts.
type Result struct{}

// Owns is the fact for a function that hands its caller a value to release
// at the result indexes in Gives, or that releases on every path the
// parameters in Takes, counting the receiver as 0.
type Owns struct {
	Gives []int
	Takes []int
}

func (*Owns) AFact() {}

func (o *Owns) String() string {
	return fmt.Sprintf("owns(gives=%v takes=%v)", o.Gives, o.Takes)
}

// stdReleases names the methods that release standard library types.
var stdReleases = map[string][]string{
	"*os.File":           {"Close"},
	"*os.Root":           {"Close"},
	"*database/sql.Rows": {"Close"},
	"*database/sql.Tx":   {"Commit", "Rollback"},
	"*database/sql.Stmt": {"Close"},
	"*database/sql.Conn": {"Close"},
	"net.Conn":           {"Close"},
	"net.Listener":       {"Close"},
	"net.PacketConn":     {"Close"},
	"*net.TCPConn":       {"Close"},
	"*net.UDPConn":       {"Close"},
	"*net.UnixConn":      {"Close"},
	"*net.TCPListener":   {"Close"},
	"*net.UnixListener":  {"Close"},
	"*net.IPConn":        {"Close"},
	groupType:            {"Wait"},
}

// groupType is errgroup's Group. Its goroutines must be waited for, and
// Wait also cancels the context that WithContext made. A local Group needs
// Wait only once Go or TryGo starts one.
const groupType = "*golang.org/x/sync/errgroup.Group"

// groupStarts names the methods that start a goroutine on a Group.
var groupStarts = map[string]bool{
	"(*golang.org/x/sync/errgroup.Group).Go":    true,
	"(*golang.org/x/sync/errgroup.Group).TryGo": true,
}

// sealed lists packages whose functions hand over values only as stdGives
// says, rather than as their bodies are inferred to.
var sealed = map[string]bool{"os": true, "database/sql": true, "net": true}

// stdGives lists the standard library functions whose result 0 the caller
// must release. The table is part of the trusted base.
var stdGives = map[string]bool{
	"os.Open":                                true,
	"os.Create":                              true,
	"os.OpenFile":                            true,
	"os.CreateTemp":                          true,
	"os.OpenInRoot":                          true,
	"os.OpenRoot":                            true,
	"(*os.Root).OpenRoot":                    true,
	"(*os.Root).Open":                        true,
	"(*os.Root).Create":                      true,
	"(*os.Root).OpenFile":                    true,
	"(*database/sql.DB).Query":               true,
	"(*database/sql.DB).QueryContext":        true,
	"(*database/sql.DB).Begin":               true,
	"(*database/sql.DB).BeginTx":             true,
	"(*database/sql.DB).Prepare":             true,
	"(*database/sql.DB).PrepareContext":      true,
	"(*database/sql.DB).Conn":                true,
	"(*database/sql.Tx).Query":               true,
	"(*database/sql.Tx).QueryContext":        true,
	"(*database/sql.Tx).Prepare":             true,
	"(*database/sql.Tx).PrepareContext":      true,
	"(*database/sql.Conn).QueryContext":      true,
	"(*database/sql.Conn).BeginTx":           true,
	"(*database/sql.Conn).PrepareContext":    true,
	"(*database/sql.Stmt).Query":             true,
	"(*database/sql.Stmt).QueryContext":      true,
	"net.Dial":                               true,
	"net.DialTimeout":                        true,
	"net.DialTCP":                            true,
	"net.DialUDP":                            true,
	"net.DialUnix":                           true,
	"net.DialIP":                             true,
	"net.Listen":                             true,
	"net.ListenTCP":                          true,
	"net.ListenUDP":                          true,
	"net.ListenUnix":                         true,
	"net.ListenPacket":                       true,
	"(*net.Dialer).Dial":                     true,
	"(*net.Dialer).DialContext":              true,
	"(*net.ListenConfig).Listen":             true,
	"(*net.ListenConfig).ListenPacket":       true,
	"(*net.TCPListener).Accept":              true,
	"(*net.TCPListener).AcceptTCP":           true,
	"(*net.UnixListener).Accept":             true,
	"(*net.UnixListener).AcceptUnix":         true,
	"(net.Listener).Accept":                  true,
	"golang.org/x/sync/errgroup.WithContext": true,
}

type checker struct {
	pass      *analysis.Pass
	ssaPkg    *ssa.Package
	cres      *contract.Result
	gives     map[*ssa.Function][]int // this package's functions and closures
	takes     map[*ssa.Function][]int
	report    bool
	reporting bool // whether this run of analyze reports
}

func run(pass *analysis.Pass) (any, error) {
	if sealed[pass.Pkg.Path()] {
		return &Result{}, nil
	}
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	c := &checker{
		pass:   pass,
		ssaPkg: ssaRes.Pkg,
		cres:   pass.ResultOf[contract.Analyzer].(*contract.Result),
		gives:  map[*ssa.Function][]int{},
		takes:  map[*ssa.Function][]int{},
	}
	c.report = c.cres.Checked
	var fns []*ssa.Function
	for _, fn := range ssaRes.SrcFuncs {
		if obj, ok := fn.Object().(*types.Func); ok && obj.Name() == "_" || len(fn.Blocks) == 0 || c.inBlank(fn) {
			continue
		}
		fns = append(fns, fn)
	}
	// What functions hand over and take grows as callees' facts do, so
	// solve it before reporting.
	for range 10 {
		changed := false
		for _, fn := range fns {
			gives, takes := c.analyze(fn)
			if !slices.Equal(gives, c.gives[fn]) || !slices.Equal(takes, c.takes[fn]) {
				c.gives[fn], c.takes[fn], changed = gives, takes, true
			}
		}
		if !changed {
			break
		}
	}
	if c.report {
		c.reporting = true
		for _, fn := range fns {
			if obj, ok := fn.Object().(*types.Func); ok {
				if k := c.cres.Contracts[obj]; k != nil && k.Trusted != "" {
					continue
				}
			}
			c.analyze(fn)
		}
	}
	for _, fn := range fns {
		obj, ok := fn.Object().(*types.Func)
		if !ok || fn.Parent() != nil {
			continue
		}
		if g, t := c.gives[fn], c.takes[fn]; len(g) > 0 || len(t) > 0 {
			pass.ExportObjectFact(obj, &Owns{Gives: g, Takes: t})
		}
	}
	return &Result{}, nil
}

func (c *checker) inBlank(fn *ssa.Function) bool {
	for f := fn; f != nil; f = f.Parent() {
		if obj, ok := f.Object().(*types.Func); ok && obj.Name() == "_" {
			return true
		}
	}
	return false
}

// resource describes a type whose values must be released.
type resource struct {
	name    string
	methods []string
}

// resourceOf returns the release rule for values of type t, if any.
func (c *checker) resourceOf(t types.Type) *resource {
	name := types.TypeString(t, nil)
	if ms, ok := stdReleases[name]; ok {
		return &resource{name, ms}
	}
	u, ptr := types.Unalias(t), false
	if p, ok := u.(*types.Pointer); ok {
		u, ptr = types.Unalias(p.Elem()), true
	}
	named, ok := u.(*types.Named)
	if !ok {
		return nil
	}
	tc := c.cres.Types[named.Origin().Obj()]
	if tc == nil || tc.Release == nil || tc.Release.Ptr != ptr {
		return nil
	}
	return &resource{name, tc.Release.Methods}
}

// gave returns the results of a call's callee that hand the caller a value
// to release.
func (c *checker) gave(common *ssa.CallCommon) []int {
	var fn *types.Func
	if common.IsInvoke() {
		fn = common.Method
	} else if callee := common.StaticCallee(); callee != nil {
		if orig := callee.Origin(); orig != nil {
			callee = orig
		}
		if callee.Pkg == c.ssaPkg {
			return c.gives[callee]
		}
		fn, _ = callee.Object().(*types.Func)
	}
	if fn == nil {
		return nil
	}
	fn = fn.Origin()
	if stdGives[fn.FullName()] {
		return []int{0}
	}
	if fn.Pkg() == nil || sealed[fn.Pkg().Path()] {
		return nil
	}
	var o Owns
	if c.pass.ImportObjectFact(fn, &o) {
		return o.Gives
	}
	return nil
}

// took returns the parameters, counting the receiver as 0, that a static
// call's callee releases on every path.
func (c *checker) took(common *ssa.CallCommon) []int {
	callee := common.StaticCallee()
	if callee == nil {
		return nil
	}
	if orig := callee.Origin(); orig != nil {
		callee = orig
	}
	if callee.Pkg == c.ssaPkg {
		return c.takes[callee]
	}
	fn, ok := callee.Object().(*types.Func)
	if !ok || fn.Pkg() == nil || sealed[fn.Pkg().Path()] {
		return nil
	}
	var o Owns
	if c.pass.ImportObjectFact(fn.Origin(), &o) {
		return o.Takes
	}
	return nil
}

// An obligation is one value that fn must release.
type obligation struct {
	site ssa.Instruction // where fn gets it; nil for a parameter
	// starts holds, for a local errgroup.Group, the calls that start a
	// goroutine on it, each of which makes it held.
	starts  map[ssa.Instruction]bool
	val     ssa.Value
	err     ssa.Value // the error the same call returned, if any
	res     *resource
	desc    string
	param   int // the parameter it is, or -1
	aliases map[ssa.Value]bool
	cells   map[ssa.Value]bool // local variables that hold it
	errs    map[ssa.Value]bool // values that are err on a path that holds it
}

// analyze checks fn and returns the results it hands over and the
// parameters it releases on every path.
func (c *checker) analyze(fn *ssa.Function) (gives, takes []int) {
	var obs []*obligation
	groups := map[*ssa.Alloc]*obligation{}
	fset := c.pass.Fset
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			switch i := instr.(type) {
			case *ssa.Call:
				c.groupStart(fn, i, groups, &obs)
				given := c.gave(i.Common())
				if len(given) == 0 {
					continue
				}
				callee := "a call"
				if i.Call.IsInvoke() {
					callee = i.Call.Method.FullName()
				} else if s := i.Call.StaticCallee(); s != nil {
					callee = s.String()
					if obj, ok := s.Object().(*types.Func); ok {
						callee = obj.Origin().FullName()
					}
				}
				line := fset.Position(i.Pos()).Line
				results := i.Call.Signature().Results()
				for _, k := range given {
					val, errv := ssa.Value(i), ssa.Value(nil)
					if results.Len() > 1 {
						val, errv = extract(i, k), extract(i, results.Len()-1)
						if errv != nil && !isError(errv.Type()) {
							errv = nil
						}
					}
					if val == nil || k >= results.Len() {
						continue
					}
					if r := c.resourceOf(results.At(k).Type()); r != nil {
						obs = append(obs, &obligation{site: i, val: val, err: errv, res: r, param: -1,
							desc: fmt.Sprintf("the %s from %s on line %d", r.name, callee, line)})
					}
				}
			case *ssa.Alloc:
				if r := c.resourceOf(i.Type()); r != nil && r.name != groupType {
					obs = append(obs, &obligation{site: i, val: i, res: r, param: -1,
						desc: fmt.Sprintf("the %s made on line %d", r.name, fset.Position(i.Pos()).Line)})
				}
			}
		}
	}
	for k, p := range fn.Params {
		r := c.resourceOf(p.Type())
		if r == nil && closer(p.Type()) {
			// A parameter such as an io.Closer takes whatever a caller
			// passes, if the body closes or hands it on.
			r = &resource{types.TypeString(p.Type(), nil), []string{"Close"}}
		}
		if r != nil {
			obs = append(obs, &obligation{val: p, res: r, param: k, desc: p.Name()})
		}
	}
	given := map[int]bool{}
	for _, o := range obs {
		c.aliasesOf(o)
		gv, leaked := c.flow(fn, o, o.param < 0 && c.reporting)
		if o.param >= 0 {
			if !leaked {
				takes = append(takes, o.param)
			}
			continue
		}
		for k := range gv {
			given[k] = true
		}
	}
	for k := range given {
		gives = append(gives, k)
	}
	slices.Sort(gives)
	return gives, takes
}

// groupStart adds a call that starts a goroutine on a Group this function
// declared to that Group's obligation, making one the first time.
func (c *checker) groupStart(fn *ssa.Function, call *ssa.Call, groups map[*ssa.Alloc]*obligation, obs *[]*obligation) {
	callee := call.Call.StaticCallee()
	if callee == nil || len(call.Call.Args) == 0 {
		return
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok || !groupStarts[obj.FullName()] {
		return
	}
	alloc, ok := call.Call.Args[0].(*ssa.Alloc)
	if !ok || alloc.Parent() != fn {
		return // a Group from a call, a parameter or a field
	}
	o := groups[alloc]
	if o == nil {
		o = &obligation{val: alloc, res: c.resourceOf(alloc.Type()), param: -1, starts: map[ssa.Instruction]bool{},
			desc: fmt.Sprintf("the %s made on line %d, which runs goroutines", groupType, c.pass.Fset.Position(alloc.Pos()).Line)}
		groups[alloc] = o
		*obs = append(*obs, o)
	}
	o.starts[call] = true
}

// closer reports whether t is an interface with a Close method.
func closer(t types.Type) bool {
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return false
	}
	for m := range iface.Methods() {
		if m.Name() == "Close" {
			return true
		}
	}
	for i := range iface.NumEmbeddeds() {
		if closer(iface.EmbeddedType(i)) {
			return true
		}
	}
	return false
}

func extract(call *ssa.Call, k int) ssa.Value {
	for _, r := range *call.Referrers() {
		if x, ok := r.(*ssa.Extract); ok && x.Index == k {
			return x
		}
	}
	return nil
}

func isError(t types.Type) bool {
	return types.Identical(t, types.Universe.Lookup("error").Type())
}

// aliasesOf finds the values in fn that are o's value: conversions of it,
// phis that may be it, and loads of local variables that the store of it
// reaches. It finds the values that are its call's error the same way.
func (c *checker) aliasesOf(o *obligation) {
	o.aliases, o.cells, o.errs = map[ssa.Value]bool{}, map[ssa.Value]bool{}, map[ssa.Value]bool{}
	c.closeOver(o.val, o.aliases, o.cells, true)
	if o.err != nil {
		c.closeOver(o.err, o.errs, map[ssa.Value]bool{}, false)
	}
}

// cell returns the variable a store writes: a local one or, for errors, one
// a closure captures. Storing a value to release in a captured variable
// hands it to the enclosing function, so conversions don't follow it.
func cell(st *ssa.Store, conversions bool) ssa.Value {
	switch a := st.Addr.(type) {
	case *ssa.Alloc:
		if a.Parent() == st.Parent() {
			return a
		}
	case *ssa.FreeVar:
		if !conversions {
			return a
		}
	}
	return nil
}

// closeOver adds to set v and the values that are v, and to cells the
// local variables that hold it.
func (c *checker) closeOver(v ssa.Value, set, cells map[ssa.Value]bool, conversions bool) {
	work := []ssa.Value{}
	add := func(v ssa.Value) {
		if !set[v] {
			set[v] = true
			work = append(work, v)
		}
	}
	add(v)
	for len(work) > 0 {
		v := work[len(work)-1]
		work = work[:len(work)-1]
		if v.Referrers() == nil {
			continue
		}
		for _, r := range *v.Referrers() {
			switch r := r.(type) {
			case *ssa.Phi:
				add(r)
			case *ssa.ChangeType, *ssa.MakeInterface, *ssa.ChangeInterface:
				if conversions {
					add(r.(ssa.Value))
				}
			case *ssa.TypeAssert:
				if conversions && !r.CommaOk {
					add(r)
				}
			case *ssa.Store:
				a := cell(r, conversions)
				if a == nil || r.Val != v {
					continue
				}
				if al, ok := a.(*ssa.Alloc); ok && c.isResourceAlloc(al) {
					continue
				}
				cells[a] = true
				for _, rr := range *a.Referrers() {
					if u, ok := rr.(*ssa.UnOp); ok && u.Op == token.MUL && u.Parent() == r.Parent() && reaches(r, u, a) {
						add(u)
					}
				}
			}
		}
	}
}

// reaches reports whether control flow can reach load from store without
// passing through another store to the same local variable a.
func reaches(store *ssa.Store, load *ssa.UnOp, a ssa.Value) bool {
	b := store.Block()
	i := slices.Index(b.Instrs, ssa.Instruction(store))
	for j := i + 1; j < len(b.Instrs); j++ {
		if b.Instrs[j] == load {
			return true
		}
		if st, ok := b.Instrs[j].(*ssa.Store); ok && st.Addr == a {
			return false
		}
	}
	work := append([]*ssa.BasicBlock(nil), b.Succs...)
	seen := map[*ssa.BasicBlock]bool{}
	for len(work) > 0 {
		cur := work[0]
		work = work[1:]
		if seen[cur] {
			continue
		}
		seen[cur] = true
		killed := false
		for _, instr := range cur.Instrs {
			if instr == load {
				return true
			}
			if st, ok := instr.(*ssa.Store); ok && st.Addr == a {
				killed = true
				break
			}
		}
		if !killed {
			work = append(work, cur.Succs...)
		}
	}
	return false
}

func (c *checker) isResourceAlloc(a *ssa.Alloc) bool { return c.resourceOf(a.Type()) != nil }

// state is what one path knows about an obligation.
type state struct {
	held     bool // on some path that reaches here
	deferred bool // a deferred release covers every path that holds it
	lent     bool // on some path, a goroutine that doesn't release it has it
	gone     bool // on some path, it was released or handed on for good
}

func meet(a, b state) state {
	held := a.held || b.held
	deferred := (a.deferred || !a.held) && (b.deferred || !b.held)
	// Only a Group is deferred before it is held, and stays so only when
	// every path deferred it.
	return state{held, deferred && (held || a.deferred && b.deferred), a.lent || b.lent, a.gone || b.gone}
}

type event uint8

const (
	noEvent event = iota
	released
	deferredRelease
	lent // a goroutine that doesn't release it has it
)

// flow runs o through fn's blocks, reporting leaks when report is set, and
// returns the results that hand o over and whether some return leaks it.
func (c *checker) flow(fn *ssa.Function, o *obligation, report bool) (map[int]bool, bool) {
	in := map[*ssa.BasicBlock]state{}
	if o.param >= 0 {
		in[fn.Blocks[0]] = state{held: true}
	}
	gives := map[int]bool{}
	leaked := false
	reported := map[token.Pos]bool{}
	work := []*ssa.BasicBlock{fn.Blocks[0]}
	queued := map[*ssa.BasicBlock]bool{fn.Blocks[0]: true}
	visited := map[*ssa.BasicBlock]bool{}
	for len(work) > 0 {
		b := work[0]
		work = work[1:]
		queued[b] = false
		visited[b] = true
		s := in[b]
		for _, instr := range b.Instrs {
			if o.starts[instr] {
				// Another goroutine on the same Group needs no new Wait,
				// and a Wait deferred earlier covers it.
				s.held = true
				continue
			}
			if instr == o.site {
				if s.held && !s.deferred && report && !reported[instr.Pos()] {
					reported[instr.Pos()] = true
					c.pass.Reportf(c.pos(instr, fn), "Release: gets another %s here before releasing the last one; call %s", o.res.name, methodsText(o.res))
				}
				s = state{held: true}
				continue
			}
			if ret, ok := instr.(*ssa.Return); ok {
				for k, v := range ret.Results {
					if o.aliases[v] && (s.held || s.lent && !s.gone) {
						gives[k] = true
						s.held = false
					}
				}
				if s.held && !s.deferred {
					leaked = true
					if report && !reported[ret.Pos()] {
						// One fix per value, on its first leak.
						var fixes []analysis.SuggestedFix
						if len(reported) == 0 {
							fixes = c.deferFix(o)
						}
						reported[ret.Pos()] = true
						c.pass.Report(analysis.Diagnostic{
							Pos:            c.pos(ret, fn),
							Message:        fmt.Sprintf("Release: returns without releasing %s; call %s, or defer it", o.desc, methodsText(o.res)),
							SuggestedFixes: fixes,
						})
					}
				}
				continue
			}
			switch c.event(instr, o) {
			case released:
				s = state{deferred: s.deferred && o.starts != nil, gone: s.gone || s.held || s.lent}
			case deferredRelease:
				// A deferred Wait covers the goroutines a Group starts
				// later too.
				if s.held || o.starts != nil {
					s.deferred = true
				}
				s.lent = false
			case lent:
				s = state{lent: s.lent || s.held && !s.deferred, gone: s.gone}
			}
		}
		for k, succ := range b.Succs {
			t := c.edge(b, k, o, s)
			old, seen := in[succ]
			if seen {
				t = meet(old, t)
			}
			if seen && t == old && visited[succ] {
				continue
			}
			in[succ] = t
			if !queued[succ] {
				queued[succ] = true
				work = append(work, succ)
			}
		}
	}
	return gives, leaked
}

// edge returns the state along the k'th edge out of b: a branch on the
// call's error being non-nil, or on the value being nil, has nothing to
// release.
func (c *checker) edge(b *ssa.BasicBlock, k int, o *obligation, s state) state {
	ifs, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	if !ok {
		return s
	}
	if k == 0 {
		if call, ok := ifs.Cond.(*ssa.Call); ok && errorCheck(call.Common(), o) {
			return state{}
		}
	}
	cmp, ok := ifs.Cond.(*ssa.BinOp)
	if !ok || cmp.Op != token.EQL && cmp.Op != token.NEQ {
		return s
	}
	if selectSendEdge(cmp, k, o) {
		return state{}
	}
	x, y := cmp.X, cmp.Y
	if isNil(x) {
		x, y = y, x
	}
	if !isNil(y) {
		return s
	}
	// nonNil is the edge on which x != nil.
	nonNil := 0
	if cmp.Op == token.EQL {
		nonNil = 1
	}
	switch {
	case o.errs[x] && k == nonNil:
		return state{}
	case o.aliases[x] && k != nonNil:
		return state{}
	}
	return s
}

// errorCheck reports whether a call returning true proves o's call error is
// non-nil, as in errors.Is(err, os.ErrExist) or os.IsNotExist(err).
func errorCheck(common *ssa.CallCommon, o *obligation) bool {
	callee := common.StaticCallee()
	if callee == nil || len(common.Args) == 0 || !o.errs[common.Args[0]] {
		return false
	}
	fn, ok := callee.Object().(*types.Func)
	if !ok {
		return false
	}
	switch fn.FullName() {
	case "errors.Is":
		return len(common.Args) == 2 && !isNil(common.Args[1])
	case "errors.As", "os.IsExist", "os.IsNotExist", "os.IsPermission", "os.IsTimeout":
		return true
	}
	return false
}

func isNil(v ssa.Value) bool {
	k, ok := v.(*ssa.Const)
	return ok && k.Value == nil
}

// selectSendEdge reports whether taking edge k out of a branch on cmp means a
// select statement chose a send state that sent o.
func selectSendEdge(cmp *ssa.BinOp, k int, o *obligation) bool {
	match := 0
	if cmp.Op == token.NEQ {
		match = 1
	}
	if k != match {
		return false
	}
	x, y := cmp.X, cmp.Y
	if _, ok := x.(*ssa.Const); ok {
		x, y = y, x
	}
	ext, ok := x.(*ssa.Extract)
	if !ok || ext.Index != 0 {
		return false
	}
	sel, ok := ext.Tuple.(*ssa.Select)
	if !ok {
		return false
	}
	c, ok := y.(*ssa.Const)
	if !ok || c.Value == nil {
		return false
	}
	idx := int(c.Int64())
	if idx < 0 || idx >= len(sel.States) {
		return false
	}
	st := sel.States[idx]
	return st.Dir == types.SendOnly && o.aliases[st.Send]
}

// event reports what an instruction does with o.
func (c *checker) event(instr ssa.Instruction, o *obligation) event {
	switch i := instr.(type) {
	case *ssa.Call:
		if c.releases(i.Common(), o) {
			return released
		}
		if i.Call.StaticCallee() == nil {
			// A call through a func value or interface may keep it.
			for _, a := range i.Call.Args {
				if o.aliases[a] {
					return released
				}
			}
		}
		if b, ok := i.Call.Value.(*ssa.Builtin); ok && b.Name() == "append" {
			for _, a := range i.Call.Args[1:] {
				if o.aliases[a] {
					return released
				}
			}
		}
	case *ssa.Defer:
		if c.releases(i.Common(), o) {
			return deferredRelease
		}
		if mc, ok := i.Call.Value.(*ssa.MakeClosure); ok && c.closureReleases(mc, o) {
			return deferredRelease
		}
	case *ssa.Go:
		if c.captures(i.Common(), o) {
			if o.starts == nil && !c.goReleases(i.Common(), o) {
				return lent
			}
			return released // the goroutine has it now
		}
	case *ssa.Store:
		if o.aliases[i.Val] && !o.cells[i.Addr] {
			return released // stored where someone else may release it
		}
	case *ssa.Send:
		if o.aliases[i.X] {
			return released
		}
	case *ssa.MapUpdate:
		if o.aliases[i.Value] || o.aliases[i.Key] {
			return released
		}
	case *ssa.MakeClosure:
		// A closure that captures it may release it. One that is only
		// deferred, or only started as a goroutine, is judged by its body,
		// at the defer or go statement.
		if c.startedOnly(i) {
			return noEvent
		}
		for _, b := range i.Bindings {
			if o.aliases[b] || o.cells[b] {
				return released
			}
		}
	}
	return noEvent
}

// startedOnly reports whether a closure's only use is a defer or go statement
// that calls it.
func (c *checker) startedOnly(mc *ssa.MakeClosure) bool {
	refs := *mc.Referrers()
	if len(refs) != 1 {
		return false
	}
	switch r := refs[0].(type) {
	case *ssa.Defer:
		return r.Call.Value == mc
	case *ssa.Go:
		return r.Call.Value == mc
	}
	return false
}

// releases reports whether a call releases o: a release method called on
// it, or a function that takes it.
func (c *checker) releases(common *ssa.CallCommon, o *obligation) bool {
	if common.IsInvoke() {
		return o.aliases[common.Value] && slices.Contains(o.res.methods, common.Method.Name())
	}
	callee := common.StaticCallee()
	if callee == nil {
		return false
	}
	if fn, ok := callee.Object().(*types.Func); ok && fn.Signature().Recv() != nil && len(common.Args) > 0 && o.aliases[promotedFrom(common.Args[0])] && slices.Contains(o.res.methods, fn.Name()) {
		return true
	}
	for _, k := range c.took(common) {
		if k < len(common.Args) && o.aliases[common.Args[k]] {
			return true
		}
	}
	return false
}

// promotedFrom returns the value a method receiver was selected from
// through embedded fields. A method promoted from an embedded field, such
// as (*net.TCPConn).Close from net.conn, is called on &c.conn, and
// releases c.
func promotedFrom(v ssa.Value) ssa.Value {
	for {
		switch x := v.(type) {
		case *ssa.FieldAddr:
			if !embedded(x.X.Type(), x.Field) {
				return v
			}
			v = x.X
		case *ssa.Field:
			if !embedded(x.X.Type(), x.Field) {
				return v
			}
			v = x.X
		case *ssa.UnOp:
			// A pointer field: (*T).M on *c.T loads it first.
			fa, ok := x.X.(*ssa.FieldAddr)
			if x.Op != token.MUL || !ok || !embedded(fa.X.Type(), fa.Field) {
				return v
			}
			v = fa.X
		default:
			return v
		}
	}
}

// embedded reports whether field i of t, or of what t points to, is embedded.
func embedded(t types.Type, i int) bool {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	st, ok := t.Underlying().(*types.Struct)
	return ok && i < st.NumFields() && st.Field(i).Embedded()
}

// captures reports whether a go statement hands o to the goroutine.
func (c *checker) captures(common *ssa.CallCommon, o *obligation) bool {
	for _, a := range common.Args {
		if o.aliases[a] {
			return true
		}
	}
	if mc, ok := common.Value.(*ssa.MakeClosure); ok {
		for _, b := range mc.Bindings {
			if o.aliases[b] || o.cells[b] {
				return true
			}
		}
	}
	return o.aliases[common.Value]
}

// An input is a parameter of a function, counting the receiver as 0, or a
// variable it captures, counted after the parameters.
type input struct {
	fn *ssa.Function
	k  int
}

// inputs returns the inputs through which a static call gives its callee o.
func inputs(common *ssa.CallCommon, callee *ssa.Function, o *obligation) []input {
	var in []input
	for k, a := range common.Args {
		if o.aliases[a] || k == 0 && callee.Signature.Recv() != nil && o.aliases[promotedFrom(a)] {
			in = append(in, input{callee, k})
		}
	}
	if mc, ok := common.Value.(*ssa.MakeClosure); ok {
		for k, b := range mc.Bindings {
			if o.aliases[b] || o.cells[b] {
				in = append(in, input{callee, len(callee.Params) + k})
			}
		}
	}
	return in
}

// body returns a static call's callee if this package has its body.
func (c *checker) body(common *ssa.CallCommon) *ssa.Function {
	callee := common.StaticCallee()
	if callee == nil {
		return nil
	}
	if orig := callee.Origin(); orig != nil {
		callee = orig
	}
	if callee.Pkg != c.ssaPkg || len(callee.Blocks) == 0 {
		return nil
	}
	return callee
}

// goReleases reports whether the goroutine that a go statement starts may
// release o or hand it on, on any path. A goroutine whose body isn't in this
// package may.
func (c *checker) goReleases(common *ssa.CallCommon, o *obligation) bool {
	callee := c.body(common)
	if callee == nil || c.releases(common, o) {
		return true
	}
	seen := map[input]bool{}
	for _, in := range inputs(common, callee, o) {
		if c.mayRelease(in, o.res, seen) {
			return true
		}
	}
	return false
}

// mayRelease reports whether a function may release the value it gets as in,
// or hand it on. Unlike Takes, which needs a release on every path, one
// possible release is enough: then who must release the value isn't clear.
func (c *checker) mayRelease(in input, res *resource, seen map[input]bool) bool {
	if seen[in] {
		return false // judged where it was first seen
	}
	seen[in] = true
	o := &obligation{res: res, aliases: map[ssa.Value]bool{}, cells: map[ssa.Value]bool{}}
	if k := in.k - len(in.fn.Params); k < 0 {
		c.closeOver(in.fn.Params[in.k], o.aliases, o.cells, true)
	} else {
		fv := in.fn.FreeVars[k]
		if c.resourceOf(fv.Type()) != nil {
			c.closeOver(fv, o.aliases, o.cells, true)
		} else {
			// The closure captures the variable that holds the value.
			o.cells[fv] = true
			for _, r := range *fv.Referrers() {
				switch r := r.(type) {
				case *ssa.UnOp:
					c.closeOver(r, o.aliases, o.cells, true)
				case *ssa.Store:
					return true // it may hold another value now
				}
			}
		}
	}
	for _, b := range in.fn.Blocks {
		for _, instr := range b.Instrs {
			if g, ok := instr.(*ssa.Go); ok {
				if c.captures(g.Common(), o) {
					return true
				}
				continue
			}
			if c.event(instr, o) != noEvent {
				return true
			}
			switch i := instr.(type) {
			case *ssa.Select:
				for _, st := range i.States {
					if o.aliases[st.Send] {
						return true
					}
				}
			case *ssa.TypeAssert:
				if i.CommaOk && o.aliases[i.X] {
					return true // what it gives isn't followed
				}
			}
			call, ok := instr.(ssa.CallInstruction)
			if !ok {
				continue
			}
			if slices.ContainsFunc(call.Common().Args, func(a ssa.Value) bool { return o.cells[a] }) {
				return true // the callee gets the variable that holds it
			}
			if callee := c.body(call.Common()); callee != nil {
				for _, in := range inputs(call.Common(), callee, o) {
					if c.mayRelease(in, res, seen) {
						return true
					}
				}
			} else if c.passes(call.Common(), o) {
				return true
			}
		}
	}
	return false
}

// passes reports whether a call passes o to a function whose body isn't in
// this package, or calls such a method on it, which may release it. The
// release table says which methods of the standard library's types do.
func (c *checker) passes(common *ssa.CallCommon, o *obligation) bool {
	if _, ok := common.Value.(*ssa.Builtin); ok {
		return false
	}
	known := func(fn *types.Func) bool { return fn != nil && fn.Pkg() != nil && sealed[fn.Pkg().Path()] }
	args := common.Args
	if common.IsInvoke() {
		if o.aliases[common.Value] && !known(common.Method) {
			return true
		}
	} else if callee := common.StaticCallee(); callee != nil && callee.Signature.Recv() != nil && len(args) > 0 {
		if fn, _ := callee.Object().(*types.Func); o.aliases[promotedFrom(args[0])] && !known(fn) {
			return true
		}
		args = args[1:]
	}
	return slices.ContainsFunc(args, func(a ssa.Value) bool { return o.aliases[a] })
}

// closureReleases reports whether a deferred closure releases o, which it
// captures, as in defer func() { f.Close() }().
func (c *checker) closureReleases(mc *ssa.MakeClosure, o *obligation) bool {
	fn := mc.Fn.(*ssa.Function)
	inner := map[ssa.Value]bool{}
	for k, b := range mc.Bindings {
		if o.aliases[b] {
			inner[fn.FreeVars[k]] = true
		}
		if o.cells[b] {
			for _, r := range *fn.FreeVars[k].Referrers() {
				if u, ok := r.(*ssa.UnOp); ok && u.Op == token.MUL {
					inner[u] = true
				}
			}
		}
	}
	if len(inner) == 0 {
		return false
	}
	sub := &obligation{val: o.val, res: o.res, aliases: map[ssa.Value]bool{}, cells: map[ssa.Value]bool{}}
	for v := range inner {
		sub.aliases[v] = true
		for _, r := range *v.Referrers() {
			switch r := r.(type) {
			case *ssa.ChangeType, *ssa.MakeInterface, *ssa.ChangeInterface:
				sub.aliases[r.(ssa.Value)] = true
			}
		}
	}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if call, ok := instr.(*ssa.Call); ok && c.releases(call.Common(), sub) {
				return true
			}
		}
	}
	return false
}

func methodsText(r *resource) string {
	return strings.Join(r.methods, " or ")
}

// localUses reports whether v is only compared or used as a method receiver,
// possibly in a helper. A defer runs on every return, not just the one we
// report. Another path may hand the value back, and even a call that doesn't
// close it may keep it, as log.New does with its writer.
func localUses(v ssa.Value, seen map[ssa.Value]bool) bool {
	if seen[v] {
		return true
	}
	seen[v] = true
	for _, r := range *v.Referrers() {
		switch r := r.(type) {
		case *ssa.BinOp:
		case *ssa.Phi, *ssa.ChangeType, *ssa.MakeInterface, *ssa.ChangeInterface:
			if !localUses(r.(ssa.Value), seen) {
				return false
			}
		case *ssa.Go:
			return false
		case ssa.CallInstruction:
			call := r.Common()
			fn := call.StaticCallee()
			for i, arg := range call.Args {
				if arg != v {
					continue
				}
				if fn != nil && len(fn.Blocks) != 0 {
					if !localUses(fn.Params[i], seen) {
						return false
					}
				} else if i != 0 || call.IsInvoke() || call.Signature().Recv() == nil {
					return false // an argument to a call we can't see into
				}
			}
		default:
			return false
		}
	}
	return true
}

// deferFix suggests deferring Close right after o is made: after the
// if err != nil { return ... } that follows the call, after the call when it
// returns no error, or first in the body of if x, err := f(); err == nil.
// It suggests one only for standard library values whose release is Close,
// which a second Close leaves alone, so the fix is safe where the code also
// closes it on some paths. It suggests none inside a loop, where a defer
// would hold every value until the function returns.
func (c *checker) deferFix(o *obligation) []analysis.SuggestedFix {
	if o.site == nil || !slices.Equal(stdReleases[o.res.name], []string{"Close"}) {
		return nil
	}
	// Conn.Close can wait for the caller to finish with a result, such
	// as a Row whose Scan hasn't run yet.
	if o.res.name == "*database/sql.Conn" || !localUses(o.val, map[ssa.Value]bool{}) {
		return nil
	}
	idx := 0
	if e, ok := o.val.(*ssa.Extract); ok {
		idx = e.Index
	}
	pos := o.site.Pos()
	var file *ast.File
	for _, f := range c.pass.Files {
		if f.FileStart <= pos && pos < f.FileEnd {
			file = f
		}
	}
	if file == nil || !pos.IsValid() {
		return nil
	}
	path, _ := astutil.PathEnclosingInterval(file, pos, pos)
	var assign *ast.AssignStmt
	var parent ast.Node
scan:
	for i, n := range path {
		switch n := n.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			return nil
		case *ast.FuncDecl, *ast.FuncLit:
			break scan
		case *ast.AssignStmt:
			if assign == nil && i+1 < len(path) {
				assign, parent = n, path[i+1]
			}
		}
	}
	if assign == nil || len(assign.Rhs) != 1 || idx >= len(assign.Lhs) || ast.Unparen(assign.Rhs[0]).Pos() > pos || pos >= assign.Rhs[0].End() {
		return nil
	}
	name, ok := assign.Lhs[idx].(*ast.Ident)
	if !ok || name.Name == "_" {
		return nil
	}
	errName := ""
	for i, l := range assign.Lhs {
		if id, ok := l.(*ast.Ident); ok && i != idx && c.pass.TypesInfo.TypeOf(l) != nil && types.Identical(c.pass.TypesInfo.TypeOf(l), types.Universe.Lookup("error").Type()) {
			errName = id.Name
		}
	}
	text := "defer " + name.Name + ".Close()"
	indent := func(n ast.Node) string {
		return strings.Repeat("\t", c.pass.Fset.Position(n.Pos()).Column-1)
	}
	isErrTest := func(e ast.Expr, op token.Token) bool {
		b, ok := ast.Unparen(e).(*ast.BinaryExpr)
		if !ok || b.Op != op {
			return false
		}
		x, ok1 := b.X.(*ast.Ident)
		y, ok2 := b.Y.(*ast.Ident)
		return ok1 && ok2 && x.Name == errName && y.Name == "nil"
	}
	fix := func(at token.Pos, newText string) []analysis.SuggestedFix {
		return []analysis.SuggestedFix{{
			Message:   "Defer " + name.Name + ".Close()",
			TextEdits: []analysis.TextEdit{{Pos: at, End: at, NewText: []byte(newText)}},
		}}
	}
	if ifs, ok := parent.(*ast.IfStmt); ok && ifs.Init == assign {
		if errName == "" || !isErrTest(ifs.Cond, token.EQL) || len(ifs.Body.List) == 0 {
			return nil
		}
		return fix(ifs.Body.Lbrace+1, "\n"+indent(ifs.Body.List[0])+text)
	}
	block, ok := parent.(*ast.BlockStmt)
	if !ok {
		return nil
	}
	i := slices.Index(block.List, ast.Stmt(assign))
	if i < 0 {
		return nil
	}
	after := ast.Stmt(assign)
	if errName != "" {
		if i+1 >= len(block.List) {
			return nil
		}
		ifs, ok := block.List[i+1].(*ast.IfStmt)
		if !ok || ifs.Init != nil || ifs.Else != nil || !isErrTest(ifs.Cond, token.NEQ) || len(ifs.Body.List) == 0 {
			return nil
		}
		if _, ret := ifs.Body.List[len(ifs.Body.List)-1].(*ast.ReturnStmt); !ret {
			return nil
		}
		after = ifs
	}
	return fix(after.End(), "\n"+indent(assign)+text)
}

// pos finds a position for an instruction, falling back to fn's.
func (c *checker) pos(instr ssa.Instruction, fn *ssa.Function) token.Pos {
	if p := instr.Pos(); p.IsValid() {
		return p
	}
	if call, ok := instr.(ssa.CallInstruction); ok {
		if p := contract.CallPos(call); p.IsValid() {
			return p
		}
	}
	if fn.Syntax() != nil {
		return fn.Syntax().End() - 1
	}
	return fn.Pos()
}
