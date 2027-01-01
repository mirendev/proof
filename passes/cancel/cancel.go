// Package cancel proves Cancelable contracts: that a function stops waiting
// once its context ends. It infers, for every function in every package,
// whether it can wait, and if so whether only until a context parameter
// ends, and exports that as a fact.
//
// A wait is a channel send or receive, a select without default, a
// sync.WaitGroup or sync.Cond wait, time.Sleep, or a call or goroutine that
// waits. A receive, or a select case, on the Done channel of the context or
// of one derived from it with context.WithCancel and the like waits only
// until it ends, and one on a timer such as time.After ends by itself.
// Mutexes don't count, and calls through interfaces and func values are
// taken not to wait. A table covers standard library functions whose waits
// end in the runtime or the system, or that honor their context in ways
// the pass can't follow, such as (*net.Dialer).DialContext and
// (*net/http.Client).Do on a request from http.NewRequestWithContext.
package cancel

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
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

var Analyzer = &analysis.Analyzer{
	Name:       "cancel",
	Doc:        "prove that Cancelable functions stop waiting once their context ends",
	Requires:   []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer},
	FactTypes:  []analysis.Fact{(*Waits)(nil)},
	ResultType: reflect.TypeOf((*Result)(nil)),
	Run:        run,
}

// Result is empty; the pass reports through diagnostics and facts.
type Result struct{}

// Waits is the fact for a function that can wait, or that returns a derived
// context. With Forever it can wait after every context ends, because of
// Why; otherwise, with Ctx >= 0, it waits only until its parameter Ctx,
// counting the receiver as 0, ends.
//
// Derives is 1 plus the parameter whose context the function's first
// context.Context result is always derived from, as for a helper that
// wraps context.WithTimeout, or 0.
type Waits struct {
	Ctx     int
	Forever bool
	Why     string
	Derives int
}

func (*Waits) AFact() {}

func (w *Waits) String() string {
	var parts []string
	switch {
	case w.Forever:
		parts = append(parts, "forever: "+w.Why)
	case w.Ctx >= 0:
		parts = append(parts, fmt.Sprintf("until param %d ends", w.Ctx))
	}
	if w.Derives > 0 {
		parts = append(parts, fmt.Sprintf("derives from param %d", w.Derives-1))
	}
	return "waits(" + strings.Join(parts, ", ") + ")"
}

// known gives standard library functions whose waits the pass can't follow
// to the end, or follows too pessimistically. Each waits until the context
// at its parameter index ends, counting the receiver as 0, or with
// doesntWait or waitsForever. A prefix ending in "." covers every method of
// a type. The table is part of the trusted base.
var known = map[string]int{
	"time.Sleep":                   waitsForever,
	"(*sync.WaitGroup).Wait":       waitsForever,
	"(*sync.Cond).Wait":            waitsForever,
	"(*os.Process).Wait":           waitsForever,
	"(*os/exec.Cmd).Start":         doesntWait,
	"(*net.conn).Read":             waitsForever,
	"(*net.conn).Write":            waitsForever,
	"(*net.TCPListener).Accept":    waitsForever,
	"(*net.TCPListener).AcceptTCP": waitsForever,
	"(*net.UnixListener).Accept":   waitsForever,

	"(*net.Dialer).DialContext":        1,
	"(*net.Resolver).":                 1,
	"(*net.ListenConfig).Listen":       1,
	"(*net.ListenConfig).ListenPacket": 1,
	"(*net/http.Client).Do":            1, // the request carries the context
	"(*net/http.Server).Shutdown":      1,

	"(*database/sql.DB).BeginTx":           1,
	"(*database/sql.DB).Conn":              1,
	"(*database/sql.DB).ExecContext":       1,
	"(*database/sql.DB).PingContext":       1,
	"(*database/sql.DB).PrepareContext":    1,
	"(*database/sql.DB).QueryContext":      1,
	"(*database/sql.DB).QueryRowContext":   1,
	"(*database/sql.Tx).ExecContext":       1,
	"(*database/sql.Tx).PrepareContext":    1,
	"(*database/sql.Tx).QueryContext":      1,
	"(*database/sql.Tx).QueryRowContext":   1,
	"(*database/sql.Tx).StmtContext":       1,
	"(*database/sql.Conn).":                1,
	"(*database/sql.Stmt).ExecContext":     1,
	"(*database/sql.Stmt).QueryContext":    1,
	"(*database/sql.Stmt).QueryRowContext": 1,
	"(*database/sql.Conn).Close":           doesntWait,
	"(*database/sql.Conn).Raw":             doesntWait,
	"(*database/sql.Rows).":                doesntWait,
	"(*database/sql.Row).":                 doesntWait,
	"(*database/sql.Tx).Commit":            doesntWait,
	"(*database/sql.Tx).Rollback":          doesntWait,
}

const (
	doesntWait   = -1
	waitsForever = -2
)

// cmdWaits lists the methods of *os/exec.Cmd that wait for its process. A
// Cmd from exec.CommandContext kills the process when its context ends, but
// Wait then still waits for the process to exit and for its output pipes to
// close, which a grandchild that inherited them can hold open forever. A
// positive WaitDelay bounds both. So a call waits only until the context
// ends when the Cmd carries it and the function set WaitDelay to a positive
// constant before the call; otherwise it can wait forever. The table is
// part of the trusted base.
var cmdWaits = map[string]bool{
	"(*os/exec.Cmd).Run":            true,
	"(*os/exec.Cmd).Wait":           true,
	"(*os/exec.Cmd).Output":         true,
	"(*os/exec.Cmd).CombinedOutput": true,
}

// waitDelaySet reports whether every store to cmd.WaitDelay in its function
// stores a positive constant, and one of them comes before call on every
// path to it.
func waitDelaySet(cmd ssa.Value, call ssa.CallInstruction) bool {
	set := false
	for _, r := range *cmd.Referrers() {
		fa, ok := r.(*ssa.FieldAddr)
		if !ok || fa.X.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Struct).Field(fa.Field).Name() != "WaitDelay" {
			continue
		}
		for _, u := range *fa.Referrers() {
			st, ok := u.(*ssa.Store)
			if !ok || st.Addr != fa {
				continue
			}
			c, ok := st.Val.(*ssa.Const)
			if !ok || c.Value == nil || c.Int64() <= 0 {
				return false
			}
			set = set || before(st, call)
		}
	}
	return set
}

// before reports whether a runs before b on every path to b, in the same
// function.
func before(a, b ssa.Instruction) bool {
	if a.Parent() != b.Parent() {
		return false
	}
	if a.Block() != b.Block() {
		return a.Block().Dominates(b.Block())
	}
	for _, instr := range a.Block().Instrs {
		switch instr {
		case a:
			return true
		case b:
			return false
		}
	}
	return false
}

// knownWait returns fn's table entry, if it has one.
func knownWait(fn *types.Func) (int, bool) {
	name := fn.FullName()
	if k, ok := known[name]; ok {
		return k, true
	}
	if i := strings.Index(name, ")."); i > 0 {
		k, ok := known[name[:i+2]]
		return k, ok
	}
	return 0, false
}

// A state is how a function, or one thing it does, waits.
type state struct {
	kind uint8 // none, untilCtx or always
	why  string
}

const (
	none     = 0
	untilCtx = 1 // waits until the function's context ends
	always   = 2 // can wait after it ends
)

// An item is one thing a body does that may wait.
type item struct {
	pos  token.Pos
	desc string // what the message says the item does, such as "channel send"
	s    state  // when dep is nil
	dep  *node
	// derived reports whether the call passes, at the parameter dep waits
	// on, a context derived from this function's.
	derived bool
	verb    string // "calls" or "starts"
	direct  bool   // a wait in the body itself
	badCtx  bool   // a call to an imported function that waits until a context this one doesn't cancel ends
}

type node struct {
	name     string
	derives  int // as in Waits
	ctx      int // the parameter it waits on, or -1
	ctxName  string
	declared bool
	trusted  bool
	items    []item
	s        state
	users    []*node
}

// seen is what callers see: the declared contract, or what was inferred.
func (n *node) seen() state {
	if n.declared {
		return state{untilCtx, ""}
	}
	return n.s
}

// reach is what the item makes its function do.
func (it item) reach() state {
	if it.dep == nil {
		return it.s
	}
	s := it.dep.seen()
	switch {
	case s.kind == untilCtx && !it.derived:
		return state{always, fmt.Sprintf("%s %s with a context that this one doesn't cancel", it.verb, it.dep.name)}
	case s.kind == always:
		return state{always, s.why}
	}
	return s
}

type checker struct {
	pass  *analysis.Pass
	cres  *contract.Result
	nodes map[*types.Func]*node
	// carried gives, for a struct type of this package that keeps the
	// context it was made with, the index of that field.
	carried map[*types.TypeName]int
	// dones gives, for such a type, its channel fields that the goroutine
	// its constructor starts closes when it returns, and that constructor.
	dones map[doneKey]*types.Func
}

type doneKey struct {
	t     *types.TypeName
	field int
}

func run(pass *analysis.Pass) (any, error) {
	cres := pass.ResultOf[contract.Analyzer].(*contract.Result)
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	c := &checker{pass: pass, cres: cres, nodes: map[*types.Func]*node{}}
	c.carried = carriedFields(pass.Pkg, ssaRes.SrcFuncs)
	c.dones = c.doneFields(ssaRes.SrcFuncs)
	if pass.Pkg.Path() == "runtime" || strings.HasPrefix(pass.Pkg.Path(), "runtime/") {
		// The runtime's own goroutines, such as the garbage collector's,
		// don't wait for the code that triggers them.
		return &Result{}, nil
	}
	type body struct {
		fn *ssa.Function
		n  *node
	}
	var bodies []body
	for _, fn := range ssaRes.SrcFuncs {
		obj, ok := fn.Object().(*types.Func)
		if !ok || fn.Parent() != nil || obj.Name() == "_" || len(fn.Blocks) == 0 {
			continue
		}
		n := &node{name: obj.FullName(), ctx: -1}
		if k := cres.Contracts[obj]; k != nil && k.Cancelable > 0 {
			n.ctx, n.declared, n.trusted = k.Cancelable-1, true, k.Trusted != ""
		} else {
			for i, p := range fn.Params {
				if contract.IsContext(p.Type()) {
					n.ctx = i
					break
				}
			}
		}
		if n.ctx >= 0 && n.ctx < len(fn.Params) {
			n.ctxName = fn.Params[n.ctx].Name()
		}
		// A method of a type that keeps its context waits until that one
		// ends, which counts as its receiver's.
		if recv := fn.Signature.Recv(); n.ctx < 0 && recv != nil {
			if f, ok := c.carriedOf(recv.Type()); ok {
				n.ctx = 0
				n.ctxName = fn.Params[0].Name() + "." + c.structOf(recv.Type()).Field(f).Name()
			}
		}
		c.nodes[obj] = n
		bodies = append(bodies, body{fn, n})
	}
	// Which functions return a context derived from a parameter, growing
	// the set until it stops changing, since helpers call helpers.
	for changed := true; changed; {
		changed = false
		for _, b := range bodies {
			if b.n.derives == 0 && c.contextResult(b.fn.Signature) >= 0 {
				if k := c.derives(b.fn); k > 0 {
					b.n.derives, changed = k, true
				}
			}
		}
	}
	for _, b := range bodies {
		var root ssa.Value
		if b.n.ctx >= 0 && b.n.ctx < len(b.fn.Params) {
			root = b.fn.Params[b.n.ctx]
		}
		c.scan(b.fn, b.n, c.derivation(root))
	}
	c.solve()
	for _, b := range bodies {
		n := b.n
		if n.declared && !n.trusted {
			for _, it := range n.items {
				if s := it.reach(); s.kind == always {
					pass.Reportf(it.pos, "Cancelable: %s", message(it, s, n.ctxName))
				}
			}
		}
		if s := n.seen(); s.kind != none || n.derives > 0 {
			w := &Waits{Ctx: -1, Derives: n.derives}
			switch s.kind {
			case untilCtx:
				w.Ctx = n.ctx
			case always:
				w.Forever, w.Why = true, s.why
			}
			pass.ExportObjectFact(b.fn.Object(), w)
		}
	}
	return &Result{}, nil
}

func message(it item, s state, ctx string) string {
	switch {
	case it.direct && it.desc == "select":
		return fmt.Sprintf("select can wait after %s ends; add a case for <-%s.Done()", ctx, ctx)
	case it.direct:
		return fmt.Sprintf("%s can wait after %s ends", it.desc, ctx)
	case it.badCtx || it.dep != nil && it.dep.seen().kind == untilCtx:
		return fmt.Sprintf("%s with a context that %s doesn't cancel", it.desc, ctx)
	}
	msg := fmt.Sprintf("%s, which can wait after %s ends", it.desc, ctx)
	if !strings.HasSuffix(it.desc, " "+s.why) {
		msg += " (" + s.why + ")"
	}
	return msg
}

func (c *checker) solve() {
	var work []*node
	queued := map[*node]bool{}
	for _, n := range c.nodes {
		for _, it := range n.items {
			if it.dep != nil {
				it.dep.users = append(it.dep.users, n)
			}
		}
		work = append(work, n)
		queued[n] = true
	}
	for len(work) > 0 {
		n := work[0]
		work = work[1:]
		queued[n] = false
		before := n.seen()
		for _, it := range n.items {
			if s := it.reach(); s.kind > n.s.kind {
				n.s = s
			}
		}
		if after := n.seen(); after.kind != before.kind {
			for _, u := range n.users {
				if !queued[u] {
					queued[u] = true
					work = append(work, u)
				}
			}
		}
	}
}

// scan adds the waits of fn's body, and of the closures it makes, to n.
func (c *checker) scan(fn *ssa.Function, n *node, d *derivation) {
	where := fn.String()
	if obj, ok := fn.Object().(*types.Func); ok {
		where = obj.FullName()
	}
	direct := func(pos token.Pos, desc string, k uint8) {
		n.items = append(n.items, item{pos: pos, desc: desc, s: state{k, desc + " in " + where}, direct: true})
	}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			switch i := instr.(type) {
			case *ssa.Send:
				if !roomy(i.Chan) {
					direct(i.Pos(), "channel send", always)
				}
			case *ssa.UnOp:
				if i.Op == token.ARROW {
					if x, ctor, ok := c.doneOf(i.X); ok {
						// Closed when the worker its constructor started
						// returns, which waits as long as the constructor.
						n.items = append(n.items, item{pos: i.Pos(), desc: "channel receive", dep: c.nodes[ctor], derived: d.derived(x), verb: "waits for the worker of", direct: true})
						continue
					}
					k := c.ends(i.X, d)
					if k == always && fanIn(i) {
						k = untilCtx // the goroutines it waits for wait only until ctx ends
					}
					direct(i.Pos(), "channel receive", k)
				}
			case *ssa.Select:
				if !i.Blocking {
					continue
				}
				k := uint8(always)
				for _, st := range i.States {
					if st.Dir == types.RecvOnly {
						k = min(k, c.ends(st.Chan, d))
					}
				}
				direct(i.Pos(), "select", k)
			case ssa.CallInstruction:
				c.call(i, n, d)
			}
		}
	}
	for _, anon := range fn.AnonFuncs {
		if lit, ok := anon.Syntax().(*ast.FuncLit); ok && c.cres.Predicates[lit] {
			continue
		}
		if onlyReturned(fn, anon) {
			continue // it waits when its caller calls it, through a func value
		}
		c.scan(anon, n, d)
	}
}

// returnedValue reports whether v is only returned, perhaps after a
// conversion such as to a named func type or an interface.
func returnedValue(v ssa.Value) bool {
	for _, r := range *v.Referrers() {
		switch r := r.(type) {
		case *ssa.Return:
		case *ssa.ChangeType:
			if !returnedValue(r) {
				return false
			}
		case *ssa.MakeInterface:
			if !returnedValue(r) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// onlyReturned reports whether fn makes its closure anon only to return
// it, so that anon doesn't run during a call of fn.
func onlyReturned(fn, anon *ssa.Function) bool {
	returned := false
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			for _, op := range instr.Operands(nil) {
				v := *op
				if mc, ok := v.(*ssa.MakeClosure); ok && mc.Fn == anon {
					if !returnedValue(mc) {
						return false
					}
					returned = true
				} else if mc, ok := instr.(*ssa.MakeClosure); v == anon && (!ok || mc.Fn != anon) {
					if _, ok := instr.(*ssa.Return); !ok {
						return false
					}
					returned = true
				}
			}
		}
	}
	return returned
}

// call adds what a static call, defer or go statement waits for.
func (c *checker) call(call ssa.CallInstruction, n *node, d *derivation) {
	common := call.Common()
	if common.IsInvoke() {
		return
	}
	callee, ok := common.Value.(*ssa.Function)
	if !ok || callee.Parent() != nil {
		return // a func value, or a closure scanned with this function
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return
	}
	obj = obj.Origin()
	verb := "calls"
	if _, ok := call.(*ssa.Go); ok {
		verb = "starts"
	}
	pos := contract.CallPos(call)
	if !pos.IsValid() {
		pos = call.Parent().Pos()
	}
	desc := verb + " " + obj.FullName()
	argDerived := func(k int) bool {
		return k >= 0 && k < len(common.Args) && d.derived(common.Args[k])
	}
	if cmdWaits[obj.FullName()] {
		why := obj.FullName()
		if argDerived(0) {
			if waitDelaySet(common.Args[0], call) {
				n.items = append(n.items, item{pos: pos, desc: desc, s: state{untilCtx, ""}})
				return
			}
			why += " with no WaitDelay set"
		}
		n.items = append(n.items, item{pos: pos, desc: desc, s: state{always, why}})
		return
	}
	if k, ok := knownWait(obj); ok {
		switch {
		case k == waitsForever:
			n.items = append(n.items, item{pos: pos, desc: desc, s: state{always, obj.FullName()}})
		case k >= 0 && !argDerived(k):
			n.items = append(n.items, item{pos: pos, desc: desc, s: state{always, desc + " with a context that this one doesn't cancel"}, badCtx: true})
		case k >= 0:
			n.items = append(n.items, item{pos: pos, desc: desc, s: state{untilCtx, ""}})
		}
		return
	}
	if dep := c.nodes[obj]; dep != nil {
		n.items = append(n.items, item{pos: pos, desc: desc, dep: dep, derived: argDerived(dep.ctx), verb: verb})
		return
	}
	if obj.Pkg().Path() == "context" {
		return // deriving a context doesn't wait
	}
	var w Waits
	if obj.Pkg() == c.pass.Pkg || !c.pass.ImportObjectFact(obj, &w) {
		return
	}
	if w.Forever {
		n.items = append(n.items, item{pos: pos, desc: desc, s: state{always, w.Why}})
		return
	}
	if w.Ctx >= 0 {
		if !argDerived(w.Ctx) {
			n.items = append(n.items, item{pos: pos, desc: desc, s: state{always, desc + " with a context that this one doesn't cancel"}, badCtx: true})
			return
		}
		n.items = append(n.items, item{pos: pos, desc: desc, s: state{untilCtx, ""}})
	}
}

// roomy reports whether a send on ch can't wait because the buffer always
// has room: ch is made in this function, or captured from it, with a
// constant capacity of at least the number of sends on it, none of which
// can run more than once, and it goes nowhere else, as in
//
//	errc := make(chan error, 1)
//	go func() { errc <- work() }()
func roomy(ch ssa.Value) bool {
	mc := madeChan(ch)
	if mc == nil {
		return false
	}
	if f := fanOf(mc); f != nil && f.roomy {
		return true
	}
	size, ok := mc.Size.(*ssa.Const)
	if !ok || size.Value == nil || inLoop(mc.Block()) {
		return false
	}
	sends := int64(0)
	seen := map[ssa.Value]bool{}
	var uses func(v ssa.Value) bool
	uses = func(v ssa.Value) bool {
		if seen[v] {
			return true
		}
		seen[v] = true
		for _, r := range *v.Referrers() {
			switch r := r.(type) {
			case *ssa.Send:
				if r.X == v || inLoop(r.Block()) {
					return false
				}
				sends++
			case *ssa.Select:
				for _, st := range r.States {
					if st.Chan == v && st.Dir == types.SendOnly {
						if inLoop(r.Block()) {
							return false
						}
						sends++
					}
				}
			case *ssa.UnOp:
				// A receive, or a load from the variable holding ch.
				if r.Op == token.MUL && !uses(r) {
					return false
				}
			case *ssa.Store:
				// ch stored in its variable, which nothing else is.
				addr, ok := r.Addr.(*ssa.Alloc)
				if r.Val != mc || !ok || !uses(addr) {
					return false
				}
			case *ssa.DebugRef:
			case *ssa.Call:
				if b, ok := r.Call.Value.(*ssa.Builtin); !ok || b.Name() != "close" && b.Name() != "len" && b.Name() != "cap" {
					return false
				}
			case *ssa.MakeClosure:
				// Captured by a closure that runs at most once: the
				// function of one go, defer or call outside a loop.
				if inLoop(r.Block()) || len(*r.Referrers()) != 1 {
					return false
				}
				if call, ok := (*r.Referrers())[0].(ssa.CallInstruction); !ok || call.Common().Value != r {
					return false
				}
				fn := r.Fn.(*ssa.Function)
				for i, b := range r.Bindings {
					if b == v && !uses(fn.FreeVars[i]) {
						return false
					}
				}
			default:
				return false
			}
		}
		return true
	}
	return uses(mc) && sends <= size.Int64()
}

// A fan is a channel that goroutines started once per element of a slice
// send one value each on, as in
//
//	done := make(chan error, len(xs))
//	for _, x := range xs {
//		go func() { done <- work(ctx, x) }()
//	}
//	for range xs {
//		if err := <-done; err != nil { ... }
//	}
type fan struct {
	// roomy: its buffer holds len(xs), so no send waits.
	roomy bool
	// recv is the one receive on it, made once per element of xs after the
	// goroutines start, each of which sends on every path. It waits only as
	// long as they do.
	recv *ssa.UnOp
}

// fanOf returns the fan that mc makes, or nil.
func fanOf(mc *ssa.MakeChan) *fan {
	if inLoop(mc.Block()) {
		return nil
	}
	var sends []*ssa.Send
	var recvs []*ssa.UnOp
	var starts []*ssa.Go
	seen := map[ssa.Value]bool{}
	var uses func(v ssa.Value) bool
	uses = func(v ssa.Value) bool {
		if seen[v] {
			return true
		}
		seen[v] = true
		for _, r := range *v.Referrers() {
			switch r := r.(type) {
			case *ssa.Send:
				if r.X == v {
					return false
				}
				sends = append(sends, r)
			case *ssa.UnOp:
				switch {
				case r.Op == token.ARROW:
					recvs = append(recvs, r)
				case r.Op != token.MUL || !uses(r):
					return false
				}
			case *ssa.Store:
				addr, ok := r.Addr.(*ssa.Alloc)
				if r.Val != mc || !ok || !uses(addr) {
					return false
				}
			case *ssa.DebugRef:
			case *ssa.MakeClosure:
				// Captured by a goroutine.
				if len(*r.Referrers()) != 1 {
					return false
				}
				g, ok := (*r.Referrers())[0].(*ssa.Go)
				if !ok || g.Call.Value != r {
					return false
				}
				starts = append(starts, g)
				fn := r.Fn.(*ssa.Function)
				for i, b := range r.Bindings {
					if b == v && !uses(fn.FreeVars[i]) {
						return false
					}
				}
			default:
				return false
			}
		}
		return true
	}
	if !uses(mc) || len(sends) != 1 || len(starts) != 1 || len(recvs) > 1 {
		return nil
	}
	send, start := sends[0], starts[0]
	// One goroutine per element, the only place that sends, once.
	loop, ok := rangeLoopOf(start.Block())
	if !ok || send.Parent() != start.Call.Value.(*ssa.MakeClosure).Fn || inLoop(send.Block()) {
		return nil
	}
	f := &fan{}
	if n := lenOf(mc.Size); n != nil && sameSlice(n, loop.xs) {
		f.roomy = true
	}
	if len(recvs) == 1 {
		recv := recvs[0]
		rl, ok := rangeLoopOf(recv.Block())
		everyPath := true
		for _, b := range send.Parent().Blocks {
			if _, ret := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ret && !send.Block().Dominates(b) {
				everyPath = false
			}
		}
		if ok && everyPath && recv.Parent() == mc.Parent() && sameSlice(rl.xs, loop.xs) && loop.header.Dominates(rl.header) {
			f.recv = recv
		}
	}
	return f
}

// fanIn reports whether recv is the receive of a fan.
func fanIn(recv *ssa.UnOp) bool {
	mc := madeChan(recv.X)
	if mc == nil {
		return false
	}
	f := fanOf(mc)
	return f != nil && f.recv == recv
}

// A rangeLoop is a loop over a slice as for range xs compiles: a header
// that tests i+1 < len(xs), with i starting at -1, and a body block that
// runs once on every pass.
type rangeLoop struct {
	header *ssa.BasicBlock
	xs     ssa.Value
}

// rangeLoopOf returns the loop whose body block is b, when the loop itself
// runs at most once per call of its function.
func rangeLoopOf(b *ssa.BasicBlock) (rangeLoop, bool) {
	if len(b.Preds) != 1 {
		return rangeLoop{}, false
	}
	h := b.Preds[0]
	ifs, ok := h.Instrs[len(h.Instrs)-1].(*ssa.If)
	if !ok || h.Succs[0] != b {
		return rangeLoop{}, false
	}
	cmp, ok := ifs.Cond.(*ssa.BinOp)
	if !ok || cmp.Op != token.LSS {
		return rangeLoop{}, false
	}
	xs := lenOf(cmp.Y)
	inc, ok := cmp.X.(*ssa.BinOp)
	if xs == nil || !ok || inc.Op != token.ADD || !isConst(inc.Y, 1) {
		return rangeLoop{}, false
	}
	phi, ok := inc.X.(*ssa.Phi)
	if !ok || phi.Block() != h {
		return rangeLoop{}, false
	}
	entered := false
	for k, e := range phi.Edges {
		switch {
		case e == inc:
		case isConst(e, -1) && !inLoop(h.Preds[k]):
			entered = true
		default:
			return rangeLoop{}, false
		}
	}
	return rangeLoop{h, xs}, entered
}

func isConst(v ssa.Value, n int64) bool {
	k, ok := v.(*ssa.Const)
	return ok && k.Value != nil && k.Int64() == n
}

// lenOf returns xs when v is len(xs) of a slice.
func lenOf(v ssa.Value) ssa.Value {
	call, ok := v.(*ssa.Call)
	if !ok || len(call.Call.Args) != 1 {
		return nil
	}
	if b, ok := call.Call.Value.(*ssa.Builtin); !ok || b.Name() != "len" {
		return nil
	}
	if _, ok := call.Call.Args[0].Type().Underlying().(*types.Slice); !ok {
		return nil
	}
	return call.Call.Args[0]
}

// sameSlice reports whether a and b are the same slice: one value, or loads
// of the same field of a local variable that is stored once, when it is
// made, and whose address goes nowhere else, such as a parameter the
// function takes the address of.
func sameSlice(a, b ssa.Value) bool {
	if a == b {
		return true
	}
	la, ok1 := a.(*ssa.UnOp)
	lb, ok2 := b.(*ssa.UnOp)
	if !ok1 || !ok2 || la.Op != token.MUL || lb.Op != token.MUL {
		return false
	}
	return sameAddr(la.X, lb.X)
}

func sameAddr(a, b ssa.Value) bool {
	fa, ok1 := a.(*ssa.FieldAddr)
	fb, ok2 := b.(*ssa.FieldAddr)
	if ok1 && ok2 {
		return fa.Field == fb.Field && sameAddr(fa.X, fb.X)
	}
	al, ok := a.(*ssa.Alloc)
	return ok && a == b && storedOnce(al)
}

// storedOnce reports whether alloc is written only by one store of a whole
// value and is otherwise only read, through field addresses that are only
// loaded, here or in closures that capture it.
func storedOnce(alloc *ssa.Alloc) bool {
	stores := 0
	var check func(v ssa.Value) bool
	check = func(v ssa.Value) bool {
		for _, r := range *v.Referrers() {
			switch r := r.(type) {
			case *ssa.Store:
				if r.Addr != alloc || r.Val == v {
					return false
				}
				stores++
			case *ssa.FieldAddr:
				if !check(r) {
					return false
				}
			case *ssa.MakeClosure:
				fn := r.Fn.(*ssa.Function)
				for i, b := range r.Bindings {
					if b == v && !readOnly(fn.FreeVars[i]) {
						return false
					}
				}
			case *ssa.UnOp:
				if r.Op != token.MUL {
					return false
				}
			case *ssa.DebugRef:
			default:
				return false
			}
		}
		return true
	}
	return check(alloc) && stores == 1
}

// readOnly reports whether a closure only loads from the address it
// captures, directly or through field addresses.
func readOnly(v ssa.Value) bool {
	for _, r := range *v.Referrers() {
		switch r := r.(type) {
		case *ssa.FieldAddr:
			if !readOnly(r) {
				return false
			}
		case *ssa.UnOp:
			if r.Op != token.MUL {
				return false
			}
		case *ssa.DebugRef:
		default:
			return false
		}
	}
	return true
}

// madeChan returns the make(chan) that ch is, through the variable that
// holds it and the closures that capture it, when it is assigned once.
func madeChan(ch ssa.Value) *ssa.MakeChan {
	for range 16 {
		switch v := ch.(type) {
		case *ssa.MakeChan:
			return v
		case *ssa.FreeVar:
			ch = binding(v)
		case *ssa.ChangeType:
			ch = v.X
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return nil
			}
			ch = v.X
		case *ssa.Alloc:
			var stored ssa.Value
			for _, r := range *v.Referrers() {
				if st, ok := r.(*ssa.Store); ok && st.Addr == v {
					if stored != nil {
						return nil
					}
					stored = st.Val
				}
			}
			ch = stored
		default:
			return nil
		}
		if ch == nil {
			return nil
		}
	}
	return nil
}

// inLoop reports whether b can run more than once in a call of its
// function.
func inLoop(b *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{}
	work := slices.Clone(b.Succs)
	for len(work) > 0 {
		x := work[len(work)-1]
		work = work[:len(work)-1]
		if x == b {
			return true
		}
		if !seen[x] {
			seen[x] = true
			work = append(work, x.Succs...)
		}
	}
	return false
}

// ends returns how long a receive from ch can wait: untilCtx for the Done
// channel of a derived context, none for a timer's channel, and always
// otherwise.
func (c *checker) ends(ch ssa.Value, d *derivation) uint8 {
	switch v := ch.(type) {
	case *ssa.Call:
		if v.Call.IsInvoke() && v.Call.Method.Name() == "Done" && contract.IsContext(v.Call.Value.Type()) {
			if d.derived(v.Call.Value) {
				return untilCtx
			}
			return always
		}
		if callee := v.Call.StaticCallee(); callee != nil {
			if fn, ok := callee.Object().(*types.Func); ok {
				switch fn.FullName() {
				case "time.After", "time.Tick":
					return none
				}
			}
		}
	case *ssa.UnOp:
		// t.C of a timer or ticker that this function made.
		if fa, ok := v.X.(*ssa.FieldAddr); ok && v.Op == token.MUL {
			if call, ok := fa.X.(*ssa.Call); ok && call.Call.StaticCallee() != nil {
				if fn, ok := call.Call.StaticCallee().Object().(*types.Func); ok {
					switch fn.FullName() {
					case "time.NewTimer", "time.NewTicker":
						return none
					}
				}
			}
		}
	}
	return always
}

// derivation decides which values are contexts derived from root, the
// function's context parameter.
type derivation struct {
	c    *checker
	root ssa.Value
	memo map[ssa.Value]bool
	// trail lists the values memoized in order, so a failed assumption can
	// take back what was concluded from it.
	trail []ssa.Value
}

func (c *checker) derivation(root ssa.Value) *derivation {
	return &derivation{c: c, root: root, memo: map[ssa.Value]bool{}}
}

// contextResult returns the index of the first result that is a
// context.Context, or a pointer to a type that keeps one, or -1.
func (c *checker) contextResult(sig *types.Signature) int {
	for i := range sig.Results().Len() {
		t := sig.Results().At(i).Type()
		if _, ok := c.carriedOf(t); ok || contract.IsContext(t) {
			return i
		}
	}
	return -1
}

// carriedFields finds the struct types of pkg that keep the context they
// were made with: those with one context.Context field that only stores
// into a value its function just allocated write.
func carriedFields(pkg *types.Package, funcs []*ssa.Function) map[*types.TypeName]int {
	out := map[*types.TypeName]int{}
	for _, name := range pkg.Scope().Names() {
		tn, ok := pkg.Scope().Lookup(name).(*types.TypeName)
		if !ok {
			continue
		}
		st, ok := tn.Type().Underlying().(*types.Struct)
		if !ok {
			continue
		}
		f := -1
		for i := range st.NumFields() {
			if contract.IsContext(st.Field(i).Type()) {
				if f >= 0 {
					f = -2
				}
				if f == -1 {
					f = i
				}
			}
		}
		if f >= 0 {
			out[tn] = f
		}
	}
	var visit func(fn *ssa.Function)
	visit = func(fn *ssa.Function) {
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				var addr ssa.Value
				switch i := instr.(type) {
				case *ssa.Store:
					addr = i.Addr
				default:
					// Any other use of a context field's address, such as
					// passing &t.ctx, may write it.
					for _, op := range instr.Operands(nil) {
						if fa, ok := (*op).(*ssa.FieldAddr); ok && !isLoad(instr) {
							unmark(out, fa)
						}
					}
					continue
				}
				fa, ok := addr.(*ssa.FieldAddr)
				if !ok {
					continue
				}
				if a, fresh := fa.X.(*ssa.Alloc); fresh && a.Parent() == fn {
					continue
				}
				unmark(out, fa)
			}
		}
		for _, anon := range fn.AnonFuncs {
			visit(anon)
		}
	}
	for _, fn := range funcs {
		if fn.Parent() == nil {
			visit(fn)
		}
	}
	return out
}

// doneFields finds the channel fields of types that keep their context
// that only their constructor makes, that nothing sends on, and that a
// goroutine the constructor starts on every path closes on every path, as
// in
//
//	w := &worker{ctx: ctx, done: make(chan struct{})}
//	go func() { w.run(); close(w.done) }()
func (c *checker) doneFields(funcs []*ssa.Function) map[doneKey]*types.Func {
	makers := map[doneKey]*ssa.Function{}
	closers := map[doneKey][]ssa.Instruction{}
	bad := map[doneKey]bool{}
	key := func(fa *ssa.FieldAddr) (doneKey, bool) {
		p, ok := fa.X.Type().Underlying().(*types.Pointer)
		if !ok {
			return doneKey{}, false
		}
		n, ok := types.Unalias(p.Elem()).(*types.Named)
		if !ok {
			return doneKey{}, false
		}
		if _, carried := c.carried[n.Obj()]; !carried {
			return doneKey{}, false
		}
		if _, ok := n.Underlying().(*types.Struct).Field(fa.Field).Type().Underlying().(*types.Chan); !ok {
			return doneKey{}, false
		}
		return doneKey{n.Obj(), fa.Field}, true
	}
	// fieldOf returns the field a channel value is loaded from.
	fieldOf := func(v ssa.Value) (doneKey, bool) {
		if u, ok := v.(*ssa.UnOp); ok && u.Op == token.MUL {
			if fa, ok := u.X.(*ssa.FieldAddr); ok {
				return key(fa)
			}
		}
		return doneKey{}, false
	}
	var visit func(fn *ssa.Function)
	visit = func(fn *ssa.Function) {
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				switch i := instr.(type) {
				case *ssa.Store:
					fa, ok := i.Addr.(*ssa.FieldAddr)
					if !ok {
						continue
					}
					k, ok := key(fa)
					if !ok {
						continue
					}
					_, made := i.Val.(*ssa.MakeChan)
					if a, fresh := fa.X.(*ssa.Alloc); !made || !fresh || makers[k] != nil && makers[k] != fn || a.Parent() != fn {
						bad[k] = true
					}
					makers[k] = fn
				case *ssa.Send:
					if k, ok := fieldOf(i.Chan); ok {
						bad[k] = true
					}
				case *ssa.Select:
					for _, st := range i.States {
						if k, ok := fieldOf(st.Chan); ok && st.Dir == types.SendOnly {
							bad[k] = true
						}
					}
				case ssa.CallInstruction:
					common := i.Common()
					if bi, ok := common.Value.(*ssa.Builtin); ok && bi.Name() == "close" {
						if k, ok := fieldOf(common.Args[0]); ok {
							closers[k] = append(closers[k], instr)
						}
					}
				}
			}
		}
		for _, anon := range fn.AnonFuncs {
			visit(anon)
		}
	}
	for _, fn := range funcs {
		if fn.Parent() == nil {
			visit(fn)
		}
	}
	out := map[doneKey]*types.Func{}
	for k, maker := range makers {
		cs := closers[k]
		if bad[k] || len(cs) != 1 {
			continue
		}
		closer := cs[0]
		worker := closer.Parent()
		obj, ok := maker.Object().(*types.Func)
		if !ok || worker.Parent() != maker || !onEveryPath(closer) || !startedOnEveryPath(maker, worker) {
			continue
		}
		out[k] = obj
	}
	return out
}

// onEveryPath reports whether instr runs before every return of its
// function, or is deferred.
func onEveryPath(instr ssa.Instruction) bool {
	if _, ok := instr.(*ssa.Defer); ok {
		return true
	}
	for _, b := range instr.Parent().Blocks {
		if _, ret := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ret && !instr.Block().Dominates(b) {
			return false
		}
	}
	return true
}

// startedOnEveryPath reports whether fn starts the closure worker with a
// go statement that runs before every return of fn, and nowhere else.
func startedOnEveryPath(fn, worker *ssa.Function) bool {
	var start ssa.Instruction
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			mc, ok := instr.(*ssa.MakeClosure)
			if !ok || mc.Fn != worker {
				continue
			}
			refs := *mc.Referrers()
			if len(refs) != 1 || start != nil {
				return false
			}
			g, ok := refs[0].(*ssa.Go)
			if !ok || g.Call.Value != mc {
				return false
			}
			start = g
		}
	}
	return start != nil && onEveryPath(start)
}

// doneOf returns, for a receive from such a field, the value it is a field
// of and the constructor that starts its worker.
func (c *checker) doneOf(ch ssa.Value) (ssa.Value, *types.Func, bool) {
	u, ok := ch.(*ssa.UnOp)
	if !ok || u.Op != token.MUL {
		return nil, nil, false
	}
	fa, ok := u.X.(*ssa.FieldAddr)
	if !ok {
		return nil, nil, false
	}
	p, ok := fa.X.Type().Underlying().(*types.Pointer)
	if !ok {
		return nil, nil, false
	}
	n, ok := types.Unalias(p.Elem()).(*types.Named)
	if !ok {
		return nil, nil, false
	}
	ctor, ok := c.dones[doneKey{n.Obj(), fa.Field}]
	if !ok || c.nodes[ctor] == nil {
		return nil, nil, false
	}
	return fa.X, ctor, true
}

func isLoad(instr ssa.Instruction) bool {
	u, ok := instr.(*ssa.UnOp)
	return ok && u.Op == token.MUL
}

// unmark drops fa's type from out when fa addresses its context field.
func unmark(out map[*types.TypeName]int, fa *ssa.FieldAddr) {
	p, ok := fa.X.Type().Underlying().(*types.Pointer)
	if !ok {
		return
	}
	n, ok := types.Unalias(p.Elem()).(*types.Named)
	if !ok {
		return
	}
	if f, ok := out[n.Obj()]; ok && f == fa.Field {
		delete(out, n.Obj())
	}
}

// carriedOf returns the context field of t, a pointer to a type that keeps
// its context.
func (c *checker) carriedOf(t types.Type) (int, bool) {
	p, ok := t.Underlying().(*types.Pointer)
	if !ok {
		return 0, false
	}
	n, ok := types.Unalias(p.Elem()).(*types.Named)
	if !ok {
		return 0, false
	}
	f, ok := c.carried[n.Obj()]
	return f, ok
}

func (c *checker) structOf(t types.Type) *types.Struct {
	return t.Underlying().(*types.Pointer).Elem().Underlying().(*types.Struct)
}

// derives returns 1 plus the context parameter that every return of fn
// derives its first context result from, or 0.
func (c *checker) derives(fn *ssa.Function) int {
	r := c.contextResult(fn.Signature)
	for k, p := range fn.Params {
		if !contract.IsContext(p.Type()) {
			continue
		}
		d := c.derivation(p)
		returns := 0
		ok := true
		for _, b := range fn.Blocks {
			if ret, isRet := b.Instrs[len(b.Instrs)-1].(*ssa.Return); isRet {
				returns++
				ok = ok && d.derived(ret.Results[r])
			}
		}
		if ok && returns > 0 {
			return k + 1
		}
	}
	return 0
}

// derivesOf returns the parameter whose context fn's result r derives from.
func (c *checker) derivesOf(fn *types.Func, r int) (int, bool) {
	if k, ok := derivers[fn.FullName()]; ok && r == 0 {
		return k, true
	}
	if c.contextResult(fn.Signature()) != r {
		return 0, false
	}
	if n := c.nodes[fn]; n != nil {
		return n.derives - 1, n.derives > 0
	}
	var w Waits
	if fn.Pkg() != c.pass.Pkg && c.pass.ImportObjectFact(fn, &w) && w.Derives > 0 {
		return w.Derives - 1, true
	}
	return 0, false
}

// derivers gives the functions whose first result carries the context at
// a parameter index, counting the receiver as 0: derived contexts, and
// requests that carry one.
var derivers = map[string]int{
	"context.WithCancel":              0,
	"context.WithCancelCause":         0,
	"context.WithTimeout":             0,
	"context.WithTimeoutCause":        0,
	"context.WithDeadline":            0,
	"context.WithDeadlineCause":       0,
	"context.WithValue":               0,
	"net/http.NewRequestWithContext":  0,
	"os/exec.CommandContext":          0,
	"(*net/http.Request).WithContext": 1,
	"(*net/http.Request).Clone":       1,
}

func (d *derivation) derived(v ssa.Value) bool {
	if d.root == nil {
		return false
	}
	if r, ok := d.memo[v]; ok {
		return r
	}
	// A cycle, as in ctx, cancel = context.WithCancel(ctx) or a phi in a
	// loop, derives v if every way into it does, so assume v while it is
	// computed. A cycle can start only from a value from outside it or from
	// a variable's nil zero value, which never waits: Done on it panics.
	d.memo[v] = true
	mark := len(d.trail)
	d.trail = append(d.trail, v)
	r := d.compute(v)
	if !r {
		for _, w := range d.trail[mark+1:] {
			delete(d.memo, w)
		}
		d.trail = d.trail[:mark+1]
	}
	d.memo[v] = r
	return r
}

func (d *derivation) compute(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.Parameter:
		return x == d.root
	case *ssa.ChangeInterface:
		return d.derived(x.X)
	case *ssa.MakeInterface:
		return d.derived(x.X)
	case *ssa.Phi:
		for _, e := range x.Edges {
			if !d.derived(e) {
				return false
			}
		}
		return len(x.Edges) > 0
	case *ssa.Extract:
		if call, ok := x.Tuple.(*ssa.Call); ok {
			return d.derivedCall(call, x.Index)
		}
	case *ssa.Call:
		return d.derivedCall(x, 0)
	case *ssa.FreeVar:
		// A closure's captured value: the binding its maker gave it.
		return d.bound(x)
	case *ssa.Alloc:
		// A value of a type that keeps its context, made with a derived one.
		f, ok := d.c.carriedOf(x.Type())
		if !ok {
			return false
		}
		stored := false
		for _, r := range *x.Referrers() {
			fa, ok := r.(*ssa.FieldAddr)
			if !ok || fa.Field != f {
				continue
			}
			for _, u := range *fa.Referrers() {
				if st, ok := u.(*ssa.Store); ok && st.Addr == fa {
					if !d.derived(st.Val) {
						return false
					}
					stored = true
				}
			}
		}
		return stored
	case *ssa.UnOp:
		// The context a value of a type that keeps one was made with.
		if fa, ok := x.X.(*ssa.FieldAddr); ok && x.Op == token.MUL {
			if f, ok := d.c.carriedOf(fa.X.Type()); ok && f == fa.Field {
				return d.derived(fa.X)
			}
		}
		// A captured variable that every store sets to a derived context.
		if x.Op != token.MUL {
			return false
		}
		addr := x.X
		if fv, ok := addr.(*ssa.FreeVar); ok {
			b := binding(fv)
			if b == nil {
				return false
			}
			addr = b
		}
		alloc, ok := addr.(*ssa.Alloc)
		if !ok {
			return false
		}
		stored := false
		for _, r := range *alloc.Referrers() {
			if st, ok := r.(*ssa.Store); ok && st.Addr == alloc {
				if !d.derived(st.Val) {
					return false
				}
				stored = true
			}
		}
		return stored
	}
	return false
}

func (d *derivation) derivedCall(call *ssa.Call, r int) bool {
	callee := call.Call.StaticCallee()
	if callee == nil || callee.Parent() != nil {
		return false
	}
	fn, ok := callee.Object().(*types.Func)
	if !ok {
		return false
	}
	k, ok := d.c.derivesOf(fn.Origin(), r)
	return ok && k < len(call.Call.Args) && d.derived(call.Call.Args[k])
}

func (d *derivation) bound(fv *ssa.FreeVar) bool {
	b := binding(fv)
	return b != nil && d.derived(b)
}

// binding returns the value that the MakeClosure of fv's function binds to
// fv, when there is one MakeClosure.
func binding(fv *ssa.FreeVar) ssa.Value {
	fn := fv.Parent()
	idx := -1
	for i, f := range fn.FreeVars {
		if f == fv {
			idx = i
		}
	}
	var out ssa.Value
	if fn.Parent() == nil {
		return nil
	}
	for _, b := range fn.Parent().Blocks {
		for _, instr := range b.Instrs {
			if mc, ok := instr.(*ssa.MakeClosure); ok && mc.Fn == fn {
				if out != nil {
					return nil
				}
				out = mc.Bindings[idx]
			}
		}
	}
	return out
}
