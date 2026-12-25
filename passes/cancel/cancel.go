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
	"(*os/exec.Cmd).Wait":          waitsForever,
	"(*os/exec.Cmd).Run":           waitsForever,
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
}

func run(pass *analysis.Pass) (any, error) {
	cres := pass.ResultOf[contract.Analyzer].(*contract.Result)
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	c := &checker{pass: pass, cres: cres, nodes: map[*types.Func]*node{}}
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
		c.nodes[obj] = n
		bodies = append(bodies, body{fn, n})
	}
	// Which functions return a context derived from a parameter, growing
	// the set until it stops changing, since helpers call helpers.
	for changed := true; changed; {
		changed = false
		for _, b := range bodies {
			if b.n.derives == 0 && contextResult(b.fn.Signature) >= 0 {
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
					direct(i.Pos(), "channel receive", c.ends(i.X, d))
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
		c.scan(anon, n, d)
	}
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
}

func (c *checker) derivation(root ssa.Value) *derivation {
	return &derivation{c: c, root: root, memo: map[ssa.Value]bool{}}
}

// contextResult returns the index of the first context.Context result, or
// -1.
func contextResult(sig *types.Signature) int {
	for i := range sig.Results().Len() {
		if contract.IsContext(sig.Results().At(i).Type()) {
			return i
		}
	}
	return -1
}

// derives returns 1 plus the context parameter that every return of fn
// derives its first context result from, or 0.
func (c *checker) derives(fn *ssa.Function) int {
	r := contextResult(fn.Signature)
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
	if contextResult(fn.Signature()) != r {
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
	d.memo[v] = false // a cycle through phis derives nothing by itself
	r := d.compute(v)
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
	case *ssa.UnOp:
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
