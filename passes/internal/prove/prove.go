// Package prove holds the prover behind the obligations pass and NoPanic
// inference: it proves that callers establish their callees' Requires, that
// every return meets the function's Ensures, and that a NoPanic function has
// no implicit panic: an index or slice out of range, a division by zero, a
// negative shift, a nil dereference or a write to a nil map.
//
// It reads facts from the function's own Requires, from callees' Ensures, from
// Assume, from the branches that dominate a point, from operations that already
// succeeded, and from loop bounds that it proves by induction. Facts and goals
// are difference constraints, which the prover in this package decides.
//
// It doesn't import effects, so that effects can use it to infer NoPanic; its
// caller says which callees keep NoWrite instead.
package prove

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"
	"math/bits"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/internal/ssavars"
)

// A Prover proves the obligations of one package's functions.
type Prover struct {
	pass    *analysis.Pass
	cres    *contract.Result
	assumes map[token.Pos]*contract.Assumption
	inf     Inferred
}

// Inferred is what inference says about callees, which this package can't
// import.
type Inferred interface {
	// NoWrite reports whether fn keeps NoWrite, by its contract or its body.
	NoWrite(fn *types.Func) bool
	// Requires returns the preconditions that a static call has to
	// establish for the NoPanic inferred for its callee.
	Requires(callee *ssa.Function) []contract.Pred
	// Ensures returns the postconditions inferred for a static callee.
	Ensures(callee *ssa.Function) []contract.Pred
}

// New returns a prover for pass.
func New(pass *analysis.Pass, cres *contract.Result, inf Inferred) *Prover {
	assumes := map[token.Pos]*contract.Assumption{}
	for call, a := range cres.Assumes {
		assumes[call.Lparen] = a
	}
	return &Prover{pass: pass, cres: cres, assumes: assumes, inf: inf}
}

// A Diag is an obligation that the prover couldn't prove.
type Diag struct {
	Pos token.Pos
	Msg string
}

// Check proves fn's obligations: the Requires of what it calls, own's Ensures
// when fn is the function that own belongs to, the absence of implicit panics
// when noPanic is set, that its loops end when terminates is set, and that
// its integer operations don't wrap when noOverflow is set. own is nil for a
// closure.
//
// It also proves that every value fn makes of a refined type meets the
// type's Where. NoPanic and Holds don't, since inference asks about panics
// and results, and obligations reports the Where findings.
//
// It also reports a Requires or an Assume that can never hold where it is
// stated, since every check that relies on it then proves nothing.
func (p *Prover) Check(fn *ssa.Function, own *contract.Contract, noPanic, terminates, noOverflow bool) []Diag {
	a := &analyzer{Prover: p, fn: fn, own: own, noPanic: noPanic, terminates: terminates, noOverflow: noOverflow, refine: true, vacuity: true, rejected: map[hypKey]bool{}}
	return a.analyze()
}

func (p *Prover) check(fn *ssa.Function, own *contract.Contract, noPanic, terminates, noOverflow, refine bool) []Diag {
	a := &analyzer{Prover: p, fn: fn, own: own, noPanic: noPanic, terminates: terminates, noOverflow: noOverflow, refine: refine, rejected: map[hypKey]bool{}}
	return a.analyze()
}

// NoPanic reports whether fn has no implicit panic and establishes the
// Requires of what it calls, and what their inferred NoPanic needs, given
// the Requires in own. It ignores own's Ensures, which say nothing about
// panics.
func (p *Prover) NoPanic(fn *ssa.Function, own *contract.Contract) bool {
	if own != nil {
		own = &contract.Contract{Requires: own.Requires}
	}
	return len(p.check(fn, own, true, false, false, false)) == 0
}

// Holds reports, for each of ensures, whether it holds at every return of
// fn, given requires. Callees' postconditions, fn's own included for
// recursive calls, are taken as facts.
func (p *Prover) Holds(fn *ssa.Function, requires, ensures []contract.Pred) []bool {
	out := make([]bool, len(ensures))
	if fn.Recover != nil || hasDefer(fn) {
		return out // a deferred call may change the results after a return
	}
	a := &analyzer{Prover: p, fn: fn, own: &contract.Contract{Requires: requires, Ensures: ensures}, rejected: map[hypKey]bool{}}
	a.analyze()
	for i := range out {
		out[i] = !a.failed[i]
	}
	return out
}

type analyzer struct {
	*Prover
	fn         *ssa.Function
	own        *contract.Contract // nil for closures
	noPanic    bool
	terminates bool
	noOverflow bool
	refine     bool // prove the Where of each refined value fn makes
	vacuity    bool // report a Requires or Assume that can never hold
	rejected   map[hypKey]bool
	// rejectedMods holds the loop congruences that a back edge broke.
	rejectedMods map[modKey]bool
	mods         []int64      // what moduli returns, once computed
	tracked      []*ssa.Alloc // what trackedVars returns, once computed
	stored       []*memLoc    // what storedFields returns, once computed
	// The bound from the entry edges can be too tight to be inductive, as
	// i <= len(xs) - 201 is when len(xs) is 200 and i starts at -1. When a
	// back edge breaks it, the hypothesis is left out for one run, in which
	// probing measures what the back edges keep without it, and then
	// widened to that, which is weaker, so the entry edges still keep it.
	probing map[hypKey]bool
	widened map[hypKey]int64
	probes  []hyp // this run's hypotheses left out, with their entry bound
	// Each hypothesis is probed at most once, in at most MaxProbeRuns runs:
	// an inner loop's widening can make an outer loop's bound break only in
	// a later run, because until then the edge it is checked on was
	// infeasible.
	probed     map[hypKey]bool
	probeRuns  int
	mem        *memory
	frozenVars map[*ssa.Alloc]ssa.Value
	// sameOp maps an integer operation to an earlier one that dominates it
	// and computes the same value, as two uses of i+1 do.
	sameOp map[*ssa.BinOp]*ssa.BinOp
	// callDepth counts the method contracts being read for calls in
	// predicates; calls inside them aren't read.
	callDepth int

	// State of one run over the function.
	// global holds facts about values, filed under the block that defines
	// them. A fact holds only where its block dominates: elsewhere a value it
	// mentions may come from another loop iteration, or not exist yet.
	global map[*ssa.BasicBlock]*facts
	// local holds the facts that each analyzed block's instructions establish
	// for the code after them, such as an index that didn't panic.
	local map[*ssa.BasicBlock]facts
	// bigSpans holds constant bounds proved by overflow analysis that don't
	// fit int64, such as math.MaxUint64 - d.
	bigSpans map[term]span
	hyps     []hyp
	modHyps  []modHyp
	diags    []Diag
	// failed lists the indexes of own's Ensures that failed on a return.
	failed map[int]bool
	// lastFailed says that the last everyCase failed, lastSplitCut that it
	// had dropped disjunctions at MaxSplit, and lastLoopCut the header of a
	// loop in loopCut whose value its goal depends on. An instruction's
	// findings follow the check they are about.
	lastFailed, lastSplitCut bool
	lastLoopCut              *ssa.BasicBlock
	// loopCut maps a loop value to its loop's header when a bound on it that
	// a back edge broke was rejected because the probe runs ran out, not
	// because the back edges keep no bound. It lasts across runs, as
	// rejected does.
	loopCut map[ref]*ssa.BasicBlock
}

// MaxProbeRuns bounds the runs that probe hypotheses, so a function is
// analyzed a bounded number of extra times.
//
// Tests change it, as they do MaxSplit.
var MaxProbeRuns = 3

// A hyp is an inductive loop bound on a phi: phi - y <= c, or y - phi <= c for
// a lower bound. It holds on entry to the loop by construction and is assumed
// for the loop body. If a back edge doesn't keep it, it is rejected and the
// function analyzed again without it.
type hyp struct {
	key   hypKey
	c     int64
	backs []int
}

// A modHyp is an inductive loop congruence: phi ≡ r (mod m). Like a hyp, it
// holds on entry and is assumed for the body, and it is rejected if a back
// edge doesn't keep it.
type modHyp struct {
	key   modKey
	backs []int
}

type modKey struct {
	phi  merge
	m, r int64
}

type hypKey struct {
	phi   merge
	y     term
	upper bool
}

func (a *analyzer) analyze() []Diag {
	if !a.needed() {
		return nil
	}
	order := reversePostorder(a.fn)
	a.mem = newMemory(order, a.isPredFn, func(common *ssa.CallCommon) bool {
		if e, ok := a.cres.FuncEffects(common.Value); ok {
			return e&contract.NoWrite != 0
		}
		if common.IsInvoke() {
			c := a.contractOf(common)
			return c != nil && c.Effects&contract.NoWrite != 0
		}
		if callee := common.StaticCallee(); callee != nil {
			if obj, ok := callee.Object().(*types.Func); ok {
				return a.inf.NoWrite(obj)
			}
		}
		return false
	})
	a.mem.canon, a.mem.exists = a.canon, a.exists
	a.frozenVars = map[*ssa.Alloc]ssa.Value{}
	a.number(order)
	a.mem.targets, a.mem.origin = nil, nil // named before number was done
	if a.own != nil && len(a.own.Ensures) > 0 && (a.fn.Recover != nil || hasDefer(a.fn)) {
		return []Diag{{a.fn.Pos(), "cannot check Ensures in a function with defer, which may change its results"}}
	}
	var vacuous []Diag
	for run := 0; ; run++ {
		a.global = map[*ssa.BasicBlock]*facts{}
		a.local = map[*ssa.BasicBlock]facts{}
		a.bigSpans = map[term]span{}
		a.hyps = nil
		a.modHyps = nil
		a.probes = nil
		a.diags = nil
		a.failed = nil
		if a.own != nil {
			for i, p := range a.own.Requires {
				a.apply(a.at(a.fn.Blocks[0]), p, a.paramSlot, a.mem.entry)
				// The entry's facts are only the Requires so far, and the
				// loop hypotheses of later runs don't change them.
				if run == 0 && a.vacuity && vacuous == nil && a.impossible(*a.at(a.fn.Blocks[0])) {
					also := ""
					if i > 0 {
						also = " together with the preconditions before it"
					}
					vacuous = append(vacuous, Diag{RequiresPos(a.fn, i), fmt.Sprintf("precondition %s can never hold%s, so no caller can call %s and the checks in it prove nothing", p.Src, also, a.fn.Name())})
				}
			}
		}
		for _, b := range order {
			a.block(b)
		}
		if modsHeld := a.validateMods(); a.validate() && modsHeld {
			break
		}
	}
	if a.terminates {
		a.loopsEnd(order)
	}
	var out []Diag
	seen := map[Diag]bool{}
	for _, d := range append(vacuous, a.diags...) {
		if !seen[d] {
			seen[d] = true
			out = append(out, d)
		}
	}
	return out
}

// number maps each integer operation to an earlier one with the same
// operator and operand values whose block dominates it, if there is one. Go's
// integer operations are deterministic, wrapping included, so the two give
// the same value, and facts about the earlier one, such as a bounds check on
// i+1, hold for the later one. Operands are compared as the prover reads
// them, so a field read in another memory state is another operand. order is
// reverse postorder, which visits a dominator before what it dominates.
func (a *analyzer) number(order []*ssa.BasicBlock) {
	// go/ssa makes a new constant for each use, so constants compare by
	// value.
	type operand struct {
		r ref
		c string
	}
	type key struct {
		op   token.Token
		x, y operand
		t    types.Type
	}
	opnd := func(v ssa.Value) operand {
		if c, ok := v.(*ssa.Const); ok && c.Value != nil {
			return operand{c: c.Value.ExactString()}
		}
		return operand{r: a.canon(v)}
	}
	a.sameOp = map[*ssa.BinOp]*ssa.BinOp{}
	seen := map[key][]*ssa.BinOp{}
	for _, b := range order {
		for _, instr := range b.Instrs {
			v, ok := instr.(*ssa.BinOp)
			if !ok || !isInteger(v.Type()) {
				continue
			}
			x, y := opnd(v.X), opnd(v.Y)
			keys := []key{{v.Op, x, y, v.Type()}}
			switch v.Op {
			case token.ADD, token.MUL, token.AND, token.OR, token.XOR:
				keys = append(keys, key{v.Op, y, x, v.Type()})
			}
		find:
			for _, k := range keys {
				for _, w := range seen[k] {
					if w.Block().Dominates(b) {
						a.sameOp[v] = w
						break find
					}
				}
			}
			if a.sameOp[v] == nil {
				seen[keys[0]] = append(seen[keys[0]], v)
			}
		}
	}
}

// needed reports whether the function has anything to prove.
func (a *analyzer) needed() bool {
	if a.noPanic || a.terminates || a.noOverflow || (a.own != nil && len(a.own.Ensures) > 0) {
		return true
	}
	for _, b := range a.fn.Blocks {
		for _, instr := range b.Instrs {
			if a.refine {
				if c, _ := a.refinedConst(instr); c != nil {
					return true
				}
				if _, rf := a.makesRefined(instr); rf != nil {
					return true
				}
				if n, _ := a.pointerConv(instr); n != nil {
					return true
				}
			}
			if call, ok := instr.(ssa.CallInstruction); ok {
				if c := a.contractOf(call.Common()); c != nil && len(c.Requires) > 0 {
					return true
				}
			}
		}
	}
	return false
}

// at returns the facts filed under b.
func (a *analyzer) at(b *ssa.BasicBlock) *facts {
	f := a.global[b]
	if f == nil {
		f = &facts{}
		a.global[b] = f
	}
	return f
}

func (a *analyzer) contractOf(common *ssa.CallCommon) *contract.Contract {
	if common.IsInvoke() {
		return a.cres.Contracts[common.Method.Origin()]
	}
	callee := common.StaticCallee()
	if callee == nil {
		return nil
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return nil
	}
	return a.cres.Contracts[obj.Origin()]
}

// report records a finding at instr. When the check it follows failed only
// after a limit dropped facts, the finding says so, since the obligation may
// still hold.
func (a *analyzer) report(instr ssa.Instruction, format string, args ...any) {
	pos := instr.Pos()
	if !pos.IsValid() {
		pos = a.fn.Pos()
	}
	msg := fmt.Sprintf(format, args...)
	if a.lastFailed {
		if a.lastSplitCut {
			msg += fmt.Sprintf(" (the prover set aside some branch conditions past its limit of %d cases, so this may still hold)", MaxSplit)
		} else if h := a.lastLoopCut; h != nil {
			msg += fmt.Sprintf(" (the prover stopped refining the bounds of the loop at line %d after %d passes, so this may still hold)", a.pass.Fset.Position(loopPos(h, a.fn)).Line, MaxProbeRuns)
		}
	}
	a.lastFailed = false
	a.diags = append(a.diags, Diag{pos, msg})
}

// cutLoop returns the header of a loop in loopCut whose value is one of
// terms, or one fact in ctx away from one, as j is from i after j := i + 1.
// It returns nil when there is none.
func (a *analyzer) cutLoop(ctx facts, terms []term) *ssa.BasicBlock {
	if len(a.loopCut) == 0 {
		return nil
	}
	for _, t := range terms {
		if h := a.loopCut[t.r]; h != nil {
			return h
		}
	}
	for _, d := range ctx.diffs {
		for _, t := range terms {
			if d.x == t || d.y == t {
				if h := a.loopCut[d.x.r]; h != nil {
					return h
				}
				if h := a.loopCut[d.y.r]; h != nil {
					return h
				}
			}
		}
	}
	return nil
}

// ctx returns the facts that hold in b after the instructions whose facts are
// in cur.
func (a *analyzer) ctx(b *ssa.BasicBlock, cur facts) facts {
	var f facts
	for d := b; d != nil; d = d.Idom() {
		if g := a.global[d]; g != nil {
			f.concat(*g)
		}
		if d != b {
			f.concat(a.local[d])
		}
		if len(d.Preds) == 1 {
			p := d.Preds[0]
			if br, ok := p.Instrs[len(p.Instrs)-1].(*ssa.If); ok && p.Succs[0] != p.Succs[1] {
				a.cond(&f, br.Cond, p.Succs[0] == d)
			}
		} else if len(d.Preds) >= 2 && len(d.Preds) <= 4 && d.Idom() != nil {
			if alts, ok := a.joinConds(d, d.Idom(), 4); ok && len(alts) > 0 && len(alts) <= 4 {
				f.ors = append(f.ors, alts)
			}
		}
	}
	f.concat(cur)
	return f
}

// joinConds collects the alternative branch-condition sets along the acyclic
// paths from idom to the small merge block d, returning false if any path is a
// loop back edge, carries no conditions, or the alternatives exceed 4.
func (a *analyzer) joinConds(d, idom *ssa.BasicBlock, depth int) ([]facts, bool) {
	if depth <= 0 || len(d.Preds) < 2 || len(d.Preds) > 4 {
		return nil, false
	}
	for _, p := range d.Preds {
		if d.Dominates(p) {
			return nil, false
		}
	}
	var alts []facts
	for _, p := range d.Preds {
		ps, ok := a.pathConds(p, d, idom, depth-1)
		if !ok || len(ps) == 0 {
			return nil, false
		}
		for _, alt := range ps {
			if len(alt.diffs) == 0 && len(alt.nonNil) == 0 && len(alt.isNil) == 0 && len(alt.mods) == 0 && len(alt.ors) == 0 {
				return nil, false
			}
			cs, _ := alt.cases()
			alts = append(alts, cs...)
			if len(alts) > 4 {
				return nil, false
			}
		}
	}
	return alts, true
}

// pathConds collects the branch conditions along the short acyclic paths from
// idom to p and across the edge p -> target.
func (a *analyzer) pathConds(p, target, idom *ssa.BasicBlock, depth int) ([]facts, bool) {
	var edge facts
	cur, next := p, target
	for step := 0; step < 4; step++ {
		if br, ok := cur.Instrs[len(cur.Instrs)-1].(*ssa.If); ok && cur.Succs[0] != cur.Succs[1] {
			a.cond(&edge, br.Cond, cur.Succs[0] == next)
		}
		if cur == idom {
			return []facts{edge}, true
		}
		if len(cur.Preds) == 1 {
			next, cur = cur, cur.Preds[0]
			continue
		}
		if sub, ok := a.joinConds(cur, idom, depth); ok {
			for i := range sub {
				sub[i].concat(edge)
			}
			return sub, true
		}
		break
	}
	return []facts{edge}, true
}

// edge returns the facts that hold on the edge from pred to b: those at the
// end of pred, and the condition of the branch that takes the edge. A loop
// that go/ssa rotates, as it does for range over an integer, tests its
// condition on the back edge into a header with two predecessors, where ctx
// doesn't apply it.
func (a *analyzer) edge(pred, b *ssa.BasicBlock) facts {
	f := a.ctx(pred, a.local[pred])
	if br, ok := pred.Instrs[len(pred.Instrs)-1].(*ssa.If); ok && pred.Succs[0] != pred.Succs[1] {
		a.cond(&f, br.Cond, pred.Succs[0] == b)
	}
	return f
}

// cond adds what it means for v to be the given boolean.
func (a *analyzer) cond(f *facts, v ssa.Value, val bool) {
	switch v := v.(type) {
	case *ssa.UnOp:
		if v.Op == token.NOT {
			a.cond(f, v.X, !val)
			return
		}
	case *ssa.BinOp:
		a.compare(f, v, val)
		return
	case *ssa.Extract:
		// The ok of a range loop's next is true only while a map or
		// string has an element left: a nil map has none, and a string
		// can't change.
		next, ok := v.Tuple.(*ssa.Next)
		if !ok || v.Index != 0 || !val {
			break
		}
		if rng, ok := next.Iter.(*ssa.Range); ok {
			if next.IsString {
				if l, ok := a.lenOf(rng.X, contract.Len); ok {
					f.le(lin{zero, 1}, l, 0)
				}
			} else {
				f.nonNil = append(f.nonNil, a.canon(rng.X))
			}
		}
	}
	// Any other bool, such as a result or a parameter, is 1 or 0.
	if b, ok := a.lin(v); ok {
		if val {
			f.le(lin{zero, 1}, b, 0)
		} else {
			f.le(b, lin{zero, 0}, 0)
		}
	}
}

func (a *analyzer) compare(f *facts, v *ssa.BinOp, val bool) {
	op := v.Op
	if !val {
		op = map[token.Token]token.Token{
			token.LSS: token.GEQ, token.GEQ: token.LSS, token.GTR: token.LEQ,
			token.LEQ: token.GTR, token.EQL: token.NEQ, token.NEQ: token.EQL,
		}[op]
	}
	if op == token.NEQ || op == token.EQL {
		for _, pair := range [][2]ssa.Value{{v.X, v.Y}, {v.Y, v.X}} {
			if c, ok := pair[1].(*ssa.Const); ok && c.IsNil() {
				if op == token.NEQ {
					f.nonNil = append(f.nonNil, a.canon(pair[0]))
				} else {
					f.isNil = append(f.isNil, a.canon(pair[0]))
				}
			}
		}
		if b, ok := v.X.Type().Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
			if lx, ok1 := a.lenOf(v.X, contract.Len); ok1 {
				if ly, ok2 := a.lenOf(v.Y, contract.Len); ok2 {
					if op == token.EQL {
						f.eq(lx, ly)
					} else if lx.t == zero && lx.k == 0 {
						f.le(lin{zero, 1}, ly, 0)
					} else if ly.t == zero && ly.k == 0 {
						f.le(lin{zero, 1}, lx, 0)
					}
				}
			}
		}
	}
	if op == token.EQL {
		a.remainder(f, v.X, v.Y)
		a.remainder(f, v.Y, v.X)
	}
	x, ok1 := a.lin(v.X)
	y, ok2 := a.lin(v.Y)
	if !ok1 || !ok2 {
		return
	}
	switch op {
	case token.LSS:
		f.le(x, y, -1)
	case token.LEQ:
		f.le(x, y, 0)
	case token.GTR:
		f.le(y, x, -1)
	case token.GEQ:
		f.le(y, x, 0)
	case token.EQL:
		f.eq(x, y)
	case token.NEQ:
		var lt, gt facts
		lt.le(x, y, -1)
		gt.le(y, x, -1)
		// No value is below math.MinInt64, so x != MinInt64 leaves only x
		// above it, though x < MinInt64 has no constant to state it.
		minInt := func(l lin) bool { return l.t == zero && l.k == math.MinInt64 }
		switch {
		case len(lt.diffs) > 0 && len(gt.diffs) > 0:
			f.ors = append(f.ors, []facts{lt, gt})
		case minInt(y) && x.k == 0:
			f.concat(gt)
		case minInt(x) && y.k == 0:
			f.concat(lt)
		}
	}
}

// remainder adds what rem == r means when rem is x % m for constants m >= 2
// and r: x ≡ r (mod m), and x has the sign of a nonzero r.
func (a *analyzer) remainder(f *facts, rem, r ssa.Value) {
	b, ok := rem.(*ssa.BinOp)
	if !ok || b.Op != token.REM || !isInteger(b.Type()) {
		return
	}
	m, k := a.constOf(b.Y), a.constOf(r)
	if m == nil || k == nil || *m < 2 || *m > 1<<60 || *k <= -*m || *k >= *m {
		return
	}
	x, ok := a.lin(b.X)
	if !ok {
		return
	}
	f.mod(x, *m, residue(*k, *m))
	switch {
	case *k > 0:
		f.le(lin{zero, 0}, x, 0)
	case *k < 0:
		f.le(x, lin{zero, 0}, 0)
	}
}

// multiple records what wrapCongruence finds for v.
func (a *analyzer) multiple(v *ssa.BinOp) {
	if m, r, ok := a.wrapCongruence(v, 3); ok {
		if l, ok := a.lin(v); ok {
			a.at(v.Block()).mod(l, m, r)
		}
	}
}

// wrapCongruence returns m and r such that v ≡ r (mod m): for a product or
// left shift by a constant, m is the constant's power-of-two factor and r is
// 0, and adding or subtracting a constant moves r. m divides the range of
// v's type, so this holds even when v wraps.
func (a *analyzer) wrapCongruence(v ssa.Value, depth int) (int64, int64, bool) {
	b, ok := v.(*ssa.BinOp)
	if !ok || depth == 0 || !isInteger(b.Type()) {
		return 0, 0, false
	}
	var zeros int
	switch b.Op {
	case token.MUL:
		c := a.constOf(b.Y)
		if c == nil {
			c = a.constOf(b.X)
		}
		if c == nil || *c == 0 {
			return 0, 0, false
		}
		zeros = bits.TrailingZeros64(uint64(*c))
	case token.SHL:
		c := a.constOf(b.Y)
		if c == nil || *c <= 0 || *c >= 64 {
			return 0, 0, false
		}
		zeros = int(*c)
	case token.ADD, token.SUB:
		x, c := b.X, a.constOf(b.Y)
		if c == nil && b.Op == token.ADD {
			x, c = b.Y, a.constOf(b.X)
		}
		if c == nil {
			return 0, 0, false
		}
		m, r, ok := a.wrapCongruence(x, depth-1)
		if !ok {
			return 0, 0, false
		}
		k := *c % m
		if b.Op == token.SUB {
			k = -k
		}
		return m, residue(r+k, m), true
	default:
		return 0, 0, false
	}
	width := int(8 * a.pass.TypesSizes.Sizeof(b.Type()))
	zeros = min(zeros, width-1, 60)
	if zeros < 1 {
		return 0, 0, false
	}
	return 1 << zeros, 0, true
}

// everyCase reports whether ok holds in every case of ctx that its facts
// don't rule out.
//
// It records whether it failed, and whether it had dropped disjunctions at
// MaxSplit, so that a finding reported for the failure can say that the
// prover gave up rather than found a case where the goal fails.
func (a *analyzer) everyCase(ctx facts, terms []term, ok func(f facts, s *solved) bool) bool {
	cases, dropped := ctx.cases()
	for _, f := range cases {
		s := solve(f, a.pass.TypesSizes, a.cres.Refinement, terms...)
		if s.infeasible || a.nilContradiction(f, s) {
			continue
		}
		if !ok(f, s) {
			a.lastFailed, a.lastSplitCut, a.lastLoopCut = true, dropped, a.cutLoop(ctx, terms)
			return false
		}
	}
	a.lastFailed, a.lastSplitCut, a.lastLoopCut = false, false, nil
	return true
}

// nilContradiction reports whether facts say that a value which is not nil
// is nil.
func (a *analyzer) nilContradiction(f facts, s *solved) bool {
	for _, r := range f.isNil {
		if a.nonNil(f, s, r) {
			return true
		}
	}
	return false
}

// canon returns what a value is, seeing through type changes, conversions that
// keep the value, and reads of struct fields and memory.
func (a *analyzer) canon(v ssa.Value) ref {
	for {
		switch x := v.(type) {
		case *ssa.ChangeType:
			v = x.X
			continue
		case *ssa.Convert:
			if contract.Lossless(x.X.Type(), x.Type(), a.pass.TypesSizes) {
				v = x.X
				continue
			}
		case *ssa.UnOp:
			if alloc, ok := a.isTracked(x.X); ok && x.Op == token.MUL {
				if r, ok := a.varBefore(alloc, x); ok {
					return r
				}
				return ref{v: v}
			}
			if x.Op == token.MUL {
				if r, ok := a.read(x.X, a.mem.before[x], x.Type()); ok {
					return r
				}
			}
		case *ssa.Field:
			return a.mem.loc(a.canon(x.X), []int{x.Field}, immutable, x.Type())
		case *ssa.Index:
			return a.mem.index(a.canon(x.X), a.canon(x.Index), immutable, x.Type())
		case *ssa.Call:
			if pc := a.pureCall(x); pc != nil {
				return pc.result
			}
		case *ssa.BinOp:
			if w := a.sameOp[x]; w != nil {
				v = w
				continue
			}
		}
		return ref{v: v}
	}
}

// read returns what a load from addr reads in memory state ver. A variable
// that is assigned once and never written through its address reads as the
// value it was assigned; go/ssa keeps the variables that predicates capture in
// memory. Stores to other local variables don't start memory states, so reads
// of those have no name beyond the load itself, and read returns false.
func (a *analyzer) read(addr ssa.Value, ver memVer, typ types.Type) (ref, bool) {
	addr, seg := fieldPath(addr)
	if alloc, ok := addr.(*ssa.Alloc); ok {
		if v := a.frozen(alloc); v != nil {
			return a.mem.loc(a.canon(v), seg, immutable, typ), true
		}
		if ssavars.LocalVar(alloc, a.isPredFn) {
			return ref{}, false
		}
	}
	if ia, ok := addr.(*ssa.IndexAddr); ok {
		elem := ia.Type().(*types.Pointer).Elem()
		base := a.mem.index(a.canon(ia.X), a.canon(ia.Index), ver, elem)
		return a.mem.loc(base, seg, immutable, typ), true
	}
	return a.mem.loc(a.canon(addr), seg, ver, typ), true
}

// frozen returns the value of a local variable that is stored exactly once,
// where it is declared, and only read after that.
func (a *analyzer) frozen(alloc *ssa.Alloc) ssa.Value {
	v, ok := a.frozenVars[alloc]
	if !ok {
		v = ssavars.Frozen(alloc, a.isPredFn)
		a.frozenVars[alloc] = v
	}
	return v
}

func (a *analyzer) isPredFn(fn *ssa.Function) bool {
	lit, ok := fn.Syntax().(*ast.FuncLit)
	return ok && a.cres.Predicates[lit]
}

// lin reads an integer value as a term plus a constant.
func (a *analyzer) lin(v ssa.Value) (lin, bool) {
	return a.linRef(a.canon(v))
}

func (a *analyzer) linRef(r ref) (lin, bool) {
	if !isInteger(r.typ()) && !isBool(r.typ()) {
		return lin{}, false
	}
	if r.m != nil && r.m.offset {
		l, ok := a.linRef(r.m.base)
		if !ok {
			return lin{}, false
		}
		return l.plus(r.m.off)
	}
	switch v := r.v.(type) {
	case *ssa.Const:
		if v.Value == nil {
			return lin{zero, 0}, true
		}
		if v.Value.Kind() == constant.Bool {
			// A bool is the integer 1 when true and 0 when false.
			if constant.BoolVal(v.Value) {
				return lin{zero, 1}, true
			}
			return lin{zero, 0}, true
		}
		n, ok := constant.Int64Val(constant.ToInt(v.Value))
		return lin{zero, n}, ok
	case *ssa.Call:
		if b, ok := v.Call.Value.(*ssa.Builtin); ok {
			switch b.Name() {
			case "len":
				if l, ok := a.lenOf(v.Call.Args[0], contract.Len); ok {
					return l, true
				}
			case "cap":
				if l, ok := a.lenOf(v.Call.Args[0], contract.Cap); ok {
					return l, true
				}
			}
		}
	}
	return lin{term{contract.Value, r}, 0}, true
}

func (a *analyzer) lenOf(v ssa.Value, kind contract.AtomKind) (lin, bool) {
	return a.lenRef(a.canon(v), kind)
}

// lenRef returns len or cap of a string, slice, array or pointer to an array.
func (a *analyzer) lenRef(r ref, kind contract.AtomKind) (lin, bool) {
	t := r.typ().Underlying()
	if p, ok := t.(*types.Pointer); ok {
		// len and cap see through a pointer to an array, and nothing else.
		a, ok := p.Elem().Underlying().(*types.Array)
		if !ok {
			return lin{}, false
		}
		t = a
	}
	if conv, ok := r.v.(*ssa.Convert); ok && kind == contract.Len && bytesOrString(conv.X.Type()) && bytesOrString(conv.Type()) {
		// Converting between string and []byte copies the bytes.
		return a.lenOf(conv.X, contract.Len)
	}
	c, isConst := r.v.(*ssa.Const)
	switch t := t.(type) {
	case *types.Array:
		return lin{zero, t.Len()}, true
	case *types.Basic:
		if t.Info()&types.IsString == 0 || kind != contract.Len {
			return lin{}, false
		}
		if isConst {
			return lin{zero, int64(len(constant.StringVal(c.Value)))}, true
		}
	case *types.Slice:
		if isConst && c.IsNil() {
			return lin{zero, 0}, true
		}
	case *types.Interface:
		if _, ok := types.Unalias(r.typ()).(*types.TypeParam); !ok || !lenTypeSet(t, kind) {
			return lin{}, false
		}
	default:
		return lin{}, false
	}
	return lin{term{kind, r}, 0}, true
}

// lenTypeSet reports whether every type in t's type set has a dynamic length
// (slices, or strings for Len), as for constraints like S ~[]E.
func lenTypeSet(t types.Type, kind contract.AtomKind) bool {
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return true
	case *types.Basic:
		return u.Info()&types.IsString != 0 && kind == contract.Len
	case *types.Union:
		for term := range u.Terms() {
			if !lenTypeSet(term.Type(), kind) {
				return false
			}
		}
		return u.Len() > 0
	case *types.Interface:
		for e := range u.EmbeddedTypes() {
			if lenTypeSet(e, kind) {
				return true
			}
		}
	}
	return false
}

// path returns the field at a predicate's path from cur, read in state ver.
// Each pointer along the way starts a new read, as a selector does.
func (a *analyzer) path(cur ref, path []int, ver memVer) (ref, bool) {
	if len(path) == 0 {
		return cur, true
	}
	t := cur.typ()
	var base ref
	var seg []int
	addressed := false
	state := func() memVer {
		if addressed {
			return ver
		}
		return immutable
	}
	for n, idx := range path {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			if n > 0 {
				cur = a.mem.loc(base, seg, state(), t)
			}
			base, seg, addressed, t = cur, nil, true, p.Elem()
		} else if n == 0 {
			base = cur
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok || idx >= st.NumFields() {
			return ref{}, false
		}
		seg = append(seg, idx)
		t = st.Field(idx).Type()
	}
	return a.mem.loc(base, seg, state(), t), true
}

// A slotRef reads a predicate's slot as what a fact talks about.
type slotRef func(contract.Slot) (ref, bool)

// refs reads slots as the values that slot gives them.
func (a *analyzer) refs(slot func(contract.Slot) ssa.Value) slotRef {
	return func(s contract.Slot) (ref, bool) {
		v := slot(s)
		if v == nil {
			return ref{}, false
		}
		return a.canon(v), true
	}
}

// atom reads at in state ver. A Call atom also comes back as the call it
// reads, whose method's own contract the caller has to take into account.
func (a *analyzer) atom(at contract.Atom, slot slotRef, ver memVer) (lin, *predCall, bool) {
	if at.Kind == contract.Zero {
		return lin{zero, 0}, nil, true
	}
	v, ok := slot(at.Slot)
	if !ok {
		return lin{}, nil, false
	}
	r, ok := a.path(v, at.Path, ver)
	if !ok {
		return lin{}, nil, false
	}
	switch at.Kind {
	case contract.Value:
		l, ok := a.linRef(r)
		return l, nil, ok
	case contract.Call:
		pc, ok := a.callAtom(r, at, slot, ver)
		if !ok {
			return lin{}, nil, false
		}
		l, ok := a.linRef(pc.result)
		return l, pc, ok
	}
	l, ok := a.lenRef(r, at.Kind)
	return l, nil, ok
}

// conj returns a conjunction's facts read in memory state ver, and whether
// every part of it could be read. A part may mention a value that doesn't exist
// here, such as an unused result.
//
// The bounds also come back as goals. Facts drop a trivial bound between a
// term and itself, which only weakens them. A goal like len(xs) - len(xs) <= -1
// is false, so goals keep every bound.
//
// It also returns the method calls the conjunction reads.
func (a *analyzer) conj(c contract.Conj, slot slotRef, ver memVer) (facts, []goal, []*predCall, bool) {
	var f facts
	var goals []goal
	var calls []*predCall
	all := true
	for _, d := range c.Diffs {
		x, cx, ok1 := a.atom(d.X, slot, ver)
		y, cy, ok2 := a.atom(d.Y, slot, ver)
		if ok1 && ok2 {
			f.le(x, y, d.C)
			goals = append(goals, goal{x, y, d.C})
			for _, pc := range []*predCall{cx, cy} {
				if pc != nil {
					calls = append(calls, pc)
				}
			}
		} else {
			all = false
		}
	}
	for _, m := range c.Mods {
		x, cx, ok := a.atom(m.X, slot, ver)
		if !ok || cx != nil {
			all = false
			continue
		}
		if x.t == zero && residue(m.R-x.k%m.M, m.M) != 0 {
			// A constant with another remainder: false as a fact and
			// as a goal.
			f.le(lin{zero, 1}, lin{zero, 0}, 0)
			goals = append(goals, goal{lin{zero, 1}, lin{zero, 0}, 0})
			continue
		}
		f.mod(x, m.M, m.R)
	}
	for _, n := range c.Nils {
		r, ok := slot(n.Slot)
		if ok {
			r, ok = a.path(r, n.Path, ver)
		}
		switch {
		case !ok:
			all = false
		case n.IsNil:
			f.isNil = append(f.isNil, r)
		default:
			f.nonNil = append(f.nonNil, r)
		}
	}
	return f, goals, calls, all
}

// apply adds a predicate's facts, read in memory state ver. Dropping a part
// of a conjunction only weakens it, but dropping a case of a disjunction would
// strengthen it, so a disjunction with a part that can't be read is dropped
// whole.
func (a *analyzer) apply(f *facts, p contract.Pred, slot func(contract.Slot) ssa.Value, ver memVer) {
	a.applyRef(f, p, a.refs(slot), ver)
}

func (a *analyzer) applyRef(f *facts, p contract.Pred, slot slotRef, ver memVer) {
	if len(p.Cases) == 1 {
		g, _, calls, _ := a.conj(p.Cases[0], slot, ver)
		a.callFacts(&g, calls)
		f.concat(g)
		return
	}
	var alts []facts
	for _, c := range p.Cases {
		g, _, calls, all := a.conj(c, slot, ver)
		if !all {
			return
		}
		a.callFacts(&g, calls)
		alts = append(alts, g)
	}
	f.ors = append(f.ors, alts)
}

// proves reports whether a predicate holds in ctx, reading memory in state
// ver: in every case of ctx, one of the predicate's cases holds.
//
// A case that calls a method holds only where the call is valid: the
// method's Requires hold, and its receiver isn't nil when the call
// dereferences it. Then its Ensures hold too, which can help the case.
func (a *analyzer) proves(ctx facts, p contract.Pred, slot func(contract.Slot) ssa.Value, ver memVer) bool {
	type goalCase struct {
		nils  facts
		goals []goal
		calls []*predCall
	}
	var cases []goalCase
	var terms []term
	for _, c := range p.Cases {
		g, goals, calls, all := a.conj(c, a.refs(slot), ver)
		if !all {
			continue // a case that can't be read can't be proved
		}
		cases = append(cases, goalCase{g, goals, calls})
		for _, gl := range goals {
			terms = append(terms, gl.x.t, gl.y.t)
		}
		for _, m := range g.mods {
			terms = append(terms, m.t)
		}
		terms = append(terms, a.callTerms(calls)...)
	}
	return a.everyCase(ctx, terms, func(f facts, s *solved) bool {
		for _, c := range cases {
			if len(c.calls) == 0 {
				if a.holdsAll(f, s, c.goals, c.nils) {
					return true
				}
				continue
			}
			if !a.callsValid(f, s, c.calls) {
				continue
			}
			var g facts
			g.concat(f)
			a.callFacts(&g, c.calls)
			gs := solve(g, a.pass.TypesSizes, a.cres.Refinement, terms...)
			if gs.infeasible || a.nilContradiction(g, gs) || a.holdsAll(g, gs, c.goals, c.nils) {
				return true
			}
		}
		return false
	})
}

// holdsAll reports whether every goal, and every nil test and congruence in
// g, follows from f, solved as s.
func (a *analyzer) holdsAll(f facts, s *solved, goals []goal, g facts) bool {
	for _, gl := range goals {
		if !s.holds(gl.x, gl.y, gl.c) {
			return false
		}
	}
	for _, m := range g.mods {
		if !s.congruent(lin{m.t, 0}, m.m, m.r) {
			return false
		}
	}
	for _, r := range g.nonNil {
		if !a.nonNil(f, s, r) {
			return false
		}
	}
	for _, r := range g.isNil {
		if c, ok := r.v.(*ssa.Const); !(ok && c.IsNil()) && !slices.Contains(f.isNil, r) {
			return false
		}
	}
	return true
}

func (a *analyzer) nonNil(ctx facts, s *solved, r ref) bool {
	switch r.v.(type) {
	case *ssa.Alloc, *ssa.Global, *ssa.Function, *ssa.FieldAddr, *ssa.IndexAddr,
		*ssa.MakeMap, *ssa.MakeChan, *ssa.MakeClosure, *ssa.MakeInterface:
		return true
	case *ssa.FreeVar:
		// In a function literal, a free variable is the address of a
		// captured variable.
		return true
	}
	for _, n := range ctx.nonNil {
		if n == r {
			return true
		}
	}
	return s.infeasible
}

func (a *analyzer) paramSlot(s contract.Slot) ssa.Value {
	if s.Result || s.Index >= len(a.fn.Params) {
		return nil
	}
	return a.fn.Params[s.Index]
}

// goal is one bound to prove: x <= y + c.
type goal struct {
	x, y lin
	c    int64
}

// check proves goals in ctx, reporting msg if any fails, and returns them as
// facts for the code that runs after the instruction.
func (a *analyzer) check(ctx facts, instr ssa.Instruction, msg string, goals ...goal) facts {
	var post facts
	var terms []term
	for _, g := range goals {
		post.le(g.x, g.y, g.c)
		terms = append(terms, g.x.t, g.y.t)
	}
	if a.noPanic && !a.everyCase(ctx, terms, func(_ facts, s *solved) bool {
		for _, g := range goals {
			if !s.holds(g.x, g.y, g.c) {
				return false
			}
		}
		return true
	}) {
		a.report(instr, "NoPanic: cannot prove %s", msg)
	}
	return post
}

// cannot reports, in a NoPanic function, a goal that the prover can't state
// because it doesn't model the values in it, such as a type parameter's.
func (a *analyzer) cannot(instr ssa.Instruction, msg string) facts {
	if a.noPanic {
		a.report(instr, "NoPanic: cannot prove %s", msg)
	}
	return facts{}
}

func (a *analyzer) checkNonNil(ctx facts, instr ssa.Instruction, v ssa.Value, what string) facts {
	r := a.canon(v)
	if a.noPanic && !a.provedNonNil(ctx, r) {
		a.report(instr, "NoPanic: cannot prove %s is not nil", what)
	}
	return facts{nonNil: []ref{r}}
}

// provedNonNil reports whether r is not nil in every case of ctx. Most
// pointers are not nil by construction or by a fact that holds in every
// case, which needs no solving.
func (a *analyzer) provedNonNil(ctx facts, r ref) bool {
	if a.nonNil(ctx, &solved{}, r) {
		return true
	}
	return a.everyCase(ctx, nil, func(f facts, s *solved) bool { return a.nonNil(f, s, r) })
}

func (a *analyzer) block(b *ssa.BasicBlock) {
	var local facts
	a.phis(b)
	for _, instr := range b.Instrs {
		a.lastFailed = false
		ctx := func() facts { return a.ctx(b, local) }
		switch i := instr.(type) {
		case *ssa.BinOp:
			a.binOp(ctx, i, &local)
		case *ssa.Convert:
			if isInteger(i.X.Type()) && isInteger(i.Type()) && !contract.Lossless(i.X.Type(), i.Type(), a.pass.TypesSizes) {
				if x, ok := a.lin(i.X); ok {
					lo, hi := a.typeRange(i.Type())
					if a.everyCase(ctx(), []term{x.t}, func(_ facts, s *solved) bool {
						return a.spanOf(s, x, i.X.Type()).within(lo, hi)
					}) {
						a.at(b).eq(lin{term{contract.Value, a.canon(i)}, 0}, x)
					}
				}
			}
		case *ssa.IndexAddr:
			if _, ok := i.X.Type().Underlying().(*types.Pointer); ok {
				local.concat(a.checkNonNil(ctx(), i, i.X, "pointer to array"))
			}
			local.concat(a.index(ctx(), i, i.X, i.Index))
		case *ssa.Index:
			local.concat(a.index(ctx(), i, i.X, i.Index))
		case *ssa.Slice:
			if _, ok := i.X.Type().Underlying().(*types.Pointer); ok {
				local.concat(a.checkNonNil(ctx(), i, i.X, "pointer to array"))
			}
			local.concat(a.slice(ctx(), i))
		case *ssa.UnOp:
			if i.Op == token.MUL {
				local.concat(a.checkNonNil(ctx(), i, i.X, "pointer"))
			}
		case *ssa.FieldAddr:
			local.concat(a.checkNonNil(ctx(), i, i.X, "pointer to struct"))
		case *ssa.Store:
			cx := ctx()
			local.concat(a.checkNonNil(cx, i, i.Addr, "pointer"))
			// After the store, a read of the same place sees the value.
			r, known := a.read(i.Addr, a.mem.after(i), i.Val.Type())
			if !known {
				break
			}
			if x, ok := a.linRef(r); ok {
				if v, ok := a.lin(i.Val); ok {
					local.eq(x, v)
				}
			}
			for _, kind := range []contract.AtomKind{contract.Len, contract.Cap} {
				x, ok1 := a.lenRef(r, kind)
				v, ok2 := a.lenOf(i.Val, kind)
				if ok1 && ok2 {
					local.eq(x, v)
				}
			}
			if a.provedNonNil(cx, a.canon(i.Val)) {
				local.nonNil = append(local.nonNil, r)
			}
		case *ssa.MapUpdate:
			local.concat(a.checkNonNil(ctx(), i, i.Map, "map"))
		case *ssa.Send:
			if a.noPanic {
				a.report(i, "NoPanic: a send panics if the channel is closed")
			}
		case *ssa.SliceToArrayPointer:
			n := i.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Array).Len()
			if l, ok := a.lenOf(i.X, contract.Len); ok {
				local.concat(a.check(ctx(), i, "the slice is long enough to convert", goal{lin{zero, n}, l, 0}))
			} else {
				a.cannot(i, "the slice is long enough to convert")
			}
			// Per the Go spec, (*[N]T)(s) returns nil only when s == nil, which
			// has len(s) == 0 and therefore panics for every N > 0.
			if n > 0 {
				local.nonNil = append(local.nonNil, ref{v: i})
			}
		case *ssa.MakeSlice:
			a.makeSlice(ctx(), i, &local)
		case *ssa.MakeChan:
			if s, ok := a.lin(i.Size); ok {
				local.concat(a.check(ctx(), i, "the channel size is not negative", goal{lin{zero, 0}, s, 0}))
			} else {
				a.cannot(i, "the channel size is not negative")
			}
		case *ssa.Return:
			a.ret(ctx(), i)
		}
		if call, ok := instr.(ssa.CallInstruction); ok {
			a.call(ctx, call, &local)
		}
		if a.refine {
			a.refinement(ctx, instr, &local)
		}
		if a.noOverflow {
			a.overflow(ctx, instr)
		}
	}
	a.local[b] = local
}

func (a *analyzer) index(ctx facts, instr ssa.Instruction, x, idx ssa.Value) facts {
	i, ok1 := a.lin(idx)
	l, ok2 := a.lenOf(x, contract.Len)
	if !ok1 || !ok2 {
		return a.cannot(instr, "the index is in range")
	}
	return a.check(ctx, instr, "the index is in range", goal{lin{zero, 0}, i, 0}, goal{i, l, -1})
}

func (a *analyzer) slice(ctx facts, s *ssa.Slice) facts {
	isString := false
	if b, ok := s.X.Type().Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
		isString = true
	}
	bound := func(v ssa.Value, def lin) (lin, bool) {
		if v == nil {
			return def, true
		}
		return a.lin(v)
	}
	length, ok1 := a.lenOf(s.X, contract.Len)
	capacity, ok2 := length, true
	if !isString {
		capacity, ok2 = a.lenOf(s.X, contract.Cap)
	}
	lo, ok3 := bound(s.Low, lin{zero, 0})
	hi, ok4 := bound(s.High, length)
	max, ok5 := bound(s.Max, capacity)
	if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 {
		return a.cannot(s, "the slice bounds are in range")
	}
	post := a.check(ctx, s, "the slice bounds are in range",
		goal{lin{zero, 0}, lo, 0}, goal{lo, hi, 0}, goal{hi, max, 0}, goal{max, capacity, 0})
	// The result's length is hi - lo, which is a difference constraint when
	// lo is a constant.
	if rl, ok := a.lenOf(s, contract.Len); ok && lo.t == zero {
		if h, ok := hi.plus(-lo.k); ok {
			a.at(s.Block()).eq(rl, h)
		}
		if rc, ok := a.lenOf(s, contract.Cap); ok && !isString {
			if m, ok := max.plus(-lo.k); ok {
				a.at(s.Block()).eq(rc, m)
			}
		}
	} else if ok {
		a.at(s.Block()).le(rl, hi, 0)
	}
	return post
}

func (a *analyzer) makeSlice(ctx facts, m *ssa.MakeSlice, local *facts) {
	l, ok1 := a.lin(m.Len)
	c, ok2 := a.lin(m.Cap)
	if !ok1 || !ok2 {
		a.cannot(m, "make's length and capacity are valid")
		return
	}
	local.concat(a.check(ctx, m, "make's length and capacity are valid", goal{lin{zero, 0}, l, 0}, goal{l, c, 0}))
	if rl, ok := a.lenOf(m, contract.Len); ok {
		a.at(m.Block()).eq(rl, l)
	}
	if rc, ok := a.lenOf(m, contract.Cap); ok {
		a.at(m.Block()).eq(rc, c)
	}
}

func (a *analyzer) binOp(ctx func() facts, v *ssa.BinOp, local *facts) {
	if !isInteger(v.Type()) && !isInteger(v.X.Type()) {
		// A type parameter may be an integer, whose division and shifts
		// panic, but the prover doesn't model its values.
		_, param := types.Unalias(v.Type()).(*types.TypeParam)
		switch v.Op {
		case token.QUO, token.REM:
			if param {
				a.cannot(v, "the divisor is not zero")
			}
		case token.SHL, token.SHR:
			if _, ok := types.Unalias(v.Y.Type()).(*types.TypeParam); ok {
				a.cannot(v, "the shift count is not negative")
			}
		}
		return
	}
	if isInteger(v.Type()) {
		a.multiple(v)
	}
	switch v.Op {
	case token.ADD, token.SUB:
		a.arith(ctx(), v)
	case token.AND, token.AND_NOT:
		a.bits(ctx(), v)
	case token.QUO, token.REM:
		y, ok := a.lin(v.Y)
		if !ok {
			a.cannot(v, "the divisor is not zero")
			return
		}
		if a.noPanic && !a.everyCase(ctx(), []term{y.t}, func(_ facts, s *solved) bool {
			return s.holds(lin{zero, 1}, y, 0) || s.holds(y, lin{zero, -1}, 0)
		}) {
			a.report(v, "NoPanic: cannot prove the divisor is not zero")
		}
		a.divide(ctx(), v, y)
	case token.SHL, token.SHR:
		if _, ok := types.Unalias(v.Y.Type()).(*types.TypeParam); ok {
			a.cannot(v, "the shift count is not negative")
		} else if b, ok := v.Y.Type().Underlying().(*types.Basic); ok && b.Info()&types.IsUnsigned == 0 {
			if y, ok := a.lin(v.Y); ok {
				local.concat(a.check(ctx(), v, "the shift count is not negative", goal{lin{zero, 0}, y, 0}))
			} else {
				a.cannot(v, "the shift count is not negative")
			}
		}
		if v.Op == token.SHR {
			a.bits(ctx(), v)
		}
	}
}

// bits bounds v = x & y, x &^ y or x >> y. A result with no bit that its
// nonnegative operand lacks lies between 0 and that operand: x & y for
// either, x &^ y and x >> y for x. x >> c by a constant is also at most x's
// constant upper bound shifted, as x >> 4 <= 15 for a byte. So a masked or
// shifted byte indexes a table of the right size.
func (a *analyzer) bits(ctx facts, v *ssa.BinOp) {
	x, ok1 := a.lin(v.X)
	y, ok2 := a.lin(v.Y)
	if !ok1 || !isInteger(v.Type()) {
		return
	}
	xpos, ypos := true, ok2 && v.Op == token.AND
	shift := a.constOf(v.Y)
	if v.Op != token.SHR || shift == nil || *shift < 0 || *shift > 63 {
		shift = nil
	}
	var hi int64
	hasHi := shift != nil
	a.everyCase(ctx, []term{x.t}, func(_ facts, s *solved) bool {
		xpos = xpos && s.holds(lin{zero, 0}, x, 0)
		if ypos {
			ypos = s.holds(lin{zero, 0}, y, 0)
		}
		if hasHi {
			b, ok := s.bound(x.t, zero)
			if ok {
				b, ok = add(b, x.k)
			}
			if hasHi = ok && b >= 0; hasHi {
				hi = max(hi, b>>*shift)
			}
		}
		return true
	})
	r := lin{term{contract.Value, a.canon(v)}, 0} // the same term as an identical earlier operation
	f := a.at(v.Block())
	if xpos {
		f.le(lin{zero, 0}, r, 0)
		f.le(r, x, 0)
		if hasHi {
			f.le(r, lin{zero, hi}, 0)
		}
	}
	if ypos {
		f.le(lin{zero, 0}, r, 0)
		f.le(r, y, 0)
	}
}

// divide bounds v = x / y or x % y when y >= 1. Go truncates toward zero, so
// x % y has the sign of x and is smaller than y in magnitude, and x / y lies
// between 0 and x when x >= 0. Neither can overflow with y >= 1.
func (a *analyzer) divide(ctx facts, v *ssa.BinOp, y lin) {
	x, ok := a.lin(v.X)
	if !ok || !isInteger(v.Type()) {
		return
	}
	pos, two, nonneg, xpos := true, true, true, true
	a.everyCase(ctx, []term{x.t, y.t}, func(_ facts, s *solved) bool {
		pos = pos && s.holds(lin{zero, 1}, y, 0)
		two = two && s.holds(lin{zero, 2}, y, 0)
		nonneg = nonneg && s.holds(lin{zero, 0}, x, 0)
		xpos = xpos && s.holds(lin{zero, 1}, x, 0)
		return true
	})
	if !pos {
		return
	}
	r := lin{term{contract.Value, a.canon(v)}, 0} // the same term as an identical earlier operation
	f := a.at(v.Block())
	if nonneg {
		f.le(lin{zero, 0}, r, 0)
		f.le(r, x, 0)
	}
	if v.Op == token.QUO && two && xpos {
		f.le(r, x, -1) // x / y <= x / 2 < x
	}
	if v.Op == token.QUO && y.t == zero && y.k == 2 {
		// Binary search midpoint: for 0 <= lo < hi with non-wrapping lo + hi,
		// lo <= (lo + hi) / 2 <= hi - 1.
		if sum, ok := v.X.(*ssa.BinOp); ok && sum.Op == token.ADD && types.Identical(sum.Type(), v.Type()) {
			lo, ok1 := a.lin(sum.X)
			hi, ok2 := a.lin(sum.Y)
			if ok1 && ok2 {
				tlo, thi := a.typeRange(v.Type())
				mid := func(l, h lin) bool {
					return a.everyCase(ctx, []term{l.t, h.t}, func(_ facts, s *solved) bool {
						if !s.holds(lin{zero, 0}, l, 0) || !s.holds(l, h, -1) {
							return false
						}
						bl := a.spanOf(s, l, v.Type())
						bh := a.spanOf(s, h, v.Type())
						sumSpan := span{new(big.Int).Add(bl.lo, bh.lo), new(big.Int).Add(bl.hi, bh.hi)}
						return sumSpan.within(tlo, thi)
					})
				}
				if mid(lo, hi) {
					f.le(lo, r, 0)
					f.le(r, hi, -1)
				} else if mid(hi, lo) {
					f.le(hi, r, 0)
					f.le(r, lo, -1)
				}
			}
		}
	}
	if v.Op == token.QUO && y.t == zero && y.k >= 1 && nonneg {
		// Remainder quotient: if 0 <= x < m * k with non-wrapping m * k, then x / k < m.
		tlo, thi := a.typeRange(v.Type())
		bk := span{big.NewInt(y.k), big.NewInt(y.k)}
		var common map[lin]bool
		ok := a.everyCase(ctx, []term{x.t}, func(_ facts, s *solved) bool {
			var ms []lin
			for t := range s.idx {
				if t.kind != contract.Value || t.r.m != nil {
					continue
				}
				mul, ok := t.r.v.(*ssa.BinOp)
				if !ok || mul.Op != token.MUL || !types.Identical(mul.Type(), v.Type()) {
					continue
				}
				if !s.holds(x, lin{t, 0}, -1) {
					continue
				}
				var mv ssa.Value
				if c := a.constOf(mul.Y); c != nil && *c == y.k {
					mv = mul.X
				} else if c := a.constOf(mul.X); c != nil && *c == y.k {
					mv = mul.Y
				} else {
					continue
				}
				ml, ok := a.lin(mv)
				if !ok {
					continue
				}
				bm := a.spanOf(s, ml, v.Type())
				if bm.lo.Sign() < 0 {
					continue
				}
				if !corners(bm, bk, func(p, q *big.Int) *big.Int { return new(big.Int).Mul(p, q) }).within(tlo, thi) {
					continue
				}
				ms = append(ms, ml)
			}
			if len(ms) == 0 {
				return false
			}
			if common == nil {
				common = make(map[lin]bool, len(ms))
				for _, m := range ms {
					common[m] = true
				}
			} else {
				keep := make(map[lin]bool, len(common))
				for _, m := range ms {
					if common[m] {
						keep[m] = true
					}
				}
				common = keep
			}
			return true
		})
		if ok {
			for m := range common {
				f.le(r, m, -1)
			}
		}
	}
	if v.Op == token.REM {
		f.le(r, y, -1)
		if y.t == zero {
			f.le(lin{zero, 1 - y.k}, r, 0) // y.k >= 1, so this can't wrap
		}
	}
}

// minus bounds v = x - y when x >= 0 and y >= 0, so that it can't wrap: v <= x,
// and v >= 0 when also y <= x. An unsigned v needs y <= x for either. The exact v = x - y is a sum, which difference
// constraints can't state.
func (a *analyzer) minus(ctx facts, v *ssa.BinOp) {
	x, ok1 := a.lin(v.X)
	y, ok2 := a.lin(v.Y)
	if !ok1 || !ok2 || !isInteger(v.Type()) {
		return
	}
	nonneg, within := true, true
	a.everyCase(ctx, []term{x.t, y.t}, func(_ facts, s *solved) bool {
		nonneg = nonneg && s.holds(lin{zero, 0}, x, 0) && s.holds(lin{zero, 0}, y, 0)
		within = within && s.holds(y, x, 0)
		return true
	})
	if b, ok := v.Type().Underlying().(*types.Basic); ok && b.Info()&types.IsUnsigned != 0 {
		nonneg = nonneg && within // below 0, an unsigned difference wraps
	}
	if !nonneg {
		return
	}
	r := lin{term{contract.Value, a.canon(v)}, 0} // the same term as an identical earlier operation
	f := a.at(v.Block())
	f.le(r, x, 0)
	if within {
		f.le(lin{zero, 0}, r, 0)
	}
}

// plus bounds v = x + y when x >= 0 and y >= 0 and a difference p - z in the
// facts shows x + y <= p (as in off + min(n, len(b)-off)).
func (a *analyzer) plus(ctx facts, v *ssa.BinOp) {
	x, ok1 := a.lin(v.X)
	y, ok2 := a.lin(v.Y)
	if !ok1 || !ok2 || !isInteger(v.Type()) {
		return
	}
	var common map[lin]bool
	ok := a.everyCase(ctx, []term{x.t, y.t}, func(_ facts, s *solved) bool {
		bs := a.sumBounds(s, v, x, y)
		if len(bs) == 0 {
			return false
		}
		if common == nil {
			common = make(map[lin]bool, len(bs))
			for _, p := range bs {
				common[p] = true
			}
		} else {
			keep := make(map[lin]bool, len(common))
			for _, p := range bs {
				if common[p] {
					keep[p] = true
				}
			}
			common = keep
		}
		return true
	})
	if !ok {
		return
	}
	r := lin{term{contract.Value, a.canon(v)}, 0}
	f := a.at(v.Block())
	f.le(x, r, 0)
	f.le(y, r, 0)
	for p := range common {
		f.le(r, p, 0)
	}
}

// sumBounds returns every p such that the facts in s contain a non-wrapping
// difference d = p - z (from a subtraction of v's type, or the length of a
// slice expression s[z:p]) with 0 <= z <= p, 0 <= x, 0 <= y, and either
// (x <= z && y <= d) or (y <= z && x <= d), so mathematically 0 <= x + y <= p.
func (a *analyzer) sumBounds(s *solved, v *ssa.BinOp, x, y lin) []lin {
	if !s.holds(lin{zero, 0}, x, 0) || !s.holds(lin{zero, 0}, y, 0) {
		return nil
	}
	var out []lin
	for t := range s.idx {
		if t.r.m != nil {
			continue
		}
		var pl, zl lin
		var ok1, ok2 bool
		switch t.kind {
		case contract.Value:
			if call, ok := t.r.v.(*ssa.Call); ok && !call.Call.IsInvoke() && types.Identical(v.Type(), types.Typ[types.Int]) {
				if callee := call.Call.StaticCallee(); callee != nil && len(call.Call.Args) == 2 {
					if obj, ok := callee.Object().(*types.Func); ok {
						switch obj.FullName() {
						case "strings.Index", "strings.LastIndex", "bytes.Index", "bytes.LastIndex":
							dl := lin{t, 0}
							if s.holds(lin{zero, 0}, dl, 0) {
								if hl, ok1 := a.lenOf(call.Call.Args[0], contract.Len); ok1 {
									if nl, ok2 := a.lenOf(call.Call.Args[1], contract.Len); ok2 {
										if s.holds(x, nl, 0) && s.holds(y, dl, 0) || s.holds(y, nl, 0) && s.holds(x, dl, 0) {
											out = append(out, hl)
										}
									}
								}
							}
						}
					}
				}
				continue
			}
			sub, ok := t.r.v.(*ssa.BinOp)
			if !ok || sub.Op != token.SUB || !types.Identical(sub.Type(), v.Type()) {
				continue
			}
			pl, ok1 = a.lin(sub.X)
			zl, ok2 = a.lin(sub.Y)
		case contract.Len:
			sl, ok := t.r.v.(*ssa.Slice)
			if !ok || sl.Low == nil || !types.Identical(v.Type(), types.Typ[types.Int]) {
				continue
			}
			xlen, okLen := a.lenOf(sl.X, contract.Len)
			if !okLen {
				continue
			}
			if sl.High != nil {
				pl, ok1 = a.lin(sl.High)
				if !ok1 || !s.holds(pl, xlen, 0) {
					continue
				}
			} else {
				pl, ok1 = xlen, true
			}
			zl, ok2 = a.lin(sl.Low)
		default:
			continue
		}
		if !ok1 || !ok2 {
			continue
		}
		if !s.holds(lin{zero, 0}, zl, 0) || !s.holds(zl, pl, 0) {
			continue
		}
		dl := lin{t, 0}
		if s.holds(x, zl, 0) && s.holds(y, dl, 0) || s.holds(y, zl, 0) && s.holds(x, dl, 0) {
			out = append(out, pl)
		}
	}
	return out
}

// arith records v = x + k when the sum provably doesn't wrap.
func (a *analyzer) arith(ctx facts, v *ssa.BinOp) {
	x, k := v.X, a.constOf(v.Y)
	if k == nil && v.Op == token.ADD {
		x, k = v.Y, a.constOf(v.X)
	}
	if k == nil {
		if v.Op == token.SUB {
			a.minus(ctx, v)
		} else if v.Op == token.ADD {
			a.plus(ctx, v)
		}
		return
	}
	n := *k
	if v.Op == token.SUB {
		var ok bool
		if n, ok = sub(0, n); !ok {
			return
		}
	}
	xl, ok := a.lin(x)
	if !ok {
		return
	}
	min, max, hasMax := contract.Range(v.Type(), a.pass.TypesSizes)
	if !hasMax {
		max = 1<<63 - 1
	}
	fits := a.everyCase(ctx, []term{xl.t}, func(_ facts, s *solved) bool {
		if n >= 0 {
			return s.holds(xl, lin{zero, max - n}, 0)
		}
		lo, ok := sub(min, n)
		return ok && s.holds(lin{zero, lo}, xl, 0)
	})
	if sum, ok := xl.plus(n); fits && ok {
		a.at(v.Block()).eq(lin{term{contract.Value, a.canon(v)}, 0}, sum)
	}
}

func (a *analyzer) constOf(v ssa.Value) *int64 {
	if l, ok := a.lin(v); ok && l.t == zero {
		return &l.k
	}
	return nil
}

func (a *analyzer) call(ctx func() facts, call ssa.CallInstruction, local *facts) {
	common := call.Common()
	if b, ok := common.Value.(*ssa.Builtin); ok {
		switch b.Name() {
		case "len", "cap":
			if v, ok := call.(*ssa.Call); ok {
				if l, ok := a.lin(v); ok && l.t.kind == contract.Value {
					a.at(v.Block()).le(lin{zero, 0}, l, 0)
				}
			}
		case "close":
			if a.noPanic {
				a.report(call, "NoPanic: close panics if the channel is nil or closed")
			}
		case "min", "max":
			// The result is one of the arguments, on the right side of all.
			v, ok := call.(*ssa.Call)
			if !ok || !isInteger(v.Type()) || len(common.Args) > 4 {
				break
			}
			r := lin{term{contract.Value, ref{v: v}}, 0}
			f := a.at(v.Block())
			var alts []facts
			for _, arg := range common.Args {
				x, ok := a.lin(arg)
				if !ok {
					return
				}
				if b.Name() == "min" {
					f.le(r, x, 0)
				} else {
					f.le(x, r, 0)
				}
				var alt facts
				alt.eq(r, x)
				alts = append(alts, alt)
			}
			if len(alts) > 1 {
				f.ors = append(f.ors, alts)
			}
		case "append":
			if v, ok := call.(*ssa.Call); ok {
				rl, ok1 := a.lenOf(v, contract.Len)
				sl, ok2 := a.lenOf(common.Args[0], contract.Len)
				if ok1 && ok2 {
					a.at(v.Block()).le(sl, rl, 0)
					// The result holds every appended element too.
					if len(common.Args) > 1 {
						if bl, ok := a.lenOf(common.Args[1], contract.Len); ok {
							a.at(v.Block()).le(bl, rl, 0)
						}
					}
					if k, ok := a.appended(ctx(), common); ok {
						// append panics rather than overflow the length.
						if want, ok := sl.plus(k); ok {
							a.at(v.Block()).eq(rl, want)
						}
					}
				}
			}
		}
		return
	}
	if callee := common.StaticCallee(); callee != nil && a.isAssume(callee) {
		if !a.vacuity {
			a.assume(call, local)
			return
		}
		// Code that can't run is left alone: it is often defensive.
		before := ctx()
		a.assume(call, local)
		if asm := a.assumes[common.Pos()]; asm != nil && !a.impossible(before) && a.impossible(ctx()) {
			a.report(call, "Assume %s contradicts what holds here, so nothing after it is checked", asm.Pred.Src)
		}
		return
	}
	args := func(s contract.Slot) ssa.Value {
		if s.Result || s.Index >= len(common.Args) {
			return nil
		}
		return common.Args[s.Index]
	}
	if callee := common.StaticCallee(); a.noPanic && callee != nil {
		needs := a.inf.Requires(callee)
		if obj, ok := callee.Object().(*types.Func); ok && (callee.Signature.Recv() == nil) == (obj.Signature().Recv() == nil) {
			// A bound method's wrapper takes the receiver as a free
			// variable instead, so its parameters don't line up.
			if std := a.cres.Std[obj.Origin()]; std != nil {
				needs = append(slices.Clip(needs), std.Requires...)
			}
		}
		if len(needs) > 0 {
			cx := ctx()
			for _, p := range needs {
				if !a.proves(cx, p, args, a.mem.before[call]) {
					a.report(call, "NoPanic: cannot prove %s, which %s needs to keep NoPanic", p.Src, callee.Name())
				}
			}
		}
	}
	c := a.contractOf(common)
	var ensures []contract.Pred
	if c != nil {
		ensures = c.Ensures
	} else if fn := common.StaticCallee(); fn != nil {
		if obj, ok := fn.Object().(*types.Func); ok {
			if std := a.cres.Std[obj.Origin()]; std != nil {
				ensures = std.Ensures
			}
		}
	}
	if callee := common.StaticCallee(); callee != nil {
		ensures = append(slices.Clip(ensures), a.inf.Ensures(callee)...)
	}
	if c != nil && len(c.Requires) > 0 {
		cx := ctx()
		for _, p := range c.Requires {
			if !a.proves(cx, p, args, a.mem.before[call]) {
				a.report(call, "cannot prove %s's precondition %s", common.StaticCallee().Name(), p.Src)
			}
		}
	}
	v, ok := call.(*ssa.Call)
	if !ok {
		return
	}
	results := func(s contract.Slot) ssa.Value {
		if !s.Result {
			return args(s)
		}
		if common.Signature().Results().Len() == 1 {
			return v
		}
		for _, r := range *v.Referrers() {
			if e, ok := r.(*ssa.Extract); ok && e.Index == s.Index {
				return e
			}
		}
		return nil
	}
	// Nothing checks a Trusted function's Ensures, so report them where
	// they make the code after the call impossible.
	trusted := a.vacuity && c != nil && c.Trusted != "" && len(c.Ensures) > 0
	var before facts
	if trusted {
		before = ctx()
	}
	for _, p := range ensures {
		a.apply(a.at(v.Block()), p, results, a.mem.after(v))
	}
	if trusted && !a.impossible(before) && a.impossible(ctx()) {
		name := common.Value.Name()
		if common.IsInvoke() {
			name = common.Method.Name()
		} else if callee := common.StaticCallee(); callee != nil {
			name = callee.Name()
		}
		a.report(call, "%s is Trusted, and its postconditions can never hold here, so nothing after this call is checked", name)
	}
}

// appended returns how many elements an append adds, when that is a constant.
func (a *analyzer) appended(ctx facts, common *ssa.CallCommon) (int64, bool) {
	if len(common.Args) < 2 {
		return 0, true
	}
	n, ok := a.lenOf(common.Args[1], contract.Len)
	if !ok {
		return 0, false
	}
	s := solve(ctx, a.pass.TypesSizes, a.cres.Refinement, n.t)
	hi, ok1 := s.bound(n.t, zero)
	lo, ok2 := s.bound(zero, n.t)
	if !ok1 || !ok2 || s.infeasible || hi != -lo {
		return 0, false
	}
	return add(hi, n.k)
}

// impossible reports whether no case of f can hold.
func (a *analyzer) impossible(f facts) bool {
	return a.everyCase(f, nil, func(facts, *solved) bool { return false })
}

// RequiresPos returns the position of the i-th constrain.Requires call in
// fn's contract.
func RequiresPos(fn *ssa.Function, i int) token.Pos {
	for _, instr := range fn.Blocks[0].Instrs {
		call, ok := instr.(*ssa.Call)
		if !ok {
			continue
		}
		if f := call.Common().StaticCallee(); f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "miren.dev/proof/constrain" && f.Name() == "Requires" {
			if i == 0 {
				return call.Pos()
			}
			i--
		}
	}
	return fn.Pos()
}

func (a *analyzer) isAssume(fn *ssa.Function) bool {
	return fn.Pkg != nil && fn.Pkg.Pkg.Path() == "miren.dev/proof/constrain" && fn.Name() == "Assume"
}

// assume adds an Assume's facts. Its predicate names the variables that its
// closure captures, and each must be stored once so that its value is known.
func (a *analyzer) assume(call ssa.CallInstruction, local *facts) {
	asm := a.assumes[call.Common().Pos()]
	mc, ok := call.Common().Args[0].(*ssa.MakeClosure)
	if asm == nil || !ok {
		return
	}
	free := mc.Fn.(*ssa.Function).FreeVars
	vals := make([]ssa.Value, len(asm.Vars))
	for i, name := range asm.Vars {
		for j, fv := range free {
			if fv.Name() != name {
				continue
			}
			if alloc, ok := mc.Bindings[j].(*ssa.Alloc); ok {
				vals[i] = a.frozen(alloc)
			}
		}
		if vals[i] == nil {
			a.report(call, "Assume mentions %s, which must be a local variable assigned once", name)
			return
		}
	}
	a.apply(local, asm.Pred, func(s contract.Slot) ssa.Value { return vals[s.Index] }, a.mem.before[call])
}

func (a *analyzer) ret(ctx facts, r *ssa.Return) {
	if a.own == nil {
		return
	}
	slot := func(s contract.Slot) ssa.Value {
		if s.Result {
			return r.Results[s.Index]
		}
		return a.paramSlot(s)
	}
	for i, p := range a.own.Ensures {
		if a.failed[i] {
			continue // one failing return is enough
		}
		if !a.proves(ctx, p, slot, a.mem.before[r]) {
			a.report(r, "cannot prove postcondition %s on this return", p.Src)
			if a.failed == nil {
				a.failed = map[int]bool{}
			}
			a.failed[i] = true
		}
	}
}

// phis bounds the integer phis of b. A phi takes the value of the incoming
// edge, so a bound that holds for every incoming value holds for the phi. When
// some predecessors haven't been analyzed yet, which happens at a loop header,
// the bound from the other edges becomes a hypothesis that validate checks
// against the rest.
func phiKind(t types.Type) (contract.AtomKind, bool) {
	if isInteger(t) {
		return contract.Value, true
	}
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return contract.Len, true
	case *types.Basic:
		if u.Info()&types.IsString != 0 {
			return contract.Len, true
		}
	}
	return 0, false
}

func (a *analyzer) phis(b *ssa.BasicBlock) {
	for _, phi := range a.merges(b) {
		kind, _ := phiKind(phi.Type())
		var entries, backs []int
		for i, p := range b.Preds {
			if _, done := a.local[p]; done {
				entries = append(entries, i)
			} else {
				backs = append(backs, i)
			}
		}
		if len(entries) == 0 || phi.field != nil && !a.bounded(b, phi, entries) {
			continue
		}
		p := lin{term{kind, a.mergeRef(phi)}, 0}
		var sides []side
		for _, y := range a.candidates(b, phi, entries) {
			for _, upper := range []bool{true, false} {
				if len(backs) == 0 || !a.rejected[hypKey{phi, y, upper}] {
					sides = append(sides, side{y, upper})
				}
			}
		}
		cs, held := a.edgeBounds(b, phi, entries, sides)
		for j, sd := range sides {
			if !held[j] {
				continue
			}
			key, c := hypKey{phi, sd.y, sd.upper}, cs[j]
			if phi.field != nil && c == math.MinInt64 {
				// No edge can be taken, which the facts at hand show. This
				// bound would overflow in the solver and hide that.
				continue
			}
			if len(backs) > 0 && a.probing[key] {
				a.probes = append(a.probes, hyp{key: key, c: c, backs: backs})
				continue
			}
			if w, ok := a.widened[key]; ok && len(backs) > 0 && w > c {
				c = w // weaker, so the entry edges still keep it
			}
			if sd.upper {
				a.at(b).le(p, lin{sd.y, 0}, c)
			} else {
				a.at(b).le(lin{sd.y, 0}, p, c)
			}
			if len(backs) > 0 {
				a.hyps = append(a.hyps, hyp{key: key, c: c, backs: backs})
			}
		}
		for _, c := range a.phiCongruences(b, phi, entries) {
			key := modKey{phi, c.m, c.r}
			if len(backs) > 0 && a.rejectedMods[key] {
				continue
			}
			a.at(b).mod(p, c.m, c.r)
			if len(backs) > 0 {
				a.modHyps = append(a.modHyps, modHyp{key, backs})
			}
		}
	}
}

// bounded reports whether something is known about phi's value along every
// given edge, without which no bound can hold for phi and solving is wasted.
func (a *analyzer) bounded(b *ssa.BasicBlock, phi merge, edges []int) bool {
	for _, i := range edges {
		v, ok := a.edgeValue(phi, i)
		if !ok {
			return false
		}
		if v.t != zero && !a.edge(b.Preds[i], b).mention(v.t) {
			return false
		}
	}
	return true
}

// edgeValue returns phi's incoming value along edge i, as a value or a
// length by phi's kind.
func (a *analyzer) edgeValue(phi merge, i int) (lin, bool) {
	r, ok := a.incoming(phi, i)
	if !ok {
		return lin{}, false
	}
	if kind, _ := phiKind(phi.Type()); kind != contract.Value {
		return a.lenRef(r, kind)
	}
	return a.linRef(r)
}

// phiCongruences returns the congruences, as (m, r) with a zero term, that
// phi's value has along every case of every given edge.
func (a *analyzer) phiCongruences(b *ssa.BasicBlock, phi merge, edges []int) []congruence {
	var out []congruence
	started := false
	for _, i := range edges {
		v, ok := a.edgeValue(phi, i)
		if !ok {
			return nil
		}
		cs, _ := a.edge(b.Preds[i], b).cases()
		for _, f := range cs {
			s := solve(f, a.pass.TypesSizes, a.cres.Refinement, v.t)
			if s.infeasible || a.nilContradiction(f, s) {
				continue
			}
			if !started {
				out, started = s.congruencesOf(v), true
				if k, ok := s.apart(v.t, zero); ok {
					// A constant is congruent to itself modulo anything, so
					// try the moduli that the function works with.
					for _, m := range a.moduli() {
						c := congruence{zero, m, residue(k%m+v.k%m, m)}
						if !slices.Contains(out, c) {
							out = append(out, c)
						}
					}
				}
				continue
			}
			out = slices.DeleteFunc(out, func(c congruence) bool { return !s.congruent(v, c.m, c.r) })
		}
		if started && len(out) == 0 {
			return nil
		}
	}
	return out
}

// moduli returns the moduli that the function's own contract, its callees'
// Requires and its remainders by constants mention, which are the
// congruences worth trying on a loop that starts from a constant.
func (a *analyzer) moduli() []int64 {
	if a.mods != nil {
		return a.mods
	}
	a.mods = []int64{}
	add := func(ps []contract.Pred) {
		for _, p := range ps {
			for _, c := range p.Cases {
				for _, m := range c.Mods {
					if !slices.Contains(a.mods, m.M) {
						a.mods = append(a.mods, m.M)
					}
				}
			}
		}
	}
	if a.own != nil {
		add(a.own.Requires)
		add(a.own.Ensures)
	}
	for _, b := range a.fn.Blocks {
		for _, instr := range b.Instrs {
			switch i := instr.(type) {
			case ssa.CallInstruction:
				if c := a.contractOf(i.Common()); c != nil {
					add(c.Requires)
				}
			case *ssa.BinOp:
				if m := a.constOf(i.Y); i.Op == token.REM && m != nil && *m >= 2 && *m <= 1<<60 && !slices.Contains(a.mods, *m) {
					a.mods = append(a.mods, *m)
				}
			}
		}
	}
	return a.mods
}

// validateMods checks each loop congruence along its back edges, rejecting
// those that one doesn't keep, and reports whether all held.
func (a *analyzer) validateMods() bool {
	ok := true
	for _, h := range a.modHyps {
		b := h.key.phi.Block()
		held := true
		for _, i := range h.backs {
			if _, done := a.local[b.Preds[i]]; !done || !a.keeps(b, h.key, i) {
				held = false
				break
			}
		}
		if !held {
			if a.rejectedMods == nil {
				a.rejectedMods = map[modKey]bool{}
			}
			a.rejectedMods[h.key] = true
			ok = false
		}
	}
	return ok
}

// keeps reports whether phi's value along edge i is congruent as key says in
// every case that the edge's facts allow.
func (a *analyzer) keeps(b *ssa.BasicBlock, key modKey, i int) bool {
	v, ok := a.edgeValue(key.phi, i)
	if !ok {
		return false
	}
	return a.everyCase(a.edge(b.Preds[i], b), []term{v.t}, func(_ facts, s *solved) bool {
		return s.congruent(v, key.m, key.r)
	})
}

// A side is one bound on a phi: phi - y <= c if upper, else y - phi <= c.
type side struct {
	y     term
	upper bool
}

// edgeBounds returns, for each side, the loosest of the tightest bounds on
// phi's incoming values along the given edges, and whether there is one. It
// solves each case of an edge once for all the sides.
func (a *analyzer) edgeBounds(b *ssa.BasicBlock, phi merge, edges []int, sides []side) ([]int64, []bool) {
	worst := make([]int64, len(sides))
	found := make([]bool, len(sides))
	failed := make([]bool, len(sides))
	for _, i := range edges {
		pred := b.Preds[i]
		v, ok := a.edgeValue(phi, i)
		if !ok {
			return worst, make([]bool, len(sides))
		}
		terms := []term{v.t}
		for _, sd := range sides {
			terms = append(terms, sd.y)
		}
		// The bound along an edge is the loosest over the cases its facts
		// allow; a case they rule out bounds nothing.
		cs, _ := a.edge(pred, b).cases()
		for _, f := range cs {
			s := solve(f, a.pass.TypesSizes, a.cres.Refinement, terms...)
			if s.infeasible || a.nilContradiction(f, s) {
				continue
			}
			for j, sd := range sides {
				if failed[j] {
					continue
				}
				var c int64
				if sd.upper {
					c, ok = s.bound(v.t, sd.y)
					if ok {
						c, ok = add(c, v.k)
					}
				} else {
					c, ok = s.bound(sd.y, v.t)
					if ok {
						c, ok = sub(c, v.k)
					}
				}
				if !ok {
					failed[j] = true
					continue
				}
				if !found[j] || c > worst[j] {
					worst[j], found[j] = c, true
				}
			}
		}
	}
	held := make([]bool, len(sides))
	for j := range sides {
		held[j] = !failed[j]
		if !found[j] {
			// No edge can be taken, so the phi never gets a value.
			worst[j] = math.MinInt64
		}
	}
	return worst, held
}

// candidates returns the terms to bound phi against: 0 and every term that
// exists before b and that the entry edge's facts or the conditions of the
// branches that b dominates mention. A field is bounded only against 0 and its
// own incoming values, since code that stores fields in loops would otherwise
// relate each of them to every other term.
func (a *analyzer) candidates(b *ssa.BasicBlock, phi merge, entries []int) []term {
	seen := map[term]bool{zero: true}
	out := []term{zero}
	self := a.mergeRef(phi)
	addTerm := func(t term) {
		if seen[t] || t.r == self {
			return
		}
		seen[t] = true
		if a.exists(t.r, b) {
			out = append(out, t)
		}
	}
	addIncoming := func(p merge) {
		for _, e := range entries {
			if v, ok := a.edgeValue(p, e); ok {
				addTerm(v.t)
			}
		}
	}
	if phi.field != nil {
		addIncoming(phi)
		return out
	}
	pred := b.Preds[entries[0]]
	f := a.ctx(pred, a.local[pred])
	for _, d := range a.fn.Blocks {
		if br, ok := d.Instrs[len(d.Instrs)-1].(*ssa.If); ok && b.Dominates(d) {
			a.cond(&f, br.Cond, true)
		}
	}
	diffs := f.diffs
	for _, or := range f.ors {
		for _, alt := range or {
			diffs = append(diffs, alt.diffs...)
		}
	}
	for _, p := range a.merges(b) {
		if p.field == nil {
			addIncoming(p)
		}
	}
	for _, d := range diffs {
		addTerm(d.x)
		addTerm(d.y)
	}
	return out
}

// exists reports whether r has one value throughout b and the code it
// dominates: it is defined, and any memory state it reads is created, in a
// block that strictly dominates b.
func (a *analyzer) exists(r ref, b *ssa.BasicBlock) bool {
	strictly := func(d *ssa.BasicBlock) bool { return d != b && d.Dominates(b) }
	if m := r.m; m != nil {
		switch {
		case m.ver.instr != nil && !strictly(m.ver.instr.Block()):
			return false
		case m.ver.block != nil && !strictly(m.ver.block):
			return false
		}
		return a.exists(m.base, b)
	}
	if instr, ok := r.v.(ssa.Instruction); ok {
		return strictly(instr.Block())
	}
	return true
}

// validate checks each loop hypothesis along the back edges, now that their
// blocks have been analyzed. It rejects those that fail and reports whether
// all held.
func (a *analyzer) validate() bool {
	// A phi's hypotheses share its back edges, so check them together.
	var phis []merge
	byPhi := map[merge][]hyp{}
	for _, h := range a.hyps {
		if byPhi[h.key.phi] == nil {
			phis = append(phis, h.key.phi)
		}
		byPhi[h.key.phi] = append(byPhi[h.key.phi], h)
	}
	ok := true
	if len(a.probes) > 0 {
		a.probeRuns++
	}
	for _, h := range a.probes {
		// What the back edges keep, without the hypothesis, becomes its
		// bound for the next run; or it is rejected if they keep none.
		b := h.key.phi.Block()
		c, all := h.c, true
		for _, i := range h.backs {
			_, done := a.local[b.Preds[i]]
			if !done {
				all = false
				break
			}
			cs, held := a.edgeBounds(b, h.key.phi, []int{i}, []side{{h.key.y, h.key.upper}})
			if !held[0] {
				all = false
				break
			}
			c = max(c, cs[0])
		}
		delete(a.probing, h.key)
		if all {
			if a.widened == nil {
				a.widened = map[hypKey]int64{}
			}
			a.widened[h.key] = c
		} else {
			a.rejected[h.key] = true
		}
		ok = false
	}
	if len(a.probes) > 0 {
		// This run left hypotheses out to measure them, which can break
		// others that need them, as i >= 0 needs i < 64 to show that i + 1
		// doesn't wrap. The next run checks every hypothesis.
		return false
	}
	for _, phi := range phis {
		hs := byPhi[phi]
		b := phi.Block()
		sides := make([]side, len(hs))
		for j, h := range hs {
			sides[j] = side{h.key.y, h.key.upper}
		}
		for _, i := range hs[0].backs {
			_, done := a.local[b.Preds[i]]
			var cs []int64
			var held []bool
			if done {
				cs, held = a.edgeBounds(b, phi, []int{i}, sides)
			}
			for j, h := range hs {
				switch {
				case done && held[j] && cs[j] <= h.c:
				case done && held[j]:
					if a.probing[h.key] {
						continue // another back edge broke it too
					}
					if !a.probed[h.key] && a.probeRuns >= MaxProbeRuns {
						if a.loopCut == nil {
							a.loopCut = map[ref]*ssa.BasicBlock{}
						}
						a.loopCut[a.mergeRef(phi)] = b
					}
					if !a.probed[h.key] && a.probeRuns < MaxProbeRuns {
						if a.probing == nil {
							a.probing, a.probed = map[hypKey]bool{}, map[hypKey]bool{}
						}
						a.probing[h.key] = true
						a.probed[h.key] = true
						ok = false
						continue
					}
					fallthrough
				default:
					a.rejected[h.key] = true
					ok = false
				}
			}
		}
	}
	return ok
}

// loopsEnd proves that every loop ends. A loop ends when one of its header's
// integer phis moves the same way by at least 1 along every back edge. The
// prover records a sum only when it can't wrap, so the phi then moves
// strictly within its type's finite range, which bounds the passes.
func (a *analyzer) loopsEnd(order []*ssa.BasicBlock) {
	if irreducible(a.fn, order) {
		a.diags = append(a.diags, Diag{a.fn.Pos(), "Terminates: a loop that goto enters in the middle can't be checked"})
		return
	}
	for _, h := range order {
		var backs []int
		for i, p := range h.Preds {
			if h.Dominates(p) {
				backs = append(backs, i)
			}
		}
		if len(backs) > 0 && !a.loopEnds(h, backs) {
			a.diags = append(a.diags, Diag{loopPos(h, a.fn), "Terminates: cannot prove this loop ends; it needs an integer that every pass moves the same way by at least 1, without wrapping"})
		}
	}
}

func (a *analyzer) loopEnds(h *ssa.BasicBlock, backs []int) bool {
	if a.rangeLoopEnds(h) {
		return true
	}
	for _, phi := range a.merges(h) {
		kind, _ := phiKind(phi.Type())
		p := lin{term{kind, a.mergeRef(phi)}, 0}
		dirs := []bool{false}
		if kind == contract.Value {
			dirs = []bool{true, false}
		}
		for _, up := range dirs {
			// along every back edge, with next the value it takes:
			// up: p + 1 <= next; down: next + 1 <= p.
			if a.everyBack(h, phi, kind, backs, func(s *solved, next lin) bool {
				if up {
					return s.holds(p, next, -1)
				}
				return s.holds(next, p, -1)
			}) {
				return true
			}
		}
	}
	return false
}

// everyBack reports whether ok holds along every back edge into h, in every
// case of the facts there, given the value that phi takes along the edge.
func (a *analyzer) everyBack(h *ssa.BasicBlock, phi merge, kind contract.AtomKind, backs []int, ok func(s *solved, next lin) bool) bool {
	for _, i := range backs {
		pred := h.Preds[i]
		next, isLin := a.edgeValue(phi, i)
		if !isLin {
			return false
		}
		terms := []term{{kind, a.mergeRef(phi)}, next.t}
		if !a.everyCase(a.edge(pred, h), terms, func(_ facts, s *solved) bool { return ok(s, next) }) {
			return false
		}
	}
	return true
}

// irreducible reports whether fn has a cycle without a header that
// dominates it, which only goto can make. Without back edges to a dominating
// header, the remaining graph must be acyclic.
func irreducible(fn *ssa.Function, order []*ssa.BasicBlock) bool {
	state := map[*ssa.BasicBlock]int{} // 1 on the stack, 2 done
	var visit func(b *ssa.BasicBlock) bool
	visit = func(b *ssa.BasicBlock) bool {
		state[b] = 1
		for _, s := range b.Succs {
			if s.Dominates(b) {
				continue // a back edge
			}
			if state[s] == 1 || (state[s] == 0 && visit(s)) {
				return true
			}
		}
		state[b] = 2
		return false
	}
	return len(order) > 0 && visit(order[0])
}

// rangeLoopEnds reports whether the loop headed by h is a range over a string
// or an unmodified map, which always ends.
func (a *analyzer) rangeLoopEnds(h *ssa.BasicBlock) bool {
	if len(h.Instrs) == 0 {
		return false
	}
	br, ok := h.Instrs[len(h.Instrs)-1].(*ssa.If)
	if !ok {
		return false
	}
	ext, ok := br.Cond.(*ssa.Extract)
	if !ok || ext.Index != 0 {
		return false
	}
	next, ok := ext.Tuple.(*ssa.Next)
	if !ok || next.Block() != h {
		return false
	}
	rng, ok := next.Iter.(*ssa.Range)
	if !ok || rng.Block() == h || !rng.Block().Dominates(h) {
		return false
	}
	body := loopBlocks(h)
	if body[h.Succs[1]] {
		return false
	}
	switch t := rng.X.Type().Underlying().(type) {
	case *types.Basic:
		return t.Info()&types.IsString != 0
	case *types.Map:
		return a.mapUnmodified(body, rng.X, map[*ssa.Function]bool{})
	}
	return false
}

func (a *analyzer) mapUnmodified(blocks map[*ssa.BasicBlock]bool, m ssa.Value, seen map[*ssa.Function]bool) bool {
	mt := m.Type().Underlying()
	_, mIsParam := m.(*ssa.Parameter)
	for b := range blocks {
		for _, instr := range b.Instrs {
			switch i := instr.(type) {
			case *ssa.MapUpdate:
				if types.Identical(i.Map.Type().Underlying(), mt) {
					_, fresh := i.Map.(*ssa.MakeMap)
					if !fresh || !mIsParam {
						return false
					}
				}
			case ssa.CallInstruction:
				common := i.Common()
				if _, ok := common.Value.(*ssa.Builtin); ok {
					continue
				}
				if a.mem.noWrite(common) {
					continue
				}
				callee := common.StaticCallee()
				if callee == nil {
					return false
				}
				if obj, ok := callee.Object().(*types.Func); ok && contract.StdEffects(obj) != 0 && !sigTouchesMap(obj.Signature()) {
					continue
				}
				if len(callee.Blocks) == 0 {
					return false
				}
				if seen[callee] {
					continue
				}
				seen[callee] = true
				sub := make(map[*ssa.BasicBlock]bool, len(callee.Blocks))
				for _, cb := range callee.Blocks {
					sub[cb] = true
				}
				if !a.mapUnmodified(sub, m, seen) {
					return false
				}
			}
		}
	}
	return true
}

func sigTouchesMap(sig *types.Signature) bool {
	safe := func(t types.Type) bool {
		switch u := t.Underlying().(type) {
		case *types.Basic:
			return true
		case *types.Slice:
			_, ok := u.Elem().Underlying().(*types.Basic)
			return ok
		case *types.Array:
			_, ok := u.Elem().Underlying().(*types.Basic)
			return ok
		}
		return false
	}
	if recv := sig.Recv(); recv != nil && !safe(recv.Type()) {
		return true
	}
	for i := range sig.Params().Len() {
		if !safe(sig.Params().At(i).Type()) {
			return true
		}
	}
	return false
}

// loopBlocks returns the blocks that reach a back edge into h without passing h.
func loopBlocks(h *ssa.BasicBlock) map[*ssa.BasicBlock]bool {
	in := map[*ssa.BasicBlock]bool{h: true}
	var work []*ssa.BasicBlock
	for _, p := range h.Preds {
		if h.Dominates(p) && !in[p] {
			in[p] = true
			work = append(work, p)
		}
	}
	for len(work) > 0 {
		b := work[len(work)-1]
		work = work[:len(work)-1]
		for _, p := range b.Preds {
			if !in[p] {
				in[p] = true
				work = append(work, p)
			}
		}
	}
	return in
}

// loopPos finds the statement of the loop headed by h: the innermost for or
// range statement of fn that holds every instruction of the loop with a
// position. Phis are skipped, since they carry their variable's position. A
// goto loop gets the position of its first such instruction.
func loopPos(h *ssa.BasicBlock, fn *ssa.Function) token.Pos {
	in := loopBlocks(h)
	var pos []token.Pos
	for b := range in {
		for _, instr := range b.Instrs {
			if _, phi := instr.(*ssa.Phi); !phi && instr.Pos().IsValid() {
				pos = append(pos, instr.Pos())
			}
		}
	}
	var loops []ast.Node
	if syn := fn.Syntax(); syn != nil {
		ast.Inspect(syn, func(n ast.Node) bool {
			switch n.(type) {
			case *ast.FuncLit:
				return n == syn
			case *ast.ForStmt, *ast.RangeStmt:
				loops = append(loops, n)
			}
			return true
		})
	}
	var best ast.Node
	for _, l := range loops {
		holds := true
		for _, p := range pos {
			holds = holds && l.Pos() <= p && p < l.End()
		}
		if holds && (best == nil || best.Pos() <= l.Pos() && l.End() <= best.End()) {
			best = l
		}
	}
	switch {
	case best != nil && (len(pos) > 0 || len(loops) == 1):
		return best.Pos()
	case len(pos) > 0:
		return slices.Min(pos)
	case len(loops) > 0:
		return loops[0].Pos()
	}
	return fn.Pos()
}

func reversePostorder(fn *ssa.Function) []*ssa.BasicBlock {
	var post []*ssa.BasicBlock
	seen := map[*ssa.BasicBlock]bool{}
	var visit func(b *ssa.BasicBlock)
	visit = func(b *ssa.BasicBlock) {
		seen[b] = true
		for _, s := range b.Succs {
			if !seen[s] {
				visit(s)
			}
		}
		post = append(post, b)
	}
	if len(fn.Blocks) > 0 {
		visit(fn.Blocks[0])
	}
	for i, j := 0, len(post)-1; i < j; i, j = i+1, j-1 {
		post[i], post[j] = post[j], post[i]
	}
	return post
}

func hasDefer(fn *ssa.Function) bool {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if _, ok := instr.(*ssa.Defer); ok {
				return true
			}
		}
	}
	return false
}

func isInteger(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func bytesOrString(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsString != 0
	case *types.Slice:
		b, ok := u.Elem().Underlying().(*types.Basic)
		return ok && b.Kind() == types.Byte
	}
	return false
}

func isBool(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}
