// Package effects proves NoBlock, NoPanic, NoAlloc and NoWrite contracts. A function
// with an effect contract may not perform that effect itself, and may only call
// functions whose contracts, read as facts from their packages, promise at least
// as much. Calls whose target is unknown statically, through an interface or a
// func value, are refused.
package effects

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
	"miren.dev/proof/passes/internal/prove"
)

var Analyzer = &analysis.Analyzer{
	Name:       "effects",
	Doc:        "prove NoBlock, NoPanic, NoAlloc and NoWrite contracts",
	Requires:   []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer, Infer},
	ResultType: reflect.TypeOf((*Result)(nil)),
	Run:        run,
}

// Infer infers effects and Scoped parameters for every function, including
// those in packages that don't use constrain, and exports them as facts. go
// vet runs it over every dependency and caches its facts with the package.
var Infer = &analysis.Analyzer{
	Name:       "infer",
	Doc:        "infer the effects and Scoped parameters that function bodies keep",
	Requires:   []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer},
	ResultType: reflect.TypeOf((*Inferences)(nil)),
	FactTypes:  []analysis.Fact{(*Inferred)(nil)},
	Run:        runInfer,
}

// Result lists the calls whose effects were taken from the trusted table or
// inferred from the callee's body, and the NoPanic functions that can recurse.
type Result struct {
	TrustedCalls  []TrustedCall
	InferredCalls []TrustedCall
	Recursive     []Recursive
	*Inferences
}

// Recursive is a function that keeps NoPanic, by contract or by inference, and
// can call itself through Via, the shortest cycle of static calls back to it,
// which is empty when it calls itself directly. NoPanic doesn't rule out a
// stack overflow, which recover can't catch, so a reviewer should check what
// bounds the depth.
type Recursive struct {
	Pos token.Pos
	Fn  *types.Func
	Via []*types.Func
}

// Inferences tells later passes what functions promise, by contract or by
// inference.
type Inferences struct {
	pass     *analysis.Pass
	cres     *contract.Result
	inferred map[*types.Func]*Inferred // this package's functions
}

// Inferred is the fact exported for a function whose body keeps effects or
// keeps func parameters Scoped without saying so. It describes the body
// that was built, so it holds for that build, not as a promise for later
// versions.
type Inferred struct {
	Effects contract.Effect
	Funcs   contract.ParamEffects // Scoped parameters, by index
	// NonNil lists the pointer parameters, by index with the receiver as
	// 0, that NoPanic assumes aren't nil, in order. A direct call keeps NoPanic only
	// where the caller proves them; any other use doesn't keep it.
	NonNil []int
	// Ensures lists the postconditions that every return meets, given the
	// function's declared Requires, from the templates in candidates.
	Ensures []contract.Pred
	// Results describes the func results that every return gives as a
	// closure of the function, sorted by index.
	Results []ResultEffects
}

// ResultEffects is what calling a func result keeps, apart from what its
// Scoped parameters do, and which of its parameters are Scoped. A caller
// checks what it passes for those, as for an iterator's yield.
type ResultEffects struct {
	Index   int
	Effects contract.Effect
	Funcs   contract.ParamEffects
}

func (*Inferred) AFact() {}

func (i *Inferred) String() string {
	s := fmt.Sprintf("inferred(%v", i.Effects) + funcsString(i.Funcs, " ")
	for _, k := range i.NonNil {
		s += fmt.Sprintf(" nonnil%d", k)
	}
	if len(i.Ensures) > 0 {
		var srcs []string
		for _, p := range i.Ensures {
			srcs = append(srcs, p.Src)
		}
		s += " ensures(" + strings.Join(srcs, "; ") + ")"
	}
	for _, r := range i.Results {
		s += fmt.Sprintf(" res%d=%v", r.Index, r.Effects)
		if f := funcsString(r.Funcs, ""); f != "" {
			s += "(" + strings.TrimSpace(f) + ")"
		}
	}
	return s + ")"
}

func funcsString(funcs contract.ParamEffects, sep string) string {
	s := ""
	for k := range 8 {
		if e, ok := funcs[k]; ok {
			s += fmt.Sprintf("%sfunc%d=%v", sep, k, e)
			sep = " "
		}
	}
	return s
}

// A FuncResult describes calling a func value that a function returned.
type FuncResult struct {
	Name    string          // what the message calls it
	Effects contract.Effect // what the call keeps, apart from its Scoped parameters
	Funcs   contract.ParamEffects
	Table   bool // from the standard library table rather than inference
}

// FuncResult reports what calling v keeps, when v is a func that a call
// returned and the callee's table entry or inferred fact describes it.
func (r *Inferences) FuncResult(v ssa.Value) (FuncResult, bool) {
	for {
		ct, ok := v.(*ssa.ChangeType)
		if !ok {
			break
		}
		v = ct.X
	}
	if fn, e, ok := contract.StdIterator(v); ok {
		return FuncResult{"the iterator from " + fn.FullName(), e, contract.ParamEffects{0: contract.Scoped}, true}, true
	}
	index := 0
	if x, ok := v.(*ssa.Extract); ok {
		v, index = x.Tuple, x.Index
	}
	call, ok := v.(*ssa.Call)
	if !ok || call.Call.IsInvoke() || call.Call.StaticCallee() == nil {
		return FuncResult{}, false
	}
	obj, ok := call.Call.StaticCallee().Object().(*types.Func)
	if !ok {
		return FuncResult{}, false
	}
	inf := r.inferredOf(obj.Origin())
	if inf == nil {
		return FuncResult{}, false
	}
	for _, re := range inf.Results {
		if re.Index == index {
			return FuncResult{"the func returned by " + obj.Origin().FullName(), re.Effects, re.Funcs, false}, true
		}
	}
	return FuncResult{}, false
}

// inferable lists the effects that this pass infers. NoPanic also needs the
// prover to show that indexes and dereferences can't panic. Terminates isn't
// inferred: it would need the prover's proofs that loops end and the check
// for recursion.
const inferable = contract.NoBlock | contract.NoAlloc | contract.NoWrite | contract.NoPanic

// inferredOf returns what was inferred for fn, in this package or another.
func (r *Inferences) inferredOf(fn *types.Func) *Inferred {
	if inf := r.inferred[fn]; inf != nil {
		return inf
	}
	if fn.Pkg() != r.pass.Pkg {
		var inf Inferred
		if r.pass.ImportObjectFact(fn, &inf) {
			return &inf
		}
	}
	return nil
}

// Effects returns the effects fn promises by its contract or that were
// inferred from its body. It doesn't include the standard library table, or
// a NoPanic that holds only for some arguments, which CallEffects does.
func (r *Inferences) Effects(fn *types.Func) contract.Effect {
	fn = fn.Origin()
	e := contractOf(r.cres, fn)
	if inf := r.inferredOf(fn); inf != nil {
		ie := inf.Effects
		if len(inf.NonNil) > 0 {
			ie &^= contract.NoPanic
		}
		e |= ie
	}
	return e
}

// CallEffects returns the effects that a static call to callee keeps, when
// the caller proves Requires(callee).
func (r *Inferences) CallEffects(callee *ssa.Function) contract.Effect {
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return 0
	}
	e := r.Effects(obj)
	if fn, ok := declared(callee); ok {
		if inf := r.inferredOf(fn); inf != nil {
			e |= inf.Effects & contract.NoPanic
		}
	}
	return e
}

// Requires returns the preconditions that a static call to callee has to
// establish for the NoPanic inferred for it: that the parameters in its
// NonNil aren't nil.
func (r *Inferences) Requires(callee *ssa.Function) []contract.Pred {
	fn, ok := declared(callee)
	if !ok {
		return nil
	}
	inf := r.inferredOf(fn)
	if inf == nil || inf.Effects&contract.NoPanic == 0 {
		return nil
	}
	var out []contract.Pred
	for _, i := range inf.NonNil {
		out = append(out, nonNil(fn, i))
	}
	return out
}

// Ensures returns the postconditions inferred for a static call to callee.
func (r *Inferences) Ensures(callee *ssa.Function) []contract.Pred {
	fn, ok := declared(callee)
	if !ok {
		return nil
	}
	if inf := r.inferredOf(fn); inf != nil {
		return inf.Ensures
	}
	return nil
}

// NoWrite reports whether fn keeps NoWrite, by its contract, its body, or the
// standard library tables.
func (r *Inferences) NoWrite(fn *types.Func) bool {
	if r.Effects(fn)&contract.NoWrite != 0 {
		return true
	}
	return fn.Pkg() != nil && (trusted[contract.NoWrite][fn.Pkg().Path()] || contract.StdEffects(fn)&contract.NoWrite != 0)
}

// declared returns the function that callee's body comes from, when its
// parameters are that function's. A wrapper for a promoted method takes the
// outer receiver, and a method expression's thunk takes the receiver as a
// parameter, so neither is.
func declared(callee *ssa.Function) (*types.Func, bool) {
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return nil, false
	}
	have, want := callee.Signature.Recv(), obj.Signature().Recv()
	if (have == nil) != (want == nil) || have != nil && !types.Identical(have.Type(), want.Type()) {
		return nil, false
	}
	return obj.Origin(), true
}

// nonNil is the precondition that parameter i of fn isn't nil.
func nonNil(fn *types.Func, i int) contract.Pred {
	return contract.Pred{
		Src:   paramName(fn, i) + " != nil",
		Cases: []contract.Conj{{Nils: []contract.NilTest{{Slot: contract.Slot{Index: i}}}}},
	}
}

// FuncsOf returns what fn's func parameters promise, by parameter index,
// from its contract, the standard library table, and inference.
func (r *Inferences) FuncsOf(fn *types.Func) contract.ParamEffects {
	fn = fn.Origin()
	declared := r.cres.FuncsOf(fn)
	inf := r.inferredOf(fn)
	if inf == nil || len(inf.Funcs) == 0 {
		return declared
	}
	out := contract.ParamEffects{}
	for i, e := range declared {
		out[i] = e
	}
	for i, e := range inf.Funcs {
		out[i] |= e
	}
	return out
}

// A reporter receives what a body does that it may not: the effects it loses
// and why.
type reporter func(lost contract.Effect, pos token.Pos, format string, args ...any)

func reportTo(pass *analysis.Pass) reporter {
	return func(_ contract.Effect, pos token.Pos, format string, args ...any) {
		pass.Reportf(pos, format, args...)
	}
}

// TrustedCall is a call that a contract relies on without proof, because its
// callee's package is in the trusted table.
type TrustedCall struct {
	Pos     token.Pos
	Callee  string
	Effects contract.Effect
}

// trusted lists standard library packages whose exported functions are taken
// to have these effects' absence without proof. It is part of the trusted base.
var trusted = map[contract.Effect]map[string]bool{
	contract.NoBlock:    {"math": true, "math/bits": true, "strconv": true, "strings": true, "unicode": true, "unicode/utf8": true},
	contract.NoPanic:    {"math": true, "math/bits": true},
	contract.NoAlloc:    {"math": true, "math/bits": true, "unicode": true, "unicode/utf8": true},
	contract.NoWrite:    {"math": true, "math/bits": true, "unicode": true},
	contract.Terminates: {"math": true, "math/bits": true, "strconv": true, "strings": true, "unicode": true, "unicode/utf8": true},
}

func run(pass *analysis.Pass) (any, error) {
	cres := pass.ResultOf[contract.Analyzer].(*contract.Result)
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	res := &Result{Inferences: pass.ResultOf[Infer].(*Inferences)}
	rep := reportTo(pass)

	for _, fn := range ssaRes.SrcFuncs {
		obj, _ := fn.Object().(*types.Func)
		c := cres.Contracts[obj]
		if c == nil || c.Effects&^elsewhere == 0 || c.Trusted != "" {
			continue
		}
		check(res, cres, fn, c.Effects&^elsewhere, rep, nil)
	}
	res.Recursive = recursion(pass, res, cres, ssaRes)
	for _, fn := range ssaRes.SrcFuncs {
		if obj, ok := fn.Object().(*types.Func); ok && fn.Parent() == nil {
			if c := cres.Contracts[obj]; c != nil && c.Trusted == "" {
				for i, e := range c.Funcs {
					if e&contract.Scoped != 0 && i < len(fn.Params) {
						scoped(res, fn.Params[i], fn.Params[i].Name(), fn.Params[i].Pos(), rep)
					}
				}
			}
		}
	}
	// Conversions run wherever they are, not only in functions with
	// contracts, and package-level variables convert in the initializer.
	funcs := slices.Clone(ssaRes.SrcFuncs)
	if init := ssaRes.Pkg.Func("init"); init != nil {
		funcs = append(funcs, init)
	}
	for _, fn := range funcs {
		if lit, ok := fn.Syntax().(*ast.FuncLit); ok && cres.Predicates[lit] {
			continue
		}
		if decl, ok := fn.Syntax().(*ast.FuncDecl); ok && decl.Name.Name == "_" {
			continue // a func _() never runs
		}
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				pos := position(instr, fn)
				conversion(pass, res, cres, instr, pos)
				funcArgs(pass, res, cres, instr, pos)
			}
		}
	}
	return res, nil
}

// infer finds, for every function of the package that isn't Trusted, the
// effects its body keeps and the func parameters it keeps Scoped, and exports
// them as facts. Functions that call each other are solved together: each
// starts with every effect and loses those its body breaks, given what its
// callees still keep, until nothing changes. A cycle of calls keeps an effect
// only when no function in it breaks the effect, which is the right answer
// for these effects.
func runInfer(pass *analysis.Pass) (any, error) {
	cres := pass.ResultOf[contract.Analyzer].(*contract.Result)
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	infs := &Inferences{pass: pass, cres: cres, inferred: map[*types.Func]*Inferred{}}
	// The checks record calls that rely on the trusted table in res, which
	// is thrown away; effects records those its contracts rely on.
	res := &Result{Inferences: infs}
	var fns []*ssa.Function
	callers := map[*types.Func][]*ssa.Function{}
	for _, fn := range ssaRes.SrcFuncs {
		obj, ok := fn.Object().(*types.Func)
		if !ok || fn.Parent() != nil || obj.Name() == "_" {
			continue
		}
		if len(fn.Blocks) == 0 {
			// Declared without a body: written in assembly or linked
			// from elsewhere, so there is nothing to infer from. This
			// includes the runtime's semaphores under sync.Mutex.
			continue
		}
		if c := cres.Contracts[obj]; c != nil && c.Trusted != "" {
			continue // its contract is what callers get
		}
		// A declared NoPanic is proved where it is declared.
		infs.inferred[obj] = &Inferred{Effects: inferable &^ (contractOf(cres, obj) & contract.NoPanic)}
		fns = append(fns, fn)
		var calls func(f *ssa.Function)
		calls = func(f *ssa.Function) {
			for _, b := range f.Blocks {
				for _, instr := range b.Instrs {
					if call, ok := instr.(ssa.CallInstruction); ok {
						if callee := call.Common().StaticCallee(); callee != nil && callee.Parent() == nil {
							if to, ok := callee.Object().(*types.Func); ok && to.Pkg() == pass.Pkg {
								callers[to.Origin()] = append(callers[to.Origin()], fn)
							}
						}
					}
				}
			}
			for _, anon := range f.AnonFuncs {
				calls(anon)
			}
		}
		calls(fn)
	}

	// A func result whose every return is a closure of the function gets a
	// fact: what calling it keeps apart from its Scoped parameters.
	results := map[*ssa.Function]map[int][]*ssa.Function{}
	for _, fn := range fns {
		inf := infs.inferred[fn.Object().(*types.Func)]
		for i, cs := range resultClosures(fn) {
			if results[fn] == nil {
				results[fn] = map[int][]*ssa.Function{}
			}
			results[fn][i] = cs
			re := ResultEffects{Index: i, Effects: inferable, Funcs: contract.ParamEffects{}}
			for k, p := range cs[0].Params {
				if _, ok := p.Type().Underlying().(*types.Signature); ok {
					re.Funcs[k] = contract.Scoped
				}
			}
			inf.Results = append(inf.Results, re)
		}
	}

	// Scoped: every func parameter starts Scoped, and loses it when the body
	// may keep it, which includes passing it to a parameter that lost it.
	for _, fn := range fns {
		obj := fn.Object().(*types.Func)
		declared := cres.FuncsOf(obj)
		for i, p := range fn.Params {
			if _, ok := p.Type().Underlying().(*types.Signature); ok && declared[i]&contract.Scoped == 0 {
				inf := infs.inferred[obj]
				if inf.Funcs == nil {
					inf.Funcs = contract.ParamEffects{}
				}
				inf.Funcs[i] = contract.Scoped
			}
		}
	}
	keeps := func(v ssa.Value) bool {
		kept := true
		scoped(res, v, "", token.NoPos, func(contract.Effect, token.Pos, string, ...any) { kept = false })
		return kept
	}
	for changed := true; changed; {
		changed = false
		for _, fn := range fns {
			inf := infs.inferred[fn.Object().(*types.Func)]
			for i := range inf.Funcs {
				if !keeps(fn.Params[i]) {
					delete(inf.Funcs, i)
					changed = true
				}
			}
			for j := range inf.Results {
				re := &inf.Results[j]
				for k := range re.Funcs {
					for _, c := range results[fn][re.Index] {
						if re.Funcs[k] != 0 && !keeps(c.Params[k]) {
							delete(re.Funcs, k)
							changed = true
						}
					}
				}
			}
		}
	}

	queued := map[*ssa.Function]bool{}
	var queue []*ssa.Function
	enqueue := func(fns ...*ssa.Function) {
		for _, fn := range fns {
			if !queued[fn] {
				queued[fn] = true
				queue = append(queue, fn)
			}
		}
	}
	propagate := func() {
		for len(queue) > 0 {
			fn := queue[0]
			queue = queue[1:]
			queued[fn] = false
			obj := fn.Object().(*types.Func)
			inf := infs.inferred[obj]
			changed := false
			if inf.Effects != 0 {
				var lost contract.Effect
				check(res, cres, fn, inf.Effects, func(l contract.Effect, _ token.Pos, _ string, _ ...any) { lost |= l }, nil)
				if lost &= inf.Effects; lost != 0 {
					inf.Effects &^= lost
					changed = true
				}
			}
			for j := range inf.Results {
				re := &inf.Results[j]
				for _, c := range results[fn][re.Index] {
					if re.Effects == 0 {
						break
					}
					free := map[ssa.Value]bool{}
					for k := range re.Funcs {
						free[c.Params[k]] = true
					}
					var lost contract.Effect
					check(res, cres, c, re.Effects, func(l contract.Effect, _ token.Pos, _ string, _ ...any) { lost |= l }, free)
					if lost &= re.Effects; lost != 0 {
						re.Effects &^= lost
						changed = true
					}
				}
			}
			if changed {
				enqueue(callers[obj]...)
			}
		}
	}
	enqueue(fns...)
	propagate()

	// What is left of NoPanic holds for explicit panics and calls. The
	// prover shows there are no implicit ones either, using NoWrite, which
	// is now settled because no other effect's loss can remove it. A body
	// that fails gets another try assuming its pointer parameters aren't
	// nil, and keeps only the assumptions it needs, which its callers then
	// have to prove. Either outcome weakens what callers can rely on, so
	// they are proved again, until nothing changes: a function's assumptions
	// only grow, until it loses NoPanic.
	p := prove.New(pass, cres, infs)

	// Ensures, by Houdini's algorithm: each function starts with every
	// candidate postcondition and loses those that some return doesn't meet,
	// taking callees' remaining candidates, its own included, as facts. A
	// function that loses one has its callers checked again, until nothing
	// changes. What is left holds together: each return meets them all when
	// every call returns what its callee's set says. They only need NoWrite,
	// so they are settled before NoPanic, which uses them.
	// cands holds each function's remaining candidates; its Ensures, which
	// callers see, leaves out those that others imply.
	cands := map[*ssa.Function][]contract.Pred{}
	var houdini []*ssa.Function
	toCheck := map[*ssa.Function]bool{}
	check := func(fns ...*ssa.Function) {
		for _, fn := range fns {
			if !toCheck[fn] && len(cands[fn]) > 0 {
				toCheck[fn] = true
				houdini = append(houdini, fn)
			}
		}
	}
	for _, fn := range fns {
		if c := candidates(fn); len(c) > 0 {
			cands[fn] = c
			infs.inferred[fn.Object().(*types.Func)].Ensures = implied(c)
		}
	}
	// Callees first, so that most functions are checked once.
	check(calleesFirst(fns, callers)...)
	for len(houdini) > 0 {
		fn := houdini[0]
		houdini = houdini[1:]
		toCheck[fn] = false
		obj := fn.Object().(*types.Func)
		var requires []contract.Pred
		if c := cres.Contracts[obj]; c != nil {
			requires = c.Requires
		}
		// The prover only needs the candidates that the returned values
		// don't settle.
		cs := cands[fn]
		decided := decide(fn, cs)
		var open []contract.Pred
		for i, d := range decided {
			if d == 0 {
				open = append(open, cs[i])
			}
		}
		var holds []bool
		if len(open) > 0 {
			holds = p.Holds(fn, requires, open)
		}
		var kept []contract.Pred
		k := 0
		for i, d := range decided {
			switch d {
			case 1:
				kept = append(kept, cs[i])
			case 0:
				if holds[k] {
					kept = append(kept, cs[i])
				}
				k++
			}
		}
		if len(kept) < len(cs) {
			cands[fn] = kept
			infs.inferred[obj].Ensures = implied(kept)
			check(callers[obj]...)
		}
	}

	implicit := func(fn *ssa.Function, own *contract.Contract) bool {
		for i, b := range bodies(cres, fn) {
			if i > 0 {
				own = nil // a closure has no contract of its own
			}
			if !p.NoPanic(b, own) {
				return false
			}
		}
		return true
	}
	var proofs []*ssa.Function
	toProve := map[*ssa.Function]bool{}
	reprove := func(fns ...*ssa.Function) {
		for _, fn := range fns {
			if !toProve[fn] {
				toProve[fn] = true
				proofs = append(proofs, fn)
			}
		}
	}
	reprove(fns...)
	for len(proofs) > 0 {
		for len(proofs) > 0 {
			fn := proofs[0]
			proofs = proofs[1:]
			toProve[fn] = false
			obj := fn.Object().(*types.Func)
			inf := infs.inferred[obj]
			lost := false
			if inf.Effects&contract.NoPanic != 0 {
				own := cres.Contracts[obj]
				assuming := func(ps []int) *contract.Contract {
					var preds []contract.Pred
					for _, i := range ps {
						preds = append(preds, nonNil(obj, i))
					}
					return withRequires(own, preds...)
				}
				ptrs := pointerParams(fn)
				switch {
				case len(inf.NonNil) == 0 && implicit(fn, own):
				case len(ptrs) > 0 && implicit(fn, assuming(ptrs)):
					// Drop each assumption that the body doesn't need,
					// keeping those from earlier rounds so that callers'
					// obligations only grow.
					need := ptrs
					if len(ptrs) <= maxMinimize {
						for _, i := range ptrs {
							if slices.Contains(inf.NonNil, i) {
								continue
							}
							without := slices.DeleteFunc(slices.Clone(need), func(k int) bool { return k == i })
							if implicit(fn, assuming(without)) {
								need = without
							}
						}
					}
					if !slices.Equal(need, inf.NonNil) {
						inf.NonNil = need
						lost = true
					}
				default:
					inf.Effects &^= contract.NoPanic
					inf.NonNil = nil
					lost = true
				}
			}
			for j := range inf.Results {
				re := &inf.Results[j]
				for _, c := range results[fn][re.Index] {
					if re.Effects&contract.NoPanic != 0 && !implicit(c, nil) {
						re.Effects &^= contract.NoPanic
						lost = true
					}
				}
			}
			if lost {
				enqueue(callers[obj]...)
				reprove(callers[obj]...)
			}
		}
		propagate()
	}

	for _, fn := range fns {
		obj := fn.Object().(*types.Func)
		inf := infs.inferred[obj]
		if len(inf.Funcs) == 0 {
			inf.Funcs = nil
		}
		var kept []ResultEffects
		for _, re := range inf.Results {
			if len(re.Funcs) == 0 {
				re.Funcs = nil
			}
			if re.Effects != 0 || re.Funcs != nil {
				kept = append(kept, re)
			}
		}
		inf.Results = kept
		if len(inf.Ensures) == 0 {
			inf.Ensures = nil
		}
		if inf.Effects != 0 || inf.Funcs != nil || inf.Results != nil || inf.Ensures != nil {
			pass.ExportObjectFact(obj, inf)
		}
	}
	return infs, nil
}

// recursion refuses calls by a Terminates function to a function of this
// package that can call it back, and returns the NoPanic functions that can
// call themselves. The call graph has an edge for every static
// call, with a closure's calls counted as its enclosing function's, which only
// adds edges. A cycle can't leave the package through static calls, because
// imports are acyclic, nor through dynamic calls, which Terminates functions
// can't make and only Terminates functions can be called.
func recursion(pass *analysis.Pass, res *Result, cres *contract.Result, ssaRes *buildssa.SSA) []Recursive {
	top := func(fn *ssa.Function) *types.Func {
		for fn.Parent() != nil {
			fn = fn.Parent()
		}
		obj, _ := fn.Object().(*types.Func)
		return obj
	}
	calls := map[*types.Func]map[*types.Func]bool{}
	type site struct {
		pos    token.Pos
		callee *types.Func
	}
	sites := map[*types.Func][]site{}
	for _, fn := range ssaRes.SrcFuncs {
		from := top(fn)
		if from == nil {
			continue
		}
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				call, ok := instr.(ssa.CallInstruction)
				if _, isGo := instr.(*ssa.Go); !ok || isGo {
					continue
				}
				callee := call.Common().StaticCallee()
				if callee == nil || callee.Parent() != nil {
					continue
				}
				to, ok := callee.Object().(*types.Func)
				if !ok || to.Pkg() != pass.Pkg {
					continue
				}
				to = to.Origin()
				if calls[from] == nil {
					calls[from] = map[*types.Func]bool{}
				}
				calls[from][to] = true
				sites[from] = append(sites[from], site{position(instr, fn), to})
			}
		}
	}
	reaches := func(from, target *types.Func) bool {
		seen := map[*types.Func]bool{}
		stack := []*types.Func{from}
		for len(stack) > 0 {
			f := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if f == target {
				return true
			}
			if seen[f] {
				continue
			}
			seen[f] = true
			for g := range calls[f] {
				stack = append(stack, g)
			}
		}
		return false
	}
	for fn, ss := range sites {
		c := cres.Contracts[fn]
		if c == nil || c.Effects&contract.Terminates == 0 || c.Trusted != "" {
			continue
		}
		for _, st := range ss {
			if reaches(st.callee, fn) {
				pass.Reportf(st.pos, "Terminates: calls %s, which can call %s again; recursion isn't supported", st.callee.Name(), fn.Name())
			}
		}
	}
	var out []Recursive
	for fn := range calls {
		noPanic := res.Effects(fn)&contract.NoPanic != 0
		if inf := res.inferredOf(fn); inf != nil && inf.Effects&contract.NoPanic != 0 {
			noPanic = true // also when it needs non-nil pointers
		}
		if !noPanic {
			continue
		}
		// The shortest cycle, by a breadth-first search from fn's callees.
		prev := map[*types.Func]*types.Func{}
		queue := []*types.Func{fn}
		found := false
		for len(queue) > 0 && !found {
			f := queue[0]
			queue = queue[1:]
			for g := range calls[f] {
				if g == fn {
					prev[fn] = f
					found = true
					break
				}
				if _, seen := prev[g]; !seen {
					prev[g] = f
					queue = append(queue, g)
				}
			}
		}
		if !found {
			continue
		}
		var via []*types.Func
		for f := prev[fn]; f != fn; f = prev[f] {
			via = append([]*types.Func{f}, via...)
		}
		out = append(out, Recursive{fn.Pos(), fn, via})
	}
	return out
}

// scoped proves a Scoped promise: v, a func parameter, is only called, deferred,
// compared with nil, or passed on to another Scoped parameter. Anything else, such as storing it,
// capturing it in a closure or starting it with go, could let it run after the
// call returns.
func scoped(res *Result, v ssa.Value, name string, decl token.Pos, rep reporter) {
	for _, r := range *v.Referrers() {
		switch r := r.(type) {
		case *ssa.ChangeType:
			scoped(res, r, name, decl, rep)
			continue
		case *ssa.BinOp:
			continue // a func can only be compared with nil, which keeps nothing
		case *ssa.Call, *ssa.Defer:
			common := r.(ssa.CallInstruction).Common()
			if fn := common.StaticCallee(); fn != nil && fn.Object() != nil && fn.Object().Pkg() != nil && fn.Object().Pkg().Path() == "miren.dev/proof/constrain" {
				continue // the contract itself, which never runs
			}
			ok := true
			for k, arg := range common.Args {
				if arg == v {
					ok = ok && passesScoped(res, common, k)
				}
			}
			if ok {
				continue
			}
		}
		pos := r.Pos()
		// A captured parameter is stored to a cell that the func literal
		// binds; point at the literal.
		if st, ok := r.(*ssa.Store); ok {
			if cell, ok := st.Addr.(*ssa.Alloc); ok {
				for _, u := range *cell.Referrers() {
					if mc, ok := u.(*ssa.MakeClosure); ok {
						pos = mc.Fn.Pos()
					}
				}
			}
		}
		if mc, ok := r.(*ssa.MakeClosure); ok {
			pos = mc.Fn.Pos()
		}
		if !pos.IsValid() {
			pos = decl
		}
		rep(contract.Scoped, pos, "constrain.Scoped: may keep %s past the call, since only calling it, comparing it with nil or passing it to a Scoped parameter is allowed", name)
	}
}

// passesScoped reports whether argument k of a call goes to a parameter with
// a Scoped contract.
func passesScoped(res *Result, common *ssa.CallCommon, k int) bool {
	if common.IsInvoke() {
		return false
	}
	fn := common.StaticCallee()
	if fn == nil {
		return false
	}
	obj, ok := fn.Object().(*types.Func)
	if !ok {
		return false
	}
	return res.FuncsOf(obj)[k]&contract.Scoped != 0
}

// conversion checks that a value converted to an interface whose methods
// have contracts has methods that keep them.
func conversion(pass *analysis.Pass, res *Result, cres *contract.Result, instr ssa.Instruction, pos token.Pos) {
	var src, dst types.Type
	switch i := instr.(type) {
	case *ssa.MakeInterface:
		src, dst = i.X.Type(), i.Type()
	case *ssa.ChangeInterface:
		src, dst = i.X.Type(), i.Type()
	case *ssa.ChangeType:
		// go/ssa converts between interfaces with the same methods, and
		// from a type parameter to an interface, with ChangeType.
		src, dst = i.X.Type(), i.Type()
	case *ssa.TypeAssert:
		if m := contracted(cres, i.AssertedType); m != nil {
			pass.Reportf(pos, "%s: asserting to %s can't check that the dynamic type keeps %s's contract", declaredEffects(cres, m), i.AssertedType, m.Name())
		}
		return
	default:
		return
	}
	iface, ok := dst.Underlying().(*types.Interface)
	if !ok {
		return
	}
	_, isParam := types.Unalias(src).(*types.TypeParam)
	for m := range iface.Methods() {
		m = m.Origin()
		if !isParam {
			obj, _, _ := types.LookupFieldOrMethod(src, false, m.Pkg(), m.Name())
			if impl, ok := obj.(*types.Func); ok && hasFuncs(cres, impl.Origin()) {
				pass.Reportf(pos, "%s has Func contracts, so it can't be called through %s", impl.FullName(), dst)
			}
		}
		want := contractOf(cres, m)
		if want == 0 {
			continue
		}
		if isParam {
			pass.Reportf(pos, "%s: converting type parameter %s to %s can't check that every instantiation keeps %s's contract", want, src, dst, m.Name())
			continue
		}
		obj, _, _ := types.LookupFieldOrMethod(src, false, m.Pkg(), m.Name())
		impl, ok := obj.(*types.Func)
		if !ok {
			continue
		}
		impl = impl.Origin()
		if missing := want &^ promised(res, cres, impl, res.Effects(impl), want, pos); missing != 0 {
			pass.Reportf(pos, "%s: converts %s to %s, but %s does not promise %s", missing, src, dst, impl.FullName(), missing)
		}
	}
}

func hasFuncs(cres *contract.Result, fn *types.Func) bool {
	c := cres.Contracts[fn]
	return c != nil && len(c.Funcs) > 0
}

// funcArgs checks the functions passed for parameters with Func contracts,
// and that a function with such contracts is only ever called directly, so
// that every call passes through this check.
func funcArgs(pass *analysis.Pass, res *Result, cres *contract.Result, instr ssa.Instruction, pos token.Pos) {
	var callee ssa.Value
	if call, ok := instr.(ssa.CallInstruction); ok {
		common := call.Common()
		callee = common.Value
		if fn := common.StaticCallee(); fn != nil {
			if obj, ok := fn.Object().(*types.Func); ok {
				if c := cres.Contracts[obj.Origin()]; c != nil {
					for i, want := range c.Funcs {
						if i < len(common.Args) {
							passed(pass, res, cres, common.Args[i], paramName(obj, i), want, pos)
						}
					}
				}
			}
		}
	}
	if _, ok := instr.(*ssa.MakeClosure); ok {
		return // a method value is reported where it is used
	}
	for _, op := range instr.Operands(nil) {
		v := *op
		if v == callee {
			continue
		}
		var fn *ssa.Function
		switch x := v.(type) {
		case *ssa.Function:
			fn = x
		case *ssa.MakeClosure:
			if f := x.Fn.(*ssa.Function); f.Synthetic != "" {
				fn = f // a method value
			}
		}
		if fn == nil {
			continue
		}
		if obj, ok := fn.Object().(*types.Func); ok && hasFuncs(cres, obj.Origin()) {
			pass.Reportf(pos, "%s has Func contracts, so it can only be called directly", obj.FullName())
		}
	}
}

// paramName names parameter i of fn, counting the receiver as 0. A function
// from another package has no SSA parameters, so this reads its signature.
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

// passed checks that a function passed for a parameter keeps its Func
// contract.
func passed(pass *analysis.Pass, res *Result, cres *contract.Result, arg ssa.Value, param string, want contract.Effect, pos token.Pos) {
	for {
		ct, ok := arg.(*ssa.ChangeType)
		if !ok {
			break
		}
		arg = ct.X
	}
	want &^= contract.Scoped // a promise of the callee, not of what is passed
	want &^= elsewhere
	if want == 0 {
		return
	}
	var fn *ssa.Function
	switch a := arg.(type) {
	case *ssa.Const:
		pass.Reportf(pos, "%s: passes nil for %s, which is called", want, param)
		return
	case *ssa.Function:
		fn = a
	case *ssa.MakeClosure:
		fn = a.Fn.(*ssa.Function)
	default:
		have, ok := cres.FuncEffects(arg)
		if missing := want &^ have; !ok || missing != 0 {
			pass.Reportf(pos, "%s: can't show that the function passed for %s promises %s", want&^have, param, want&^have)
		}
		return
	}
	if _, ok := fn.Syntax().(*ast.FuncLit); ok {
		check(res, cres, fn, want, reportTo(pass), nil) // a closure keeps it by its body
		return
	}
	obj, ok := fn.Object().(*types.Func)
	if !ok {
		pass.Reportf(pos, "%s: can't show that the function passed for %s promises %s", want, param, want)
		return
	}
	if missing := want &^ promised(res, cres, obj.Origin(), res.Effects(obj), want, pos); missing != 0 {
		pass.Reportf(pos, "%s: passes %s for %s, which does not promise %s", missing, obj.FullName(), param, missing)
	}
}

// contracted returns a method of t with an effect contract, if t is such an
// interface.
func contracted(cres *contract.Result, t types.Type) *types.Func {
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return nil
	}
	for m := range iface.Methods() {
		if declaredEffects(cres, m.Origin()) != 0 {
			return m
		}
	}
	return nil
}

// contractOf returns the effects that fn's contract promises and this pass
// proves.
func contractOf(cres *contract.Result, fn *types.Func) contract.Effect {
	return declaredEffects(cres, fn) &^ elsewhere
}

// elsewhere holds the effects that other passes prove: NoLock the locks
// pass, and NoOverflow obligations, which asks nothing of callees.
const elsewhere = contract.NoLock | contract.NoOverflow

// declaredEffects returns every effect that fn's contract promises.
func declaredEffects(cres *contract.Result, fn *types.Func) contract.Effect {
	if c := cres.Contracts[fn]; c != nil {
		return c.Effects
	}
	return 0
}

// promised returns the effects that fn promises out of want, given what its
// contract and inference give it, recording any that come from inference or
// the trusted table.
func promised(res *Result, cres *contract.Result, fn *types.Func, have, want contract.Effect, pos token.Pos) contract.Effect {
	if inferred := want & have &^ contractOf(res.cres, fn); inferred != 0 {
		res.InferredCalls = append(res.InferredCalls, TrustedCall{Pos: pos, Callee: fn.FullName(), Effects: inferred})
	}
	var assumed contract.Effect
	for _, e := range contract.Effects {
		if want&e != 0 && have&e == 0 && fn.Pkg() != nil && (trusted[e][fn.Pkg().Path()] || contract.StdEffects(fn)&e != 0) {
			assumed |= e
		}
	}
	if assumed != 0 {
		res.TrustedCalls = append(res.TrustedCalls, TrustedCall{Pos: pos, Callee: fn.FullName(), Effects: assumed})
	}
	return have | assumed
}

// check reports what fn does that want forbids. Calls to the parameters in
// free are left to fn's caller, as calls to an iterator's yield are.
func check(res *Result, cres *contract.Result, fn *ssa.Function, want contract.Effect, rep reporter, free map[ssa.Value]bool) {
	for _, f := range bodies(cres, fn) {
		checkBody(res, cres, f, want, rep, free)
	}
}

// bodies returns fn and the closures in it that may run during a call to
// it, which a call to fn is checked with.
func bodies(cres *contract.Result, fn *ssa.Function) []*ssa.Function {
	out := []*ssa.Function{fn}
	returned := returnedOnly(fn)
	for _, anon := range fn.AnonFuncs {
		if lit, ok := anon.Syntax().(*ast.FuncLit); ok && cres.Predicates[lit] {
			continue // a predicate never runs
		}
		if returned[anon] {
			continue // it runs only when the caller calls the result
		}
		out = append(out, bodies(cres, anon)...)
	}
	return out
}

func checkBody(res *Result, cres *contract.Result, fn *ssa.Function, want contract.Effect, rep reporter, free map[ssa.Value]bool) {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			pos := position(instr, fn)
			if isPredicate(cres, instr) {
				continue // the compiler drops a closure that is never called
			}
			if a, ok := instr.(*ssa.Alloc); ok && stackInGc(cres, a) {
				continue
			}
			if eff, why := direct(instr); eff&want != 0 {
				rep(eff&want, pos, "%s: %s", eff&want, why)
			}
			if call, ok := instr.(ssa.CallInstruction); ok {
				checkCall(res, cres, call, want, pos, rep, free)
			}
		}
	}
}

func isPredicate(cres *contract.Result, v any) bool {
	mc, ok := v.(*ssa.MakeClosure)
	if !ok {
		return false
	}
	lit, ok := mc.Fn.(*ssa.Function).Syntax().(*ast.FuncLit)
	return ok && cres.Predicates[lit]
}

// stackInGc reports whether go/ssa marks a variable as heap allocated only for
// reasons that the gc compiler sees through: it is captured by predicates that
// never run, or it is the backing array of append's arguments.
func stackInGc(cres *contract.Result, a *ssa.Alloc) bool {
	if !a.Heap {
		return false
	}
	if a.Comment == "varargs" {
		for _, r := range *a.Referrers() {
			if s, ok := r.(*ssa.Slice); ok {
				for _, rr := range *s.Referrers() {
					if c, ok := rr.(*ssa.Call); ok {
						if b, ok := c.Call.Value.(*ssa.Builtin); ok && b.Name() == "append" {
							return true
						}
					}
				}
			}
		}
		return false
	}
	captured := false
	for _, r := range *a.Referrers() {
		switch r := r.(type) {
		case *ssa.DebugRef:
		case *ssa.Store:
			if r.Addr != a {
				return false // the variable's address is stored somewhere
			}
		case *ssa.UnOp:
			if r.Op != token.MUL {
				return false
			}
		default:
			if !isPredicate(cres, r) {
				return false
			}
			captured = true
		}
	}
	return captured
}

// position finds a source position for an instruction. Implicit conversions
// have none, so it falls back to the instruction that uses the value.
func position(instr ssa.Instruction, fn *ssa.Function) token.Pos {
	if p := instr.Pos(); p.IsValid() {
		return p
	}
	if call, ok := instr.(ssa.CallInstruction); ok {
		if p := contract.CallPos(call); p.IsValid() {
			return p
		}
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

// direct reports an effect that an instruction has on its own.
func direct(instr ssa.Instruction) (contract.Effect, string) {
	switch i := instr.(type) {
	case *ssa.Send:
		return contract.NoBlock | contract.NoWrite, "channel send may block and synchronizes"
	case *ssa.UnOp:
		if i.Op == token.ARROW {
			return contract.NoBlock | contract.NoWrite, "channel receive may block and synchronizes"
		}
	case *ssa.Select:
		if i.Blocking {
			return contract.NoBlock | contract.NoWrite, "select without default may block and synchronizes"
		}
		return contract.NoWrite, "select synchronizes"
	case *ssa.Store:
		if !fresh(i.Addr) {
			return contract.NoWrite, "store to memory that may exist before the call"
		}
	case *ssa.MapUpdate:
		if !hashes(i.Key) {
			return contract.NoPanic, "a map key whose dynamic type isn't comparable panics"
		}
		if _, ok := i.Map.(*ssa.MakeMap); !ok {
			return contract.NoWrite, "write to a map that may exist before the call"
		}
	case *ssa.Lookup:
		if _, ok := i.X.Type().Underlying().(*types.Map); ok && !hashes(i.Index) {
			return contract.NoPanic, "a map key whose dynamic type isn't comparable panics"
		}
	case *ssa.Call:
		if b, ok := i.Call.Value.(*ssa.Builtin); ok && b.Name() == "delete" && !hashes(i.Call.Args[1]) {
			return contract.NoPanic, "a map key whose dynamic type isn't comparable panics"
		}
	case *ssa.Panic:
		return contract.NoPanic, "explicit panic"
	case *ssa.TypeAssert:
		if !i.CommaOk {
			return contract.NoPanic, "type assertion without ok may panic"
		}
	case *ssa.Alloc:
		if i.Heap {
			return contract.NoAlloc, "value escapes to the heap"
		}
	case *ssa.MakeSlice, *ssa.MakeMap, *ssa.MakeChan, *ssa.MakeClosure, *ssa.MakeInterface:
		return contract.NoAlloc, "may allocate"
	case *ssa.Go:
		return contract.NoAlloc | contract.NoWrite, "starting a goroutine allocates and lets it write"
	case *ssa.BinOp:
		if (i.Op == token.EQL || i.Op == token.NEQ) && !hashes(i.X) && !hashes(i.Y) {
			return contract.NoPanic, "comparing values whose dynamic type isn't comparable panics"
		}
		if t, ok := i.X.Type().Underlying().(*types.Basic); ok && t.Info()&types.IsString != 0 && i.Op == token.ADD {
			return contract.NoAlloc, "string concatenation allocates"
		}
	}
	return 0, ""
}

// calleesFirst orders fns so that each comes after the functions it calls,
// apart from calls within a cycle, by a depth-first walk in fns' order.
func calleesFirst(fns []*ssa.Function, callers map[*types.Func][]*ssa.Function) []*ssa.Function {
	callees := map[*ssa.Function][]*ssa.Function{}
	for _, fn := range fns {
		for _, c := range callers[fn.Object().(*types.Func)] {
			callees[c] = append(callees[c], fn)
		}
	}
	var out []*ssa.Function
	seen := map[*ssa.Function]bool{}
	var walk func(fn *ssa.Function)
	walk = func(fn *ssa.Function) {
		if seen[fn] {
			return
		}
		seen[fn] = true
		for _, c := range callees[fn] {
			walk(c)
		}
		out = append(out, fn)
	}
	for _, fn := range fns {
		walk(fn)
	}
	return out
}

// pointerParams returns the indexes of fn's pointer parameters, counting the
// receiver as 0.
func pointerParams(fn *ssa.Function) []int {
	var out []int
	for i, p := range fn.Params {
		if _, ok := p.Type().Underlying().(*types.Pointer); ok {
			out = append(out, i)
		}
	}
	return out
}

// maxMinimize bounds the pointer parameters whose assumptions inference
// tries to drop one at a time. A function with more assumes them all.
const maxMinimize = 8

// withRequires returns c with more preconditions.
func withRequires(c *contract.Contract, ps ...contract.Pred) *contract.Contract {
	out := &contract.Contract{}
	if c != nil {
		out.Requires = slices.Clone(c.Requires)
	}
	out.Requires = append(out.Requires, ps...)
	return out
}

// hashes reports whether comparing or hashing v can't panic. That happens
// only when v holds an interface, or is a type parameter that an interface
// may instantiate, whose dynamic type isn't comparable. Comparing with nil,
// or with a value of a comparable type converted to an interface, can't
// panic, because values of different dynamic types are unequal without being
// compared.
func hashes(v ssa.Value) bool {
	if c, ok := v.(*ssa.Const); ok && c.Value == nil {
		return true
	}
	if mi, ok := v.(*ssa.MakeInterface); ok {
		v = mi.X
	}
	var may func(t types.Type) bool
	may = func(t types.Type) bool {
		switch u := t.Underlying().(type) {
		case *types.Interface: // including a type parameter's constraint
			return true
		case *types.Struct:
			for f := range u.Fields() {
				if may(f.Type()) {
					return true
				}
			}
		case *types.Array:
			return may(u.Elem())
		}
		return false
	}
	return !may(v.Type())
}

// resultClosures returns, for each func result of fn that every return gives
// as a closure of fn, those closures.
func resultClosures(fn *ssa.Function) map[int][]*ssa.Function {
	sig := fn.Signature
	var rets []*ssa.Return
	for _, b := range fn.Blocks {
		if r, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
			rets = append(rets, r)
		}
	}
	if len(rets) == 0 {
		return nil
	}
	out := map[int][]*ssa.Function{}
	for i := range sig.Results().Len() {
		if _, ok := sig.Results().At(i).Type().Underlying().(*types.Signature); !ok {
			continue
		}
		var cs []*ssa.Function
		for _, r := range rets {
			v := r.Results[i]
			for {
				ct, ok := v.(*ssa.ChangeType)
				if !ok {
					break
				}
				v = ct.X
			}
			if mc, ok := v.(*ssa.MakeClosure); ok {
				v = mc.Fn
			}
			c, ok := v.(*ssa.Function)
			if !ok || c.Parent() != fn {
				cs = nil
				break
			}
			cs = append(cs, c)
		}
		if cs != nil {
			out[i] = cs
		}
	}
	return out
}

// returnedOnly returns the closures of fn that it only returns, which run
// only when its caller calls them.
func returnedOnly(fn *ssa.Function) map[*ssa.Function]bool {
	out := map[*ssa.Function]bool{}
	for _, a := range fn.AnonFuncs {
		out[a] = true
	}
	var onlyReturned func(v ssa.Value) bool
	onlyReturned = func(v ssa.Value) bool {
		refs := v.Referrers()
		if refs == nil {
			return false
		}
		for _, r := range *refs {
			switch r := r.(type) {
			case *ssa.Return, *ssa.DebugRef:
			case *ssa.ChangeType:
				if !onlyReturned(r) {
					return false
				}
			default:
				return false
			}
		}
		return true
	}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if mc, ok := instr.(*ssa.MakeClosure); ok {
				if a := mc.Fn.(*ssa.Function); !onlyReturned(mc) {
					out[a] = false
				}
				continue
			}
			for _, op := range instr.Operands(nil) {
				a, ok := (*op).(*ssa.Function)
				if !ok || !out[a] {
					continue
				}
				// A closure without free variables is used as a value.
				switch i := instr.(type) {
				case *ssa.Return, *ssa.DebugRef:
				case *ssa.ChangeType:
					if !onlyReturned(i) {
						out[a] = false
					}
				default:
					out[a] = false
				}
			}
		}
	}
	return out
}

// nested reports whether v is a closure defined inside the function being
// checked, which check covers with it.
func nested(v ssa.Value) bool {
	for {
		ct, ok := v.(*ssa.ChangeType)
		if !ok {
			break
		}
		v = ct.X
	}
	if mc, ok := v.(*ssa.MakeClosure); ok {
		v = mc.Fn
	}
	fn, ok := v.(*ssa.Function)
	return ok && fn.Parent() != nil
}

// fresh reports whether an address is in a variable of this function or of
// a function it is nested in, whose memory the caller can't see.
func fresh(addr ssa.Value) bool {
	for {
		switch a := addr.(type) {
		case *ssa.FieldAddr:
			addr = a.X
		case *ssa.IndexAddr:
			if _, ok := a.X.Type().Underlying().(*types.Pointer); !ok {
				return false // an element of a slice
			}
			addr = a.X
		case *ssa.Alloc, *ssa.FreeVar:
			return true
		default:
			return false
		}
	}
}

func checkCall(res *Result, cres *contract.Result, call ssa.CallInstruction, want contract.Effect, pos token.Pos, rep reporter, free map[ssa.Value]bool) {
	if free[call.Common().Value] {
		return
	}
	if _, ok := call.(*ssa.Go); ok {
		want &^= contract.NoBlock | contract.NoPanic | contract.Terminates // the callee runs on another goroutine
		if want == 0 {
			return
		}
	}
	common := call.Common()
	if b, ok := common.Value.(*ssa.Builtin); ok {
		if b.Name() == "append" && want&contract.NoAlloc != 0 {
			rep(contract.NoAlloc, pos, "NoAlloc: append may allocate")
		}
		switch b.Name() {
		case "append", "copy", "clear", "close", "delete":
			if want&contract.NoWrite != 0 {
				rep(contract.NoWrite, pos, "NoWrite: %s may write memory that exists before the call", b.Name())
			}
		}
		return
	}
	if common.IsInvoke() {
		// Conversions to the interface keep its methods' contracts.
		m := common.Method.Origin()
		if missing := want &^ contractOf(cres, m); missing != 0 {
			rep(missing, pos, "%s: calls %s through an interface, which does not promise %s", missing, m.FullName(), missing)
		}
		return
	}
	if e, ok := cres.FuncEffects(common.Value); ok {
		// Callers pass only functions that keep the parameter's contract.
		if missing := want &^ e; missing != 0 {
			rep(missing, pos, "%s: calls a func parameter whose Func contract does not promise %s", missing, missing)
		}
		return
	}
	if fr, ok := res.FuncResult(common.Value); ok {
		if missing := want &^ fr.Effects; missing != 0 {
			rep(missing, pos, "%s: calls %s, which does not promise %s", missing, fr.Name, missing)
		}
		if kept := want & fr.Effects; kept != 0 {
			tc := TrustedCall{Pos: pos, Callee: fr.Name, Effects: kept}
			if fr.Table {
				res.TrustedCalls = append(res.TrustedCalls, tc)
			} else {
				res.InferredCalls = append(res.InferredCalls, tc)
			}
		}
		// Scoped parameters run during the call. A closure of this
		// function, such as a range loop's body, is checked with it;
		// anything else can't be.
		for k, arg := range common.Args {
			if fr.Funcs[k]&contract.Scoped != 0 && !nested(arg) {
				rep(want, pos, "%s: can't show that the function passed to %s promises %s", want, fr.Name, want)
			}
		}
		return
	}
	callee := common.StaticCallee()
	if callee == nil {
		rep(want, pos, "%s: dynamic call through %s; its effects are unknown", want, common.Value.Type())
		return
	}
	if callee.Parent() != nil {
		return // a closure in this function, checked with it
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return // synthetic wrapper; its target is checked where it is defined
	}
	obj = obj.Origin()
	if obj.Pkg() != nil && obj.Pkg().Path() == "miren.dev/proof/constrain" {
		return
	}
	if std := cres.Std[obj]; std != nil && len(std.Requires) > 0 && want&contract.NoPanic != 0 && (callee.Signature.Recv() == nil) != (obj.Signature().Recv() == nil) {
		// The table's NoPanic holds only under Requires about the
		// arguments, which a method value's wrapper hides from the prover.
		rep(contract.NoPanic, pos, "%s: calls %s through a method value, so what it needs to keep NoPanic can't be checked", contract.NoPanic, obj.FullName())
		want &^= contract.NoPanic
	}
	if table := want & contract.StdEffects(obj); table != 0 {
		want &^= stdArgsLack(res, cres, obj, common, table, pos, rep)
	}
	have := promised(res, cres, obj, res.CallEffects(callee), want, pos)
	if missing := want &^ have; missing != 0 {
		rep(missing, pos, "%s: calls %s, which does not promise %s", missing, obj.FullName(), missing)
	}
}

// stdArgsLack reports, and returns, the effects out of table that a call to
// obj, a function in the standard library table, doesn't keep because of its
// arguments: those that a function passed to a Scoped parameter doesn't
// promise, and NoPanic when the call compares values that can panic.
func stdArgsLack(res *Result, cres *contract.Result, obj *types.Func, common *ssa.CallCommon, table contract.Effect, pos token.Pos, rep reporter) contract.Effect {
	var lack contract.Effect
	for k, e := range cres.FuncsOf(obj) {
		if e&contract.Scoped == 0 || k >= len(common.Args) || nested(common.Args[k]) {
			continue // a closure of the caller is checked with it
		}
		if missing := table &^ funcValueEffects(res, cres, common.Args[k]) &^ lack; missing != 0 {
			rep(missing, pos, "%s: can't show that the function passed to %s promises %s", missing, obj.FullName(), missing)
			lack |= missing
		}
	}
	if table&contract.NoPanic != 0 && lack&contract.NoPanic == 0 && contract.StdCompares(obj) && len(common.Args) > 0 {
		elem := types.Type(nil)
		switch t := common.Args[0].Type().Underlying().(type) {
		case *types.Slice:
			elem = t.Elem()
		case *types.Map:
			elem = t.Elem()
		}
		if elem == nil || !strictlyComparable(elem) {
			rep(contract.NoPanic, pos, "%s: %s compares elements with ==, which panics on an interface holding an uncomparable value", contract.NoPanic, obj.FullName())
			lack |= contract.NoPanic
		}
	}
	return lack
}

// funcValueEffects returns what calling v, a func value, is known to keep:
// a func parameter's Func contract, or a declared function's contract,
// inference or table entry. An inferred NoPanic that needs arguments that
// aren't nil doesn't count, since nothing checks the arguments passed.
func funcValueEffects(res *Result, cres *contract.Result, v ssa.Value) contract.Effect {
	if e, ok := cres.FuncEffects(v); ok {
		return e
	}
	for {
		ct, ok := v.(*ssa.ChangeType)
		if !ok {
			break
		}
		v = ct.X
	}
	fn, ok := v.(*ssa.Function)
	if !ok || fn.Parent() != nil {
		return 0
	}
	obj, ok := fn.Object().(*types.Func)
	if !ok {
		return 0 // a wrapper, such as a method value's
	}
	e := res.CallEffects(fn)
	if len(res.Requires(fn)) > 0 {
		e &^= contract.NoPanic
	}
	if contract.StdCompares(obj) || len(cres.FuncsOf(obj)) > 0 {
		return e // its table effects depend on its arguments
	}
	return e | contract.StdEffects(obj)
}

// strictlyComparable reports whether == on values of type t can't panic: t
// holds no interface, which panics when its dynamic type isn't comparable.
// A type parameter may be an interface.
func strictlyComparable(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Interface:
		return false
	case *types.Array:
		return strictlyComparable(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if !strictlyComparable(f.Type()) {
				return false
			}
		}
	}
	return true
}
