// Package effects proves NoBlock, NoPanic, NoAlloc and NoWrite contracts. A function
// with an effect contract may not perform that effect itself, and may only call
// functions whose contracts, read as facts from their packages, promise at least
// as much. Calls whose target is unknown statically, through an interface or a
// func value, are refused.
package effects

import (
	"go/ast"
	"go/token"
	"go/types"
	"reflect"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

var Analyzer = &analysis.Analyzer{
	Name:       "effects",
	Doc:        "prove NoBlock, NoPanic, NoAlloc and NoWrite contracts",
	Requires:   []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer},
	ResultType: reflect.TypeOf((*Result)(nil)),
	Run:        run,
}

// Result lists the calls whose effects were taken from the trusted table.
type Result struct {
	TrustedCalls []TrustedCall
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
	res := &Result{}
	cres := pass.ResultOf[contract.Analyzer].(*contract.Result)
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)

	for _, fn := range ssaRes.SrcFuncs {
		obj, _ := fn.Object().(*types.Func)
		c := cres.Contracts[obj]
		if c == nil || c.Effects == 0 || c.Trusted != "" {
			continue
		}
		check(pass, res, cres, fn, c.Effects)
	}
	recursion(pass, cres, ssaRes)
	for _, fn := range ssaRes.SrcFuncs {
		if obj, ok := fn.Object().(*types.Func); ok && fn.Parent() == nil {
			if c := cres.Contracts[obj]; c != nil && c.Trusted == "" {
				for i, e := range c.Funcs {
					if e&contract.Scoped != 0 && i < len(fn.Params) {
						scoped(pass, cres, fn.Params[i], fn.Params[i].Name(), fn.Params[i].Pos())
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

// recursion refuses calls by a Terminates function to a function of this
// package that can call it back. The call graph has an edge for every static
// call, with a closure's calls counted as its enclosing function's, which only
// adds edges. A cycle can't leave the package through static calls, because
// imports are acyclic, nor through dynamic calls, which Terminates functions
// can't make and only Terminates functions can be called.
func recursion(pass *analysis.Pass, cres *contract.Result, ssaRes *buildssa.SSA) {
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
}

// scoped proves a Scoped promise: v, a func parameter, is only called, deferred,
// or passed on to another Scoped parameter. Anything else, such as storing it,
// capturing it in a closure or starting it with go, could let it run after the
// call returns.
func scoped(pass *analysis.Pass, cres *contract.Result, v ssa.Value, name string, decl token.Pos) {
	for _, r := range *v.Referrers() {
		switch r := r.(type) {
		case *ssa.ChangeType:
			scoped(pass, cres, r, name, decl)
			continue
		case *ssa.Call, *ssa.Defer:
			common := r.(ssa.CallInstruction).Common()
			if fn := common.StaticCallee(); fn != nil && fn.Object() != nil && fn.Object().Pkg() != nil && fn.Object().Pkg().Path() == "miren.dev/proof/constrain" {
				continue // the contract itself, which never runs
			}
			ok := true
			for k, arg := range common.Args {
				if arg == v {
					ok = ok && passesScoped(cres, common, k)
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
		pass.Reportf(pos, "constrain.Scoped: may keep %s past the call, since only calling it or passing it to a Scoped parameter is allowed", name)
	}
}

// passesScoped reports whether argument k of a call goes to a parameter with
// a Scoped contract.
func passesScoped(cres *contract.Result, common *ssa.CallCommon, k int) bool {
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
	c := cres.Contracts[obj.Origin()]
	return c != nil && c.Funcs[k]&contract.Scoped != 0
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
			pass.Reportf(pos, "%s: asserting to %s can't check that the dynamic type keeps %s's contract", contractOf(cres, m), i.AssertedType, m.Name())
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
		if missing := want &^ promised(res, cres, impl, want, pos); missing != 0 {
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
		check(pass, res, cres, fn, want) // a closure keeps it by its body
		return
	}
	obj, ok := fn.Object().(*types.Func)
	if !ok {
		pass.Reportf(pos, "%s: can't show that the function passed for %s promises %s", want, param, want)
		return
	}
	if missing := want &^ promised(res, cres, obj.Origin(), want, pos); missing != 0 {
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
		if contractOf(cres, m.Origin()) != 0 {
			return m
		}
	}
	return nil
}

func contractOf(cres *contract.Result, fn *types.Func) contract.Effect {
	if c := cres.Contracts[fn]; c != nil {
		return c.Effects
	}
	return 0
}

// promised returns the effects that fn promises out of want, recording any
// that come from the trusted table.
func promised(res *Result, cres *contract.Result, fn *types.Func, want contract.Effect, pos token.Pos) contract.Effect {
	have := contractOf(cres, fn)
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

func check(pass *analysis.Pass, res *Result, cres *contract.Result, fn *ssa.Function, want contract.Effect) {
	for _, anon := range fn.AnonFuncs {
		if lit, ok := anon.Syntax().(*ast.FuncLit); ok && cres.Predicates[lit] {
			continue // a predicate never runs
		}
		check(pass, res, cres, anon, want)
	}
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
				pass.Reportf(pos, "%s: %s", eff&want, why)
			}
			if call, ok := instr.(ssa.CallInstruction); ok {
				checkCall(pass, res, cres, call, want, pos)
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
		if _, ok := i.Map.(*ssa.MakeMap); !ok {
			return contract.NoWrite, "write to a map that may exist before the call"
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
		if t, ok := i.X.Type().Underlying().(*types.Basic); ok && t.Info()&types.IsString != 0 && i.Op == token.ADD {
			return contract.NoAlloc, "string concatenation allocates"
		}
	}
	return 0, ""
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

func checkCall(pass *analysis.Pass, res *Result, cres *contract.Result, call ssa.CallInstruction, want contract.Effect, pos token.Pos) {
	if _, ok := call.(*ssa.Go); ok {
		want &^= contract.NoBlock | contract.NoPanic | contract.Terminates // the callee runs on another goroutine
		if want == 0 {
			return
		}
	}
	common := call.Common()
	if b, ok := common.Value.(*ssa.Builtin); ok {
		if b.Name() == "append" && want&contract.NoAlloc != 0 {
			pass.Reportf(pos, "NoAlloc: append may allocate")
		}
		switch b.Name() {
		case "append", "copy", "clear", "close", "delete":
			if want&contract.NoWrite != 0 {
				pass.Reportf(pos, "NoWrite: %s may write memory that exists before the call", b.Name())
			}
		}
		return
	}
	if common.IsInvoke() {
		// Conversions to the interface keep its methods' contracts.
		m := common.Method.Origin()
		if missing := want &^ contractOf(cres, m); missing != 0 {
			pass.Reportf(pos, "%s: calls %s through an interface, which does not promise %s", missing, m.FullName(), missing)
		}
		return
	}
	if e, ok := cres.FuncEffects(common.Value); ok {
		// Callers pass only functions that keep the parameter's contract.
		if missing := want &^ e; missing != 0 {
			pass.Reportf(pos, "%s: calls a func parameter whose Func contract does not promise %s", missing, missing)
		}
		return
	}
	callee := common.StaticCallee()
	if callee == nil {
		pass.Reportf(pos, "%s: dynamic call through %s; its effects are unknown", want, common.Value.Type())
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
	have := promised(res, cres, obj, want, pos)
	if missing := want &^ have; missing != 0 {
		pass.Reportf(pos, "%s: calls %s, which does not promise %s", missing, obj.FullName(), missing)
	}
}
