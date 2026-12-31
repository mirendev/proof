// Package contract reads each function's constrain calls, checks that they are
// well formed, and exports them as facts so passes in other packages can read a
// callee's contract without seeing its body.
package contract

import (
	"bytes"
	"encoding/gob"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"reflect"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
	"golang.org/x/tools/go/types/typeutil"
)

const constrainPath = "miren.dev/proof/constrain"

// Effect is a set of effects that a function promises not to have.
type Effect uint8

const (
	NoBlock Effect = 1 << iota
	NoPanic
	NoAlloc
	NoWrite
	Terminates
	// Scoped promises, for a func parameter, that the function calls it only
	// before returning and never keeps it. It isn't in Effects, since a
	// function body can't promise it.
	Scoped
	// NoLock promises that the function acquires no lock that has a
	// LockLevel, itself or through its calls. The locks pass proves it,
	// not effects, so it isn't in Effects either. NoBlock implies it.
	NoLock
	// NoOverflow promises that the function's own integer arithmetic and
	// conversions don't wrap. The prover checks it in obligations, and it
	// says nothing about callees, so it isn't in Effects either.
	NoOverflow
)

// Effects lists every effect.
var Effects = []Effect{NoBlock, NoPanic, NoAlloc, NoWrite, Terminates}

var effectNames = map[string]Effect{"NoBlock": NoBlock, "NoPanic": NoPanic, "NoAlloc": NoAlloc, "NoWrite": NoWrite, "Terminates": Terminates, "Scoped": Scoped, "NoLock": NoLock, "NoOverflow": NoOverflow}

func (e Effect) String() string {
	var names []string
	for _, n := range []string{"NoBlock", "NoLock", "NoPanic", "NoAlloc", "NoWrite", "Terminates", "NoOverflow", "Scoped"} {
		if e&effectNames[n] != 0 {
			names = append(names, n)
		}
	}
	return strings.Join(names, "|")
}

// Contract is the fact exported for each function that declares constraints.
type Contract struct {
	Effects  Effect
	Trusted  string // reason given to constrain.Trusted, if any
	Requires []Pred
	Ensures  []Pred
	Holds    []LockReq
	// Funcs holds the effects that func-valued parameters promise, by
	// parameter index, counting the receiver as parameter 0.
	Funcs ParamEffects
	// Needs holds the capabilities that a Needs clause allows, if there is
	// one.
	Needs Caps
	// Cancelable is 1 plus the index of the context parameter that a
	// Cancelable clause names, counting the receiver as 0, or 0 without one.
	Cancelable int
	// Takes lists the parameters that a Takes clause names, counting the
	// receiver as 0, in order.
	Takes []int
	// Borrowed marks a method whose reference results borrow from its
	// receiver.
	Borrowed bool
	// HasFails marks a Fails clause, and Fails lists the errors it allows,
	// sorted.
	HasFails bool
	Fails    []ErrKind
}

func (*Contract) AFact() {}

// ParamEffects holds what func parameters promise, by parameter index. It
// encodes in index order: go vet keys an importer's cached facts on the bytes
// of this package's, and gob would write a map in random order.
type ParamEffects map[int]Effect

type paramEffect struct {
	Index  int
	Effect Effect
}

func (p ParamEffects) GobEncode() ([]byte, error) {
	list := make([]paramEffect, 0, len(p))
	for i, e := range p {
		list = append(list, paramEffect{i, e})
	}
	slices.SortFunc(list, func(a, b paramEffect) int { return a.Index - b.Index })
	var b bytes.Buffer
	err := gob.NewEncoder(&b).Encode(list)
	return b.Bytes(), err
}

func (p *ParamEffects) GobDecode(data []byte) error {
	var list []paramEffect
	if err := gob.NewDecoder(bytes.NewReader(data)).Decode(&list); err != nil {
		return err
	}
	*p = ParamEffects{}
	for _, pe := range list {
		(*p)[pe.Index] = pe.Effect
	}
	return nil
}

func (c *Contract) String() string {
	s := fmt.Sprintf("contract(%v trusted=%q requires=%d", c.Effects, c.Trusted, len(c.Requires))
	if len(c.Holds) > 0 {
		s += fmt.Sprintf(" holds=%d", len(c.Holds))
	}
	for i := range 8 {
		if e, ok := c.Funcs[i]; ok {
			s += fmt.Sprintf(" func%d=%v", i, e)
		}
	}
	if c.Needs.Declared() {
		s += fmt.Sprintf(" needs=%v", c.Needs.Set())
	}
	if c.Cancelable > 0 {
		s += fmt.Sprintf(" cancelable=%d", c.Cancelable-1)
	}
	if len(c.Takes) > 0 {
		s += fmt.Sprintf(" takes=%v", c.Takes)
	}
	if c.Borrowed {
		s += " borrowed"
	}
	if c.HasFails {
		s += fmt.Sprintf(" fails=%v", c.Fails)
	}
	return s + ")"
}

// Result is what this pass hands to later passes in the same package.
type Result struct {
	// Contracts holds the contracts of this package and of its dependencies.
	Contracts map[*types.Func]*Contract
	// Predicates holds every closure passed to Requires, Ensures or Assume.
	// They never run, so effect passes skip them.
	Predicates map[*ast.FuncLit]bool
	// Assumes holds each constrain.Assume call in this package.
	Assumes map[*ast.CallExpr]*Assumption
	// Types holds the lock rules of types in this package and its
	// dependencies.
	Types map[*types.TypeName]*TypeContract
	// Std holds the contracts of the standard library functions that this
	// package uses, from the trusted tables in std.go: Ensures and Scoped
	// parameters only.
	Std map[*types.Func]*Contract
	// PackageNeeds holds the capabilities that a Needs in a func _() block
	// allows every function of this package, if there is one.
	PackageNeeds Caps
	// Checked is whether the package-wide checks, such as lock balance and
	// resource release, run in this package: it imports constrain, or its
	// path matches the -checked flag.
	Checked bool
	// Foreign holds the methods of interfaces declared in other packages
	// that a Method rule in this package gives effects, where the rule is.
	// This package's calls rely on them and its conversions are checked;
	// implementations converted in other packages are trusted.
	Foreign map[*types.Func]token.Pos

	methods []*types.Func // interface methods of this package given contracts here
	// calls lists the methods that predicates call, checked once every
	// contract in the package is read.
	calls []predCall
	pkg   string // this package's path
}

var Analyzer = &analysis.Analyzer{
	Name:       "contract",
	Doc:        "check the form of constrain calls and export them as facts",
	Requires:   []*analysis.Analyzer{inspect.Analyzer},
	FactTypes:  []analysis.Fact{(*Contract)(nil), (*TypeContract)(nil)},
	ResultType: reflect.TypeOf((*Result)(nil)),
	Run:        run,
}

// probe adds the effects it names, such as "NoPanic", to every function that
// isn't Trusted, so that the proofs run on code that has no contracts. The
// corpus uses it to exercise the passes on real modules; its findings measure
// how much the prover can show, not bugs.
var probe string

// Checked holds comma-separated import path patterns, such as
// example.com/m/..., whose packages are checked as if they imported
// constrain. proofvet sets it from its -checked flag. A pattern matches as
// go list's do: ... matches any string, and a trailing /... also matches the
// path before it.
var Checked string

func checkedPath(path string) (bool, error) {
	if Checked == "" {
		return false, nil
	}
	path = strings.TrimSuffix(path, "_test") // an external test package
	for _, pat := range strings.Split(Checked, ",") {
		pat = strings.TrimSpace(pat)
		if pat == "" {
			continue
		}
		if strings.HasPrefix(pat, ".") || strings.HasPrefix(pat, "/") {
			return false, fmt.Errorf("-checked takes import path patterns, such as example.com/m/..., not %q", pat)
		}
		re := regexp.QuoteMeta(pat)
		if strings.HasSuffix(re, `/\.\.\.`) {
			re = strings.TrimSuffix(re, `/\.\.\.`) + `(/.*)?`
		}
		re = strings.ReplaceAll(re, `\.\.\.`, `.*`)
		if regexp.MustCompile("^" + re + "$").MatchString(path) {
			return true, nil
		}
	}
	return false, nil
}

func init() {
	Analyzer.Flags.StringVar(&probe, "probe", "", "comma-separated effects, such as NoPanic, to add to every function that isn't Trusted")
}

func probeEffects() (Effect, error) {
	var e Effect
	for _, name := range strings.Split(probe, ",") {
		name = strings.TrimSpace(name)
		if name == "" {
			continue
		}
		f, ok := effectNames[name]
		if !ok || f == Scoped {
			return 0, fmt.Errorf("-probe: unknown effect %q", name)
		}
		if f == Terminates {
			f |= NoBlock
		}
		e |= f
	}
	return e, nil
}

func constrainCall(info *types.Info, n ast.Node) (*ast.CallExpr, string) {
	call, ok := n.(*ast.CallExpr)
	if !ok {
		return nil, ""
	}
	fn, ok := typeutil.Callee(info, call).(*types.Func)
	if !ok || fn.Pkg() == nil || fn.Pkg().Path() != constrainPath {
		return nil, ""
	}
	return call, fn.Name()
}

func run(pass *analysis.Pass) (any, error) {
	res := &Result{Contracts: map[*types.Func]*Contract{}, Predicates: map[*ast.FuncLit]bool{}, Assumes: map[*ast.CallExpr]*Assumption{}, Types: map[*types.TypeName]*TypeContract{}, pkg: pass.Pkg.Path()}
	// Only this analyzer can read its facts, so hand later passes the
	// contracts of every dependency along with this package's own.
	for _, f := range pass.AllObjectFacts() {
		switch fact := f.Fact.(type) {
		case *Contract:
			res.Contracts[f.Object.(*types.Func)] = fact
		case *TypeContract:
			res.Types[f.Object.(*types.TypeName)] = fact
		}
	}
	ins := pass.ResultOf[inspect.Analyzer].(*inspector.Inspector)
	probed, err := probeEffects()
	if err != nil {
		return nil, err
	}
	if res.Checked, err = checkedPath(pass.Pkg.Path()); err != nil {
		return nil, err
	}
	for _, imp := range pass.Pkg.Imports() {
		res.Checked = res.Checked || imp.Path() == constrainPath
	}

	ins.Preorder([]ast.Node{(*ast.FuncDecl)(nil)}, func(n ast.Node) {
		decl := n.(*ast.FuncDecl)
		if decl.Body == nil {
			return
		}
		if decl.Name.Name == "_" && decl.Recv == nil {
			typeBlock(pass, res, decl)
			return
		}
		obj, _ := pass.TypesInfo.Defs[decl.Name].(*types.Func)
		c := &Contract{}
		declared := false
		leading := map[*ast.CallExpr]bool{}

		// The contract is the leading run of constrain calls.
		for _, stmt := range decl.Body.List {
			es, ok := stmt.(*ast.ExprStmt)
			if !ok {
				break
			}
			call, name := constrainCall(pass.TypesInfo, es.X)
			if call == nil || name == "Assume" {
				break
			}
			leading[call] = true
			declared = true
			readClause(pass, res, decl, c, call, name)
		}

		// Any other constrain call is misplaced, except Assume, which states a
		// fact at a point in the body.
		ast.Inspect(decl.Body, func(n ast.Node) bool {
			call, name := constrainCall(pass.TypesInfo, n)
			if call == nil || leading[call] {
				return true
			}
			if name == "Assume" {
				assume(pass, res, call)
				return true
			}
			pass.Reportf(call.Pos(), "constrain.%s must be in the leading block of constrain calls of a named function", name)
			return true
		})

		if probed != 0 && c.Trusted == "" {
			c.Effects, declared = c.Effects|probed, true
		}
		if declared && obj != nil {
			res.Contracts[obj] = c
			pass.ExportObjectFact(obj, c)
		}
	})
	for _, m := range res.methods {
		pass.ExportObjectFact(m, res.Contracts[m])
	}
	for _, pc := range res.calls {
		c := res.Contracts[pc.fn]
		if need := NoWrite | NoPanic | Terminates; c == nil || c.Effects&need != need {
			pass.Reportf(pc.call.Pos(), "%s can be called in a predicate only if it promises NoWrite, NoPanic and Terminates", pc.fn.Name())
		}
	}
	for tn, tc := range res.Types {
		if tn.Pkg() == pass.Pkg {
			pass.ExportObjectFact(tn, tc)
		}
	}
	res.Std = map[*types.Func]*Contract{}
	for _, obj := range pass.TypesInfo.Uses {
		fn, ok := obj.(*types.Func)
		if !ok || fn.Pkg() == nil {
			continue
		}
		fn = fn.Origin()
		if _, done := res.Std[fn]; done {
			continue
		}
		std, err := StdContract(fn, pass.TypesSizes)
		if err != nil {
			return nil, err // a mistake in the table, which its test catches
		}
		if std != nil {
			res.Std[fn] = std
		}
	}
	return res, nil
}

func readClause(pass *analysis.Pass, res *Result, decl *ast.FuncDecl, c *Contract, call *ast.CallExpr, name string) {
	fnSig := pass.TypesInfo.Defs[decl.Name].Type().(*types.Signature)
	switch name {
	case "NoBlock", "NoLock", "NoPanic", "NoAlloc", "NoWrite", "NoOverflow":
		c.Effects |= effectNames[name]
	case "Terminates":
		c.Effects |= Terminates | NoBlock
	case "Func":
		readFunc(pass, fnSig, c, call)
	case "Needs":
		c.Needs |= readNeeds(pass, call)
	case "Cancelable":
		readCancelable(pass, fnSig, c, call)
	case "Takes":
		readTakes(pass, fnSig, c, call)
	case "Borrowed":
		readBorrowed(pass, fnSig, c, call)
	case "Fails":
		readFails(pass, fnSig, c, call)
	case "Scoped":
		pass.Reportf(call.Pos(), "constrain.Scoped is a promise about a func parameter; pass it to constrain.Func")
	case "Holds", "HoldsRead", "Acquires", "AcquiresRead", "Releases", "ReleasesRead":
		readHolds(pass, res, fnSig, c, call, name)
	case "GuardedBy", "LockLevel", "Where":
		pass.Reportf(call.Pos(), "constrain.%s belongs in a func _() block", name)
	case "Trusted":
		tv := pass.TypesInfo.Types[call.Args[0]]
		if tv.Value == nil || tv.Value.Kind() != constant.String || constant.StringVal(tv.Value) == "" {
			pass.Reportf(call.Pos(), "constrain.Trusted needs a constant, non-empty reason")
			return
		}
		c.Trusted = constant.StringVal(tv.Value)
	case "Requires":
		if lit := predicate(pass, res, call); lit != nil {
			if p, ok := compilePred(pass, res, lit, params(fnSig)); ok {
				c.Requires = append(c.Requires, p)
			}
		}
	case "Ensures":
		lit := predicate(pass, res, call)
		if lit == nil {
			return
		}
		sig := pass.TypesInfo.TypeOf(lit).(*types.Signature)
		want := fnSig.Results()
		if !sameTypes(sig.Params(), want) {
			pass.Reportf(lit.Pos(), "constrain.Ensures predicate takes %s, want the function's results %s", sig.Params(), want)
			return
		}
		resolveParam := params(fnSig)
		resolve := func(v *types.Var) (Slot, bool) {
			for i := range sig.Params().Len() {
				if sig.Params().At(i) == v {
					return Slot{Result: true, Index: i}, true
				}
			}
			return resolveParam(v)
		}
		if p, ok := compilePred(pass, res, lit, resolve); ok {
			c.Ensures = append(c.Ensures, p)
		}
	default:
		pass.Reportf(call.Pos(), "unknown constraint constrain.%s", name)
	}
}

// predicate checks that a constraint's argument is a closure of the form
// func(...) bool { return <expr> } whose expression has no side effects.
func predicate(pass *analysis.Pass, res *Result, call *ast.CallExpr) *ast.FuncLit {
	lit, ok := ast.Unparen(call.Args[0]).(*ast.FuncLit)
	if !ok {
		pass.Reportf(call.Args[0].Pos(), "constraint predicate must be a function literal")
		return nil
	}
	res.Predicates[lit] = true
	sig := pass.TypesInfo.TypeOf(lit).(*types.Signature)
	if sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type(), types.Typ[types.Bool]) {
		pass.Reportf(lit.Pos(), "constraint predicate must return bool")
		return nil
	}
	ret, ok := singleReturn(lit)
	if !ok {
		pass.Reportf(lit.Pos(), "constraint predicate must be a single return statement")
		return nil
	}
	var bad token.Pos
	ast.Inspect(ret, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			bad = n.Pos()
		case *ast.CallExpr:
			if !pureCall(pass.TypesInfo, n) {
				bad = n.Pos()
			}
		case *ast.UnaryExpr:
			if n.Op == token.ARROW {
				bad = n.Pos()
			}
		}
		return bad == token.NoPos
	})
	if bad != token.NoPos {
		pass.Reportf(bad, "constraint predicate may only use operators, len, cap, conversions and pure methods")
		return nil
	}
	return lit
}

// params resolves a function's receiver and parameters to slots, counting the
// receiver as parameter 0.
func params(sig *types.Signature) func(*types.Var) (Slot, bool) {
	var vars []*types.Var
	if sig.Recv() != nil {
		vars = append(vars, sig.Recv())
	}
	for i := range sig.Params().Len() {
		vars = append(vars, sig.Params().At(i))
	}
	return func(v *types.Var) (Slot, bool) {
		for i, p := range vars {
			if p == v {
				return Slot{Index: i}, true
			}
		}
		return Slot{}, false
	}
}

// compilePred compiles a checked predicate's expression, reporting what falls
// outside the provable fragment.
// Predicates may call methods unless res is nil.
func compilePred(pass *analysis.Pass, res *Result, lit *ast.FuncLit, resolve func(*types.Var) (Slot, bool)) (Pred, bool) {
	e := lit.Body.List[0].(*ast.ReturnStmt).Results[0]
	var method func(*ast.CallExpr, *types.Func)
	if res != nil {
		method = func(call *ast.CallExpr, fn *types.Func) {
			res.calls = append(res.calls, predCall{call, fn.Origin()})
		}
	}
	p, err := compile(pass.TypesInfo, pass.TypesSizes, e, resolve, method)
	if err != nil {
		pass.Reportf(e.Pos(), "%v", err)
		return Pred{}, false
	}
	return p, true
}

// assume compiles an Assume, whose predicate may mention any local variable
// that the closure captures.
func assume(pass *analysis.Pass, res *Result, call *ast.CallExpr) {
	lit := predicate(pass, res, call)
	if lit == nil {
		return
	}
	a := &Assumption{}
	resolve := func(v *types.Var) (Slot, bool) {
		if v.IsField() || v.Parent() == nil || v.Parent() == pass.Pkg.Scope() || (lit.Pos() <= v.Pos() && v.Pos() < lit.End()) {
			return Slot{}, false
		}
		for i, name := range a.Vars {
			if name == v.Name() {
				return Slot{Index: i}, true
			}
		}
		a.Vars = append(a.Vars, v.Name())
		return Slot{Index: len(a.Vars) - 1}, true
	}
	if p, ok := compilePred(pass, res, lit, resolve); ok {
		a.Pred = p
		res.Assumes[call] = a
	}
}

func singleReturn(lit *ast.FuncLit) (*ast.ReturnStmt, bool) {
	if len(lit.Body.List) != 1 {
		return nil, false
	}
	ret, ok := lit.Body.List[0].(*ast.ReturnStmt)
	return ret, ok && len(ret.Results) == 1
}

// A predCall is a method call in a predicate.
type predCall struct {
	call *ast.CallExpr
	fn   *types.Func
}

func pureCall(info *types.Info, call *ast.CallExpr) bool {
	if tv := info.Types[call.Fun]; tv.IsType() {
		return true // conversion
	}
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok {
		if s := info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			return true // compile checks that the method is pure
		}
	}
	b, ok := typeutil.Callee(info, call).(*types.Builtin)
	return ok && (b.Name() == "len" || b.Name() == "cap")
}

func sameTypes(a, b *types.Tuple) bool {
	if a.Len() != b.Len() {
		return false
	}
	for i := range a.Len() {
		if !types.Identical(a.At(i).Type(), b.At(i).Type()) {
			return false
		}
	}
	return true
}
