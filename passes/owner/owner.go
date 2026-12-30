// Package owner checks ownership transfer and borrowed views.
//
// A call to a function that Takes a parameter ends the caller's use of the
// argument: no later instruction on any path may use it, or anything sliced,
// converted or field-addressed from it. A function that passes its own
// parameter to such a call must declare Takes for it too.
//
// A call to a Borrowed method returns views into its receiver that are
// valid until the next call or store that may change the receiver. No use
// of one may follow such a change on any path, and none may be stored,
// sent, captured or returned, which would keep it past the change. A
// function that returns one must declare Borrowed itself.
//
// sync.Pool's Put takes its argument, and bufio and bytes methods such as
// Scanner.Bytes and Buffer.Bytes are borrowed. Like the release pass, this
// one reports only in packages that import constrain.
//
// Values are followed through SSA registers, so a variable that a closure
// captures, or a view kept in a field and read back, isn't followed.
package owner

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
)

var Analyzer = &analysis.Analyzer{
	Name:     "owner",
	Doc:      "check that taken values aren't used again and borrowed views don't outlive their lender",
	Requires: []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer, effects.Infer},
	Run:      run,
}

// stdTakes lists standard library functions that take a parameter, by the
// parameter's index, counting the receiver as 0.
var stdTakes = map[string][]int{
	"(*sync.Pool).Put": {1},
}

// stdBorrowed lists standard library methods whose results borrow.
var stdBorrowed = map[string]bool{
	"(*bufio.Scanner).Bytes":    true,
	"(*bufio.Reader).Peek":      true,
	"(*bufio.Reader).ReadSlice": true,
	"(*bufio.Reader).ReadLine":  true,
	"(*bytes.Buffer).Bytes":     true,
	"(*bytes.Buffer).Next":      true,
}

// stdKeepsViews lists standard library methods that change their receiver
// but leave its views valid: bufio's Peek lasts until the next read, and
// Discard doesn't overwrite the buffer.
var stdKeepsViews = map[string]bool{
	"(*bufio.Reader).Discard": true,
}

type checker struct {
	pass *analysis.Pass
	cres *contract.Result
	inf  *effects.Inferences
	out  []finding
}

type finding struct {
	pos token.Pos
	msg string
	// clone is the call whose view a fix would copy, or NoPos.
	clone token.Pos
}

func run(pass *analysis.Pass) (any, error) {
	if !pass.ResultOf[contract.Analyzer].(*contract.Result).Checked {
		return nil, nil
	}
	c := &checker{
		pass: pass,
		cres: pass.ResultOf[contract.Analyzer].(*contract.Result),
		inf:  pass.ResultOf[effects.Infer].(*effects.Inferences),
	}
	for _, fn := range pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA).SrcFuncs {
		c.function(fn)
	}
	slices.SortFunc(c.out, func(a, b finding) int { return cmp.Compare(a.pos, b.pos) })
	fixed := map[token.Pos]bool{}
	for i, f := range c.out {
		if i > 0 && f == c.out[i-1] {
			continue
		}
		d := analysis.Diagnostic{Pos: f.pos, Message: f.msg}
		if f.clone.IsValid() && !fixed[f.clone] {
			fixed[f.clone] = true // one fix per view, on its first finding
			d.SuggestedFixes = c.cloneFix(f.clone)
		}
		pass.Report(d)
	}
	return nil, nil
}

func (c *checker) reportf(pos token.Pos, format string, args ...any) {
	c.out = append(c.out, finding{pos, fmt.Sprintf(format, args...), token.NoPos})
}

// cloneFix suggests copying the view that the call at lparen returns, as in
// bytes.Clone(sc.Bytes()), which is right whether or not the finding is: a
// copy stays valid. It adds the bytes import when the file lacks it.
func (c *checker) cloneFix(lparen token.Pos) []analysis.SuggestedFix {
	var file *ast.File
	for _, f := range c.pass.Files {
		if f.FileStart <= lparen && lparen < f.FileEnd {
			file = f
		}
	}
	if file == nil {
		return nil
	}
	var call *ast.CallExpr
	ast.Inspect(file, func(n ast.Node) bool {
		if x, ok := n.(*ast.CallExpr); ok && x.Lparen == lparen {
			call = x
		}
		return call == nil
	})
	if call == nil {
		return nil
	}
	edits := []analysis.TextEdit{
		{Pos: call.Pos(), End: call.Pos(), NewText: []byte("bytes.Clone(")},
		{Pos: call.End(), End: call.End(), NewText: []byte(")")},
	}
	// bytes must name the bytes package at the call, or nothing, in which
	// case the fix imports it.
	imported := false
	if scope := c.pass.Pkg.Scope().Innermost(lparen); scope != nil {
		if _, obj := scope.LookupParent("bytes", lparen); obj != nil {
			pn, ok := obj.(*types.PkgName)
			if !ok || pn.Imported().Path() != "bytes" {
				return nil
			}
			imported = true
		}
	}
	if !imported {
		var decl *ast.GenDecl
		for _, d := range file.Decls {
			if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.IMPORT {
				decl = g
				break
			}
		}
		switch {
		case decl == nil:
			edits = append(edits, analysis.TextEdit{Pos: file.Name.End(), End: file.Name.End(), NewText: []byte("\n\nimport \"bytes\"")})
		case decl.Lparen.IsValid():
			edits = append(edits, analysis.TextEdit{Pos: decl.Lparen + 1, End: decl.Lparen + 1, NewText: []byte("\n\t\"bytes\"")})
		default:
			edits = append(edits, analysis.TextEdit{Pos: decl.Pos(), End: decl.Pos(), NewText: []byte("import \"bytes\"\n")})
		}
	}
	return []analysis.SuggestedFix{{Message: "Copy the view with bytes.Clone", TextEdits: edits}}
}

// callee returns the function a call reaches, statically or through an
// interface's method.
func callee(common *ssa.CallCommon) *types.Func {
	if common.IsInvoke() {
		return common.Method.Origin()
	}
	if fn := common.StaticCallee(); fn != nil {
		if obj, ok := fn.Object().(*types.Func); ok {
			return obj.Origin()
		}
	}
	return nil
}

// arg returns the argument of a call at a contract's slot index.
func arg(common *ssa.CallCommon, i int) ssa.Value {
	if common.IsInvoke() {
		if i == 0 {
			return common.Value
		}
		i--
	}
	if i < len(common.Args) {
		return common.Args[i]
	}
	return nil
}

func (c *checker) takes(fn *types.Func) []int {
	if ct := c.cres.Contracts[fn]; ct != nil && len(ct.Takes) > 0 {
		return ct.Takes
	}
	return stdTakes[fn.FullName()]
}

func (c *checker) borrowed(fn *types.Func) bool {
	if ct := c.cres.Contracts[fn]; ct != nil && ct.Borrowed {
		return true
	}
	return stdBorrowed[fn.FullName()]
}

func (c *checker) function(fn *ssa.Function) {
	var own *contract.Contract
	if obj, ok := fn.Object().(*types.Func); ok && fn.Parent() == nil {
		own = c.cres.Contracts[obj]
		if own != nil && own.Trusted != "" {
			return
		}
	}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			call, ok := instr.(*ssa.Call)
			if !ok {
				continue
			}
			f := callee(call.Common())
			if f == nil {
				continue
			}
			for _, i := range c.takes(f) {
				v := arg(call.Common(), i)
				if v == nil {
					continue
				}
				if _, ok := root(v).(*ssa.Const); !ok {
					c.taken(fn, own, call, f, root(v))
				}
			}
			if c.borrowed(f) {
				c.borrow(fn, own, call, f)
			}
		}
	}
}

// root returns what a value passed on is a view of: the slice it was cut
// from, or the value it was converted from.
func root(v ssa.Value) ssa.Value {
	for {
		switch x := v.(type) {
		case *ssa.ChangeType:
			v = x.X
		case *ssa.ChangeInterface:
			v = x.X
		case *ssa.MakeInterface:
			if !contract.Reference(x.X.Type()) {
				return v // a new box, which owns a copy
			}
			v = x.X
		case *ssa.Convert:
			if !contract.Reference(x.X.Type()) {
				return v
			}
			v = x.X
		case *ssa.Slice:
			v = x.X
		default:
			return v
		}
	}
}

// aliases returns the values that share roots' memory: the roots and what
// is sliced, converted, field-addressed, indexed, asserted or merged from
// them.
func aliases(roots ...ssa.Value) map[ssa.Value]bool {
	return closure(roots, true)
}

// closure returns roots and what is derived from them, through phis only
// when phis is set.
func closure(roots []ssa.Value, phis bool) map[ssa.Value]bool {
	set := map[ssa.Value]bool{}
	work := slices.Clone(roots)
	for _, r := range roots {
		set[r] = true
	}
	for len(work) > 0 {
		v := work[len(work)-1]
		work = work[:len(work)-1]
		refs := v.Referrers()
		if refs == nil {
			continue
		}
		for _, r := range *refs {
			w, ok := derived(r, v)
			if _, phi := r.(*ssa.Phi); phi && !phis {
				ok = false
			}
			if ok && !set[w] {
				set[w] = true
				work = append(work, w)
			}
		}
	}
	return set
}

// derived returns the value r makes that shares v's memory, if it makes one.
func derived(r ssa.Instruction, v ssa.Value) (ssa.Value, bool) {
	switch x := r.(type) {
	case *ssa.ChangeType, *ssa.ChangeInterface, *ssa.MakeInterface, *ssa.Phi, *ssa.SliceToArrayPointer:
		return x.(ssa.Value), true
	case *ssa.Convert:
		return x, contract.Reference(x.Type())
	case *ssa.Slice:
		return x, x.X == v
	case *ssa.FieldAddr:
		return x, x.X == v
	case *ssa.IndexAddr:
		return x, x.X == v
	case *ssa.TypeAssert:
		return x, x.X == v && contract.Reference(x.AssertedType)
	}
	return nil, false
}

// uses reports whether instr reads or writes through a value in set. Making
// another alias isn't a use, and neither is reading a slice's len or cap.
func uses(instr ssa.Instruction, set map[ssa.Value]bool) bool {
	switch x := instr.(type) {
	case *ssa.DebugRef:
		return false
	case *ssa.Call:
		if b, ok := x.Call.Value.(*ssa.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
			return false
		}
	}
	if v, ok := instr.(ssa.Value); ok {
		for _, o := range instr.Operands(nil) {
			if *o != nil && set[*o] {
				if _, ok := derived(instr, *o); ok && set[v] {
					return false
				}
				return true
			}
		}
		return false
	}
	for _, o := range instr.Operands(nil) {
		if *o != nil && set[*o] {
			return true
		}
	}
	return false
}

// walk visits the instructions that can run after start before def runs
// again. Along each path it passes step the values that hold what roots
// refer to there, and a flag that step sets and that stays set further
// along the path. A phi holds it on a path only if its value along the edge
// taken does, so a variable that loop reassigns from a fresh value lets the
// old one go. Each block is visited at most once per state.
func walk(start, def ssa.Instruction, roots []ssa.Value, step func(instr ssa.Instruction, set map[ssa.Value]bool, flag bool) bool) {
	type state struct {
		flag bool
		live string // the phis that hold it, by name, sorted
	}
	sets := map[string]map[ssa.Value]bool{}
	setOf := func(live string) map[ssa.Value]bool {
		if set, ok := sets[live]; ok {
			return set
		}
		vs := slices.Clone(roots)
		if live != "" {
			names := strings.Split(live, ",")
			for _, b := range start.Parent().Blocks {
				for _, instr := range b.Instrs {
					if phi, ok := instr.(*ssa.Phi); ok && slices.Contains(names, phi.Name()) {
						vs = append(vs, phi)
					}
				}
			}
		}
		set := closure(vs, false)
		sets[live] = set
		return set
	}
	const maxVisits = 4096
	visits := 0
	seen := map[*ssa.BasicBlock]map[state]bool{}
	var scan func(b *ssa.BasicBlock, from int, st state)
	scan = func(b *ssa.BasicBlock, from int, st state) {
		set := setOf(st.live)
		for _, instr := range b.Instrs[from:] {
			if instr == def {
				return // a new instance from here on
			}
			if _, ok := instr.(*ssa.Phi); ok {
				continue // handled on the edge into b
			}
			st.flag = step(instr, set, st.flag)
		}
		for _, s := range b.Succs {
			i := slices.Index(s.Preds, b)
			live := []string{}
			if st.live != "" {
				live = strings.Split(st.live, ",")
			}
			for _, instr := range s.Instrs {
				phi, ok := instr.(*ssa.Phi)
				if !ok {
					break
				}
				live = slices.DeleteFunc(live, func(n string) bool { return n == phi.Name() })
				if set[phi.Edges[i]] {
					live = append(live, phi.Name())
				}
			}
			slices.Sort(live)
			next := state{st.flag, strings.Join(live, ",")}
			if seen[s] == nil {
				seen[s] = map[state]bool{}
			}
			if seen[s][next] || visits >= maxVisits {
				continue
			}
			seen[s][next] = true
			visits++
			scan(s, 0, next)
		}
	}
	b := start.Block()
	scan(b, slices.Index(b.Instrs, start)+1, state{})
}

// defOf returns the instruction that defines v, or nil for a parameter, a
// free variable, a global or a constant, which nothing redefines.
func defOf(v ssa.Value) ssa.Instruction {
	if i, ok := v.(ssa.Instruction); ok {
		return i
	}
	return nil
}

func line(pass *analysis.Pass, pos token.Pos) int {
	return pass.Fset.Position(pos).Line
}

func at(instr ssa.Instruction, fallback token.Pos) token.Pos {
	if p := instr.Pos(); p.IsValid() {
		return p
	}
	return fallback
}

// taken checks a call that takes r: nothing may use it or its aliases
// after the call, and a parameter taken must be declared taken.
func (c *checker) taken(fn *ssa.Function, own *contract.Contract, call *ssa.Call, f *types.Func, r ssa.Value) {
	if p, ok := r.(*ssa.Parameter); ok && fn.Parent() == nil {
		i := slices.Index(fn.Params, p)
		if own == nil || !slices.Contains(own.Takes, i) {
			c.reportf(call.Pos(), "passes %s to %s, which takes it; declare constrain.Takes(%s)", p.Name(), f.Name(), p.Name())
		}
	}
	first := token.NoPos
	walk(call, defOf(r), []ssa.Value{r}, func(instr ssa.Instruction, set map[ssa.Value]bool, _ bool) bool {
		if uses(instr, set) {
			if p := at(instr, call.Pos()); !first.IsValid() || p < first {
				first = p
			}
		}
		return false
	})
	if first.IsValid() {
		c.reportf(first, "uses a value after passing it to %s at line %d, which takes it", f.Name(), line(c.pass, call.Pos()))
	}
}

// borrow checks the views a call of a Borrowed method returns.
func (c *checker) borrow(fn *ssa.Function, own *contract.Contract, call *ssa.Call, f *types.Func) {
	var views []ssa.Value
	if call.Call.Signature().Results().Len() == 1 {
		views = append(views, call)
	} else if refs := call.Referrers(); refs != nil {
		for _, r := range *refs {
			if e, ok := r.(*ssa.Extract); ok && contract.Borrows(e.Type()) {
				views = append(views, e)
			}
		}
	}
	if len(views) == 0 {
		return
	}
	lender := key(arg(&call.Call, 0))
	set := aliases(views...)
	clone := token.NoPos
	if len(views) == 1 && views[0] == ssa.Value(call) && types.Identical(call.Type(), types.NewSlice(types.Typ[types.Byte])) {
		clone = call.Pos()
	}
	ownBorrowed := false
	if obj, ok := fn.Object().(*types.Func); ok && fn.Parent() == nil {
		ownBorrowed = c.borrowed(obj)
	}
	// A view of a variable this function made, or of a value a call
	// returned, as bufio.NewScanner does, stays valid unless this function
	// changes it later, as long as it doesn't hand the value on. A buffer
	// inside a struct variable the function made counts as made, and so
	// does what a value a call returned points to. Storing the lender in a
	// local value that doesn't escape, as in cmd.Stdout = &out, doesn't
	// hand it on, but a later call on that holder may change it.
	local := false
	holders := map[ssa.Value]bool{}
	switch lender.v.(type) {
	case *ssa.Alloc:
		local = !strings.Contains(lender.path, "*") && !escapes(lender.v, holders)
	case *ssa.Call, *ssa.Extract:
		local = madeByCall(lender.v) && !escapes(lender.v, holders)
	}
	lenders := []lkey{lender}
	for h := range holders {
		lenders = append(lenders, lkey{h, ""})
	}
	for v := range set {
		refs := v.Referrers()
		if refs == nil {
			continue
		}
		for _, r := range *refs {
			what := keeps(r, v, ownBorrowed)
			if what == "" || local && !c.changedAfter(r, call, lenders) {
				continue
			}
			if _, ret := r.(*ssa.Return); ret && fn.Signature.Recv() == nil {
				what = "returns" // only a method can declare Borrowed
			}
			c.out = append(c.out, finding{at(r, call.Pos()), fmt.Sprintf("%s a view from %s, which is valid only until %s changes; copy what it keeps, as with bytes.Clone", what, f.Name(), recvName(call)), clone})
		}
	}
	first := token.NoPos
	walk(call, call, views, func(instr ssa.Instruction, set map[ssa.Value]bool, changed bool) bool {
		// A Borrowed method's return hands the view on; the method
		// itself says how long it lasts.
		if _, ret := instr.(*ssa.Return); ret && ownBorrowed {
			return changed || c.changesAny(instr, lenders)
		}
		if changed && uses(instr, set) {
			if p := at(instr, call.Pos()); !first.IsValid() || p < first {
				first = p
			}
		}
		return changed || c.changesAny(instr, lenders)
	})
	if first.IsValid() {
		c.out = append(c.out, finding{first, fmt.Sprintf("uses a view from %s at line %d after a call that may change %s", f.Name(), line(c.pass, call.Pos()), recvName(call)), clone})
	}
}

func recvName(call *ssa.Call) string {
	if v := arg(&call.Call, 0); v != nil {
		if p, ok := root(v).(*ssa.Parameter); ok {
			return p.Name()
		}
	}
	return "its receiver"
}

// changedAfter reports whether a change to lenders[0], or through a value
// that holds it, can run after r, before call runs again. A path that makes
// the lender's variable again, as a loop body that declares it does, leaves
// the kept view's instance alone.
func (c *checker) changedAfter(r, call ssa.Instruction, lenders []lkey) bool {
	def := defOf(lenders[0].v)
	changed := false
	walk(r, call, nil, func(instr ssa.Instruction, _ map[ssa.Value]bool, fresh bool) bool {
		if instr == def {
			return true
		}
		changed = changed || !fresh && c.changesAny(instr, lenders)
		return fresh
	})
	return changed
}

// changesAny reports whether instr may change any of lenders.
func (c *checker) changesAny(instr ssa.Instruction, lenders []lkey) bool {
	for _, l := range lenders {
		if c.changes(instr, l) {
			return true
		}
	}
	return false
}

// madeByCall reports whether v is a result of a call, which counts as the
// caller's own.
func madeByCall(v ssa.Value) bool {
	if e, ok := v.(*ssa.Extract); ok {
		v = e.Tuple
	}
	_, ok := v.(*ssa.Call)
	return ok
}

// escapes reports whether a variable's address leaves the function, where
// other code could change it later: stored, sent, captured, returned or
// handed to a goroutine. A store into a field of a local value that doesn't
// escape itself, as in cmd.Stdout = &out or &limitWriter{w: &out}, keeps it
// in the function; such holders are added to holders.
func escapes(lender ssa.Value, holders map[ssa.Value]bool) bool {
	for v := range aliases(lender) {
		refs := v.Referrers()
		if refs == nil {
			continue
		}
		for _, r := range *refs {
			if keeps(r, v, false) == "" {
				continue
			}
			if st, ok := r.(*ssa.Store); ok && st.Val == v {
				k := key(st.Addr)
				if _, alloc := k.v.(*ssa.Alloc); (alloc || madeByCall(k.v)) && k.path != "" && !strings.Contains(k.path, "*") {
					if holders[k.v] || k.v == lender {
						continue
					}
					holders[k.v] = true
					if !escapes(k.v, holders) {
						continue
					}
				}
			}
			return true
		}
	}
	return false
}

// keeps returns how r keeps v past its lender's next change, or "".
func keeps(r ssa.Instruction, v ssa.Value, ownBorrowed bool) string {
	switch x := r.(type) {
	case *ssa.Store:
		if x.Val == v && !argsArray(x.Addr) {
			return "stores"
		}
	case *ssa.MapUpdate:
		if x.Value == v || x.Key == v {
			return "stores"
		}
	case *ssa.Send:
		if x.X == v {
			return "sends"
		}
	case *ssa.MakeClosure:
		if slices.Contains(x.Bindings, v) {
			return "captures"
		}
	case *ssa.Go:
		return "starts a goroutine with"
	case *ssa.Defer:
		return "defers a call with"
	case *ssa.Return:
		if !ownBorrowed {
			return "returns, without declaring constrain.Borrowed,"
		}
	}
	return ""
}

// argsArray reports whether addr is an element of the array Go builds for
// a variadic call's arguments, which the call only reads, unless it is
// append, which keeps them.
func argsArray(addr ssa.Value) bool {
	ia, ok := addr.(*ssa.IndexAddr)
	if !ok {
		return false
	}
	alloc, ok := ia.X.(*ssa.Alloc)
	if !ok {
		return false
	}
	for _, r := range *alloc.Referrers() {
		switch r := r.(type) {
		case *ssa.IndexAddr:
		case *ssa.Slice:
			for _, u := range *r.Referrers() {
				call, ok := u.(*ssa.Call)
				if !ok {
					return false
				}
				if b, ok := call.Call.Value.(*ssa.Builtin); ok && b.Name() == "append" {
					return false
				}
			}
		default:
			return false
		}
	}
	return true
}

// A lkey names a lender: a value, or a field path read from one.
type lkey struct {
	v    ssa.Value
	path string
}

// key names v as a lender, seeing through conversions and loads of fields,
// so that two loads of s.sc name the same scanner.
func key(v ssa.Value) lkey {
	path := ""
	for {
		switch x := v.(type) {
		case *ssa.ChangeType:
			v = x.X
			continue
		case *ssa.MakeInterface:
			v = x.X
			continue
		case *ssa.UnOp:
			if fa, ok := x.X.(*ssa.FieldAddr); ok && x.Op == token.MUL {
				path = fmt.Sprintf(".%d*%s", fa.Field, path)
				v = fa.X
				continue
			}
		case *ssa.FieldAddr:
			path = fmt.Sprintf(".%d%s", x.Field, path)
			v = x.X
			continue
		}
		return lkey{v, path}
	}
}

// changes reports whether instr may change the lender: a call that is
// handed it, or a store into it, unless the callee promises NoWrite.
func (c *checker) changes(instr ssa.Instruction, lender lkey) bool {
	if lender.v == nil {
		return false
	}
	switch x := instr.(type) {
	case *ssa.Store:
		// A store inside the lender's memory, such as into one of its
		// fields; storing over the field that holds it leaves the old
		// lender as it was.
		k := key(x.Addr)
		return k.v == lender.v && strings.HasPrefix(k.path, lender.path)
	case *ssa.Defer:
		return false // it runs at the return, after every use
	case ssa.CallInstruction:
		// A call handed the lender, or what holds it.
		common := x.Common()
		reaches := func(v ssa.Value) bool {
			k := key(v)
			return k.v == lender.v && strings.HasPrefix(lender.path, k.path)
		}
		touches := common.IsInvoke() && reaches(common.Value)
		for _, a := range common.Args {
			touches = touches || reaches(a)
		}
		if !touches {
			return false
		}
		if b, ok := common.Value.(*ssa.Builtin); ok {
			return b.Name() != "len" && b.Name() != "cap"
		}
		if f := callee(common); f != nil && (f.Pkg() == nil || f.Pkg().Path() != "miren.dev/proof/constrain") {
			return !c.inf.NoWrite(f) && !stdKeepsViews[f.FullName()]
		}
		return callee(common) == nil
	}
	return false
}
