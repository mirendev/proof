// Package needs proves Needs contracts: that a function reaches only the
// capabilities it lists, such as the real clock or the file system. It infers
// what every function reaches, in every package, and exports it as a fact.
//
// A function reaches what it calls statically, the package variables it uses,
// the functions it uses as values, and the methods of the values it converts
// to interfaces, along with what its closures do. A call through an interface
// or func value reaches nothing by itself: whoever made the value reached for
// the capability when making it, and is charged for it there. This is what
// lets code that takes a clock or file system as an interface keep Needs()
// while a simulation hands it a fake one.
package needs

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
	"golang.org/x/tools/go/types/typeutil"

	"miren.dev/proof/passes/contract"
)

var Analyzer = &analysis.Analyzer{
	Name:       "needs",
	Doc:        "prove that functions reach only the capabilities their Needs lists",
	Requires:   []*analysis.Analyzer{contract.Analyzer, buildssa.Analyzer},
	FactTypes:  []analysis.Fact{(*Needs)(nil)},
	ResultType: reflect.TypeOf((*Result)(nil)),
	Run:        run,
}

// Needs is the fact exported for a function or package variable that
// reaches capabilities: by its Needs, or else what its body reaches. Via
// names, for each capability in bit order, the table entry it comes from.
type Needs struct {
	Caps contract.Caps
	Via  []string
}

func (*Needs) AFact() {}

func (n *Needs) String() string {
	var parts []string
	for i := range contract.CapNames {
		if n.Caps&(1<<i) != 0 {
			parts = append(parts, contract.CapNames[i]+" via "+n.Via[i])
		}
	}
	return "needs(" + strings.Join(parts, ", ") + ")"
}

// Result lists where this package's code reaches a capability through
// another package, which is what a reviewer reads to see what the package
// touches.
type Result struct {
	Sites []Site
}

// Site is a use in Func of something from another package that reaches
// Caps, through the table entries in Via.
type Site struct {
	Pos  token.Pos
	Func string
	Desc string
	Caps contract.Caps
	Via  []string
}

func (s Site) String() string {
	var v via
	copy(v[:], s.Via)
	return fmt.Sprintf("%s %s, which needs %v%s", s.Func, s.Desc, s.Caps, through(item{desc: s.Desc}, s.Caps, v))
}

type via [6]string

// An item is one thing a body does that may reach capabilities: fixed ones,
// when it uses something outside the package, or those of dep, a node of
// this package.
type item struct {
	pos  token.Pos
	desc string
	caps contract.Caps
	via  via
	dep  *node
}

// A node is a function, closure-inclusive, or package variable of this
// package.
type node struct {
	name     string
	items    []item
	caps     contract.Caps // what its items reach
	via      via
	declared bool // whether caps callers see is fixed by a Needs
	allowed  contract.Caps
	users    []*node
}

// seen is what callers see: the declared set, or else what it reaches.
func (n *node) seen() (contract.Caps, via) {
	if !n.declared {
		return n.caps, n.via
	}
	var v via
	for i := range v {
		if n.allowed&(1<<i) != 0 {
			v[i] = n.via[i]
			if v[i] == "" {
				v[i] = n.name
			}
		}
	}
	return n.allowed, v
}

type state struct {
	pass  *analysis.Pass
	cres  *contract.Result
	nodes map[any]*node // keyed by *types.Func, *types.Var or *ssa.Function
	msets typeutil.MethodSetCache
}

func run(pass *analysis.Pass) (any, error) {
	cres := pass.ResultOf[contract.Analyzer].(*contract.Result)
	ssaRes := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	res := &Result{}
	if _, ok := sealed[pass.Pkg.Path()]; ok {
		return res, nil // the table says what its functions reach
	}
	s := &state{pass: pass, cres: cres, nodes: map[any]*node{}}

	// Create a node for every function body and package variable first, so
	// that items can point at them.
	type body struct {
		fn   *ssa.Function
		n    *node
		decl *types.Func // nil for init functions and the package initializer
	}
	var bodies []body
	add := func(fn *ssa.Function, obj *types.Func) {
		n := &node{name: fn.String()}
		key := any(fn)
		if obj != nil {
			key, n.name = obj, obj.FullName()
		}
		s.nodes[key] = n
		bodies = append(bodies, body{fn, n, obj})
	}
	for _, fn := range ssaRes.SrcFuncs {
		if fn.Parent() != nil {
			continue
		}
		if decl, ok := fn.Syntax().(*ast.FuncDecl); ok && decl.Name.Name == "_" {
			continue // a func _() never runs
		}
		obj, _ := fn.Object().(*types.Func)
		add(fn, obj)
	}
	if init := ssaRes.Pkg.Func("init"); init != nil {
		add(init, nil)
	}
	for _, m := range ssaRes.Pkg.Members {
		if g, ok := m.(*ssa.Global); ok {
			if v, ok := g.Object().(*types.Var); ok {
				s.nodes[v] = &node{name: pass.Pkg.Path() + "." + v.Name()}
			}
		}
	}

	for _, b := range bodies {
		if b.decl != nil {
			if c := cres.Contracts[b.decl]; c != nil && c.Needs.Declared() {
				b.n.allowed, b.n.declared = c.Needs.Set(), true
			} else if cres.PackageNeeds.Declared() && !inTestFile(pass, b.fn.Pos()) {
				b.n.allowed, b.n.declared = cres.PackageNeeds.Set(), true
			}
		} else if cres.PackageNeeds.Declared() {
			b.n.allowed, b.n.declared = cres.PackageNeeds.Set(), true
		}
		s.scan(b.fn, b.n)
	}
	s.solve()

	for _, b := range bodies {
		n := b.n
		if n.declared && (b.decl == nil || cres.Contracts[b.decl] == nil || cres.Contracts[b.decl].Trusted == "") {
			for _, it := range n.items {
				if b.decl == nil && inTestFile(pass, it.pos) {
					continue
				}
				caps, v := it.reach()
				if missing := caps &^ n.allowed; missing != 0 {
					pass.Reportf(it.pos, "Needs: %s, which needs %v%s", it.desc, missing, through(it, missing, v))
				}
			}
		}
		for _, it := range n.items {
			if it.dep == nil && it.caps != 0 {
				res.Sites = append(res.Sites, Site{it.pos, n.name, it.desc, it.caps, it.via[:]})
			}
		}
	}
	for key, n := range s.nodes {
		if obj, ok := key.(types.Object); ok {
			if caps, v := n.seen(); caps != 0 {
				pass.ExportObjectFact(obj, &Needs{Caps: caps, Via: v[:]})
			}
		}
	}
	return res, nil
}

// reach returns what the item reaches, now that the nodes are solved.
func (it item) reach() (contract.Caps, via) {
	if it.dep != nil {
		return it.dep.seen()
	}
	return it.caps, it.via
}

// through names the table entries a message's capabilities come from, when
// they aren't the thing the item names.
func through(it item, caps contract.Caps, v via) string {
	var names []string
	for _, n := range viaList(caps, v) {
		if !slices.Contains(names, n) && !strings.HasSuffix(it.desc, " "+n) && !strings.Contains(it.desc, " "+n+" ") {
			names = append(names, n)
		}
	}
	if len(names) == 0 {
		return ""
	}
	return " (through " + strings.Join(names, ", ") + ")"
}

// viaList returns the distinct entries that caps come from.
func viaList(caps contract.Caps, v via) []string {
	var out []string
	for i := range v {
		if caps&(1<<i) != 0 && !slices.Contains(out, v[i]) {
			out = append(out, v[i])
		}
	}
	return out
}

// solve finds what each node reaches: the least sets that cover their
// items, by a worklist over the nodes that use each node.
func (s *state) solve() {
	var work []*node
	queued := map[*node]bool{}
	for _, n := range s.nodes {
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
		before, _ := n.seen()
		for _, it := range n.items {
			caps, v := it.reach()
			for i := range v {
				if bit := contract.Caps(1 << i); caps&bit != 0 && n.caps&bit == 0 {
					n.caps |= bit
					n.via[i] = v[i]
				}
			}
		}
		if after, _ := n.seen(); after != before {
			for _, u := range n.users {
				if !queued[u] {
					queued[u] = true
					work = append(work, u)
				}
			}
		}
	}
}

// scan adds to n the items of fn's body and of the closures in it, and the
// items that reach each package variable fn stores to.
func (s *state) scan(fn *ssa.Function, n *node) {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			n.items = append(n.items, s.items(instr, fn)...)
			if st, ok := instr.(*ssa.Store); ok {
				if g := rootGlobal(st.Addr); g != nil {
					if gn := s.nodes[g.Object()]; gn != nil && carries(st.Val.Type(), map[types.Type]bool{}) {
						s.slice(st.Val, gn, map[ssa.Value]bool{})
					}
				}
			}
		}
	}
	for _, anon := range fn.AnonFuncs {
		if lit, ok := anon.Syntax().(*ast.FuncLit); ok && s.cres.Predicates[lit] {
			continue // a predicate never runs
		}
		s.scan(anon, n)
	}
}

// slice adds to g the items of the instructions that compute v within its
// function, including what is stored into memory that v points to.
func (s *state) slice(v ssa.Value, g *node, seen map[ssa.Value]bool) {
	if seen[v] {
		return
	}
	seen[v] = true
	instr, ok := v.(ssa.Instruction)
	if !ok {
		if _, ok := v.(*ssa.Function); ok {
			g.items = append(g.items, s.ref(v, token.NoPos)...)
		}
		return
	}
	for _, op := range instr.Operands(nil) {
		if *op != nil {
			s.slice(*op, g, seen)
		}
	}
	g.items = append(g.items, s.items(instr, v.Parent())...)
	switch v.(type) {
	case *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr:
		for _, r := range *v.Referrers() {
			switch r := r.(type) {
			case *ssa.Store:
				if r.Addr == v {
					s.slice(r.Val, g, seen)
				}
			case ssa.Value:
				switch r.(type) {
				case *ssa.FieldAddr, *ssa.IndexAddr:
					s.slice(r, g, seen)
				}
			}
		}
	}
}

// carries reports whether a value of type t can hold an interface or func
// value, which may carry capabilities. Other values, such as a time.Time
// computed from the clock, are data.
func carries(t types.Type, seen map[types.Type]bool) bool {
	if seen[t] {
		return false
	}
	seen[t] = true
	switch u := t.Underlying().(type) {
	case *types.Interface, *types.Signature:
		return true
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Pointer:
		return carries(u.Elem(), seen)
	case *types.Slice:
		return carries(u.Elem(), seen)
	case *types.Array:
		return carries(u.Elem(), seen)
	case *types.Chan:
		return carries(u.Elem(), seen)
	case *types.Map:
		return carries(u.Key(), seen) || carries(u.Elem(), seen)
	case *types.Struct:
		for f := range u.Fields() {
			if carries(f.Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for v := range u.Variables() {
			if carries(v.Type(), seen) {
				return true
			}
		}
	}
	return false
}

func rootGlobal(addr ssa.Value) *ssa.Global {
	for {
		switch a := addr.(type) {
		case *ssa.Global:
			return a
		case *ssa.FieldAddr:
			addr = a.X
		case *ssa.IndexAddr:
			addr = a.X
		default:
			return nil
		}
	}
}

// items returns what an instruction does that may reach capabilities.
func (s *state) items(instr ssa.Instruction, fn *ssa.Function) []item {
	if mc, ok := instr.(*ssa.MakeClosure); ok {
		if lit, ok := mc.Fn.(*ssa.Function).Syntax().(*ast.FuncLit); ok && s.cres.Predicates[lit] {
			return nil
		}
	}
	pos := instr.Pos()
	if !pos.IsValid() {
		if call, ok := instr.(ssa.CallInstruction); ok {
			pos = contract.CallPos(call)
		}
	}
	if v, ok := instr.(ssa.Value); ok && !pos.IsValid() && v.Referrers() != nil {
		for _, r := range *v.Referrers() {
			if pos = r.Pos(); pos.IsValid() {
				break
			}
		}
	}
	if !pos.IsValid() {
		pos = fn.Pos()
	}
	var out []item
	var target ssa.Value
	if call, ok := instr.(ssa.CallInstruction); ok && !call.Common().IsInvoke() {
		if callee, ok := call.Common().Value.(*ssa.Function); ok {
			target = callee
			out = append(out, s.call(callee, pos)...)
		}
	}
	if mi, ok := instr.(*ssa.MakeInterface); ok {
		out = append(out, s.typeItems(mi.X.Type(), pos, "converts %s to "+types.TypeString(mi.Type(), nil))...)
	}
	st, _ := instr.(*ssa.Store)
	for _, op := range instr.Operands(nil) {
		if *op == nil || *op == target || st != nil && *op == st.Addr {
			continue // storing to a variable reaches nothing it holds
		}
		switch v := (*op).(type) {
		case *ssa.Function:
			if mc, ok := instr.(*ssa.MakeClosure); ok && mc.Fn == v && v.Parent() != nil {
				continue // a closure of this function, scanned with it
			}
			out = append(out, s.ref(v, pos)...)
		case *ssa.Global:
			if obj, ok := v.Object().(*types.Var); ok {
				out = append(out, s.object(obj, pos, "uses "+objName(obj))...)
			}
		}
	}
	return out
}

// call returns what a static call to callee reaches.
func (s *state) call(callee *ssa.Function, pos token.Pos) []item {
	if callee.Parent() != nil {
		return nil // a closure of this function, scanned with it
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return nil // the package initializer of an import, or a body-less synthetic
	}
	out := s.object(obj.Origin(), pos, "calls "+obj.Origin().FullName())
	if targs := callee.TypeArgs(); len(targs) > 0 {
		for _, t := range targs {
			out = append(out, s.typeItems(t, pos, "instantiates "+obj.Origin().FullName()+" with %s")...)
		}
	}
	return out
}

// ref returns what using a function as a value reaches: what calling it
// may.
func (s *state) ref(v ssa.Value, pos token.Pos) []item {
	fn := v.(*ssa.Function)
	if fn.Parent() != nil {
		return nil
	}
	obj, ok := fn.Object().(*types.Func)
	if !ok {
		return nil
	}
	return s.object(obj.Origin(), pos, "uses "+obj.Origin().FullName()+" as a value")
}

// typeItems returns what the methods of a value of type t reach, and those
// of its type arguments, for a value converted to an interface or passed as
// a type argument. desc formats the type.
func (s *state) typeItems(t types.Type, pos token.Pos, desc string) []item {
	if types.IsInterface(t) {
		return nil
	}
	if _, ok := types.Unalias(t).(*types.TypeParam); ok {
		return nil // the instantiation is charged with its type arguments
	}
	var out []item
	name := types.TypeString(t, nil)
	d := fmt.Sprintf(desc, name)
	mset := s.msets.MethodSet(t)
	for m := range mset.Methods() {
		if fn, ok := m.Obj().(*types.Func); ok {
			out = append(out, s.named(fn.Origin(), pos, d, name)...)
		}
	}
	if ptr, ok := types.Unalias(t).(*types.Pointer); ok {
		t = ptr.Elem()
	}
	if named, ok := types.Unalias(t).(*types.Named); ok {
		for targ := range named.TypeArgs().Types() {
			out = append(out, s.typeItems(targ, pos, desc)...)
		}
	}
	return out
}

// object returns the item for using obj, a function or package variable:
// a dependency on its node in this package, or what the table or its fact
// says it reaches.
func (s *state) object(obj types.Object, pos token.Pos, desc string) []item {
	return s.named(obj, pos, desc, objName(obj))
}

// named is object, with name standing for obj when the table lists it.
func (s *state) named(obj types.Object, pos token.Pos, desc, name string) []item {
	if obj.Pkg() == nil || obj.Pkg().Path() == "miren.dev/proof/constrain" {
		return nil
	}
	if n := s.nodes[obj]; n != nil {
		return []item{{pos: pos, desc: desc, dep: n}}
	}
	if obj.Pkg() == s.pass.Pkg {
		return nil // no body, such as a function written in assembly
	}
	var it item
	if caps, ok := tableCaps(obj); ok {
		if caps == 0 {
			return nil
		}
		it = item{pos: pos, desc: desc, caps: caps}
		for i := range it.via {
			if caps&(1<<i) != 0 {
				it.via[i] = name
			}
		}
		return []item{it}
	}
	var fact Needs
	if !s.pass.ImportObjectFact(obj, &fact) || fact.Caps == 0 {
		return nil
	}
	it = item{pos: pos, desc: desc, caps: fact.Caps}
	copy(it.via[:], fact.Via)
	return []item{it}
}

func objName(obj types.Object) string {
	if fn, ok := obj.(*types.Func); ok {
		return fn.Origin().FullName()
	}
	return obj.Pkg().Path() + "." + obj.Name()
}

func inTestFile(pass *analysis.Pass, pos token.Pos) bool {
	if !pos.IsValid() {
		return false
	}
	f := pass.Fset.File(pos)
	return f != nil && strings.HasSuffix(f.Name(), "_test.go")
}
