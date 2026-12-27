package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/printer"
	"go/types"
	"maps"
	"math"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/typeutil"
)

const constrainPath = "miren.dev/proof/constrain"

// A contract is what proofgen reads from a function's leading constrain
// calls.
type contract struct {
	requires, ensures []*ast.FuncLit
	trusted, noPanic  bool
}

// gen writes the tests of one package.
type gen struct {
	pkg     *packages.Package
	where   map[*types.TypeName]*ast.FuncLit
	imports map[string]string // name to path
	decls   []*ast.FuncDecl   // the package's functions
	body    bytes.Buffer
}

// generate returns the test file for pkg, or nil when it has no function
// to test, with the number of tests and the functions it skipped and why.
func generate(pkg *packages.Package) ([]byte, int, []string) {
	g := &gen{pkg: pkg, where: map[*types.TypeName]*ast.FuncLit{}, imports: map[string]string{"testing": "testing"}}
	var decls []*ast.FuncDecl
	for _, f := range pkg.Syntax {
		for _, d := range f.Decls {
			decl, ok := d.(*ast.FuncDecl)
			if !ok || decl.Body == nil {
				continue
			}
			if decl.Name.Name == "_" && decl.Recv == nil {
				g.readWhere(decl)
				continue
			}
			decls = append(decls, decl)
		}
	}
	g.decls = decls
	tests := 0
	var skips []string
	for _, decl := range decls {
		c := g.read(decl)
		if len(c.ensures) == 0 && !(c.trusted && c.noPanic) {
			continue
		}
		fn := g.pkg.TypesInfo.Defs[decl.Name].(*types.Func)
		if why := g.test(decl, fn, c); why != "" {
			skips = append(skips, fmt.Sprintf("%s: %s", fn.FullName(), why))
			continue
		}
		tests++
	}
	if tests == 0 {
		return nil, 0, skips
	}
	var out bytes.Buffer
	fmt.Fprintf(&out, "%s\npackage %s\n\nimport (\n", header, pkg.Name)
	names := make([]string, 0, len(g.imports))
	for name := range g.imports {
		names = append(names, name)
	}
	slices.SortFunc(names, func(a, b string) int { return strings.Compare(g.imports[a], g.imports[b]) })
	for _, name := range names {
		if path := g.imports[name]; filepath.Base(path) == name {
			fmt.Fprintf(&out, "\t%q\n", path)
		} else {
			fmt.Fprintf(&out, "\t%s %q\n", name, path)
		}
	}
	out.WriteString(")\n")
	out.Write(g.body.Bytes())
	src, err := format.Source(out.Bytes())
	if err != nil {
		panic(fmt.Sprintf("proofgen wrote invalid Go for %s: %v\n%s", pkg.PkgPath, err, out.Bytes()))
	}
	return src, tests, skips
}

// constrainCall returns the name of the constrain function a statement
// calls, if any.
func (g *gen) constrainCall(stmt ast.Stmt) (*ast.CallExpr, string) {
	es, ok := stmt.(*ast.ExprStmt)
	if !ok {
		return nil, ""
	}
	call, ok := es.X.(*ast.CallExpr)
	if !ok {
		return nil, ""
	}
	fn, ok := typeutil.Callee(g.pkg.TypesInfo, call).(*types.Func)
	if !ok || fn.Pkg() == nil || fn.Pkg().Path() != constrainPath {
		return nil, ""
	}
	return call, fn.Name()
}

func (g *gen) readWhere(decl *ast.FuncDecl) {
	for _, stmt := range decl.Body.List {
		call, name := g.constrainCall(stmt)
		if name != "Where" {
			continue
		}
		lit, ok := ast.Unparen(call.Args[0]).(*ast.FuncLit)
		if !ok || len(lit.Type.Params.List) != 1 || !single(lit) {
			continue
		}
		named, ok := types.Unalias(g.pkg.TypesInfo.TypeOf(lit.Type.Params.List[0].Type)).(*types.Named)
		if ok {
			g.where[named.Obj()] = lit
		}
	}
}

func (g *gen) read(decl *ast.FuncDecl) contract {
	var c contract
	for _, stmt := range decl.Body.List {
		call, name := g.constrainCall(stmt)
		if call == nil || name == "Assume" {
			break
		}
		lit, _ := ast.Unparen(firstArg(call)).(*ast.FuncLit)
		switch name {
		case "Requires":
			if lit != nil && single(lit) {
				c.requires = append(c.requires, lit)
			}
		case "Ensures":
			if lit != nil && single(lit) {
				c.ensures = append(c.ensures, lit)
			}
		case "Trusted":
			c.trusted = true
		case "NoPanic":
			c.noPanic = true
		}
	}
	return c
}

func firstArg(call *ast.CallExpr) ast.Expr {
	if len(call.Args) == 0 {
		return nil
	}
	return call.Args[0]
}

// single reports whether a predicate is one return statement, as the
// contract pass requires.
func single(lit *ast.FuncLit) bool {
	if len(lit.Body.List) != 1 {
		return false
	}
	ret, ok := lit.Body.List[0].(*ast.ReturnStmt)
	return ok && len(ret.Results) == 1
}

func result(lit *ast.FuncLit) ast.Expr {
	return lit.Body.List[0].(*ast.ReturnStmt).Results[0]
}

// An arg is one receiver or parameter the test makes from a fuzz input.
type arg struct {
	name  string // its name in the function, which predicates use
	in    string // the fuzz input it comes from
	fuzz  string // the type of the fuzz input it comes from
	decl  string // the statements that declare it from the input
	kind  types.BasicKind
	slice bool // the input is a []byte, whose length matters
	where *ast.FuncLit
}

// test writes the fuzz test for fn, or returns why it can't.
func (g *gen) test(decl *ast.FuncDecl, fn *types.Func, c contract) string {
	sig := fn.Signature()
	if sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 {
		return "it has type parameters"
	}
	var vars []*types.Var
	if sig.Recv() != nil {
		vars = append(vars, sig.Recv())
	}
	for v := range sig.Params().Variables() {
		vars = append(vars, v)
	}
	// Names the predicates use must resolve to the same imports here.
	saved := maps.Clone(g.imports)
	var args []arg
	var recv *ctor // builds the receiver, when no fuzz input can
	recvName := ""
	inputs := 0
	input := func() string { inputs++; return fmt.Sprintf("proofA%d", inputs-1) }
	for i, v := range vars {
		name := v.Name()
		if name == "" || name == "_" {
			name = fmt.Sprintf("proofP%d", i)
		}
		if v == sig.Recv() {
			recvName = name
			if _, ok := g.arg(name, "", v.Type()); !ok {
				k, why := g.constructor(v.Type(), input)
				if k == nil {
					g.imports = saved
					return fmt.Sprintf("can't build a receiver of type %s: %s", types.TypeString(v.Type(), types.RelativeTo(g.pkg.Types)), why)
				}
				recv = k
				continue
			}
		}
		a, ok := g.arg(name, input(), v.Type())
		if !ok {
			g.imports = saved
			return fmt.Sprintf("can't fuzz %s of type %s", v.Name(), types.TypeString(v.Type(), types.RelativeTo(g.pkg.Types)))
		}
		args = append(args, a)
	}
	// Every fuzz input, the constructor's first.
	all := args
	lits := slices.Concat(c.requires, c.ensures)
	if recv != nil {
		all = slices.Concat(recv.args, args)
		lits = append(lits, recv.requires...)
	}
	for _, a := range all {
		if a.where != nil {
			lits = append(lits, a.where)
		}
	}
	exprs := map[*ast.FuncLit]string{}
	for _, lit := range lits {
		exprs[lit] = g.text(result(lit))
	}
	if !g.useImports(slices.Collect(maps.Keys(exprs))) {
		g.imports = saved
		return "its contract names two packages with the same name"
	}

	pos := g.pkg.Fset.Position(decl.Pos())
	at := func(lit *ast.FuncLit) string {
		p := g.pkg.Fset.Position(lit.Pos())
		return fmt.Sprintf("%s:%d", filepath.Base(p.Filename), p.Line)
	}
	b := &g.body
	testName := "FuzzProof" + fn.Name()
	callee := fn.Name()
	if recv := sig.Recv(); recv != nil {
		rt := types.Unalias(recv.Type())
		if p, ok := rt.(*types.Pointer); ok {
			rt = types.Unalias(p.Elem())
		}
		tn := rt.(*types.Named).Obj().Name()
		testName = "FuzzProof" + tn + "_" + fn.Name()
		callee = recvName + "." + fn.Name()
	}
	what := "Ensures"
	if len(c.ensures) == 0 {
		what = "NoPanic"
	}
	from := ""
	if recv != nil {
		from = ", with receivers from " + recv.fn.Name()
	}
	fmt.Fprintf(b, "\n// %s checks %s's %s, from %s:%d, on inputs that meet its Requires%s.\n", testName, fn.Name(), what, filepath.Base(pos.Filename), pos.Line, from)
	fmt.Fprintf(b, "func %s(proofF *testing.F) {\n", testName)
	for _, row := range g.seeds(all, lits) {
		fmt.Fprintf(b, "\tproofF.Add(%s)\n", strings.Join(row, ", "))
	}
	var params []string
	for _, a := range all {
		params = append(params, a.in+" "+a.fuzz)
	}
	fmt.Fprintf(b, "\tproofF.Fuzz(func(proofT *testing.T, %s) {\n", strings.Join(params, ", "))
	// The Where of a parameter's type holds for every value of it, so
	// test it on the input before converting.
	g.declare(b, "\t\t", args, exprs)
	if recv != nil {
		g.construct(b, recv, recvName, exprs)
	}
	for _, lit := range c.requires {
		fmt.Fprintf(b, "\t\tif !(%s) {\n\t\t\tproofT.Skip()\n\t\t}\n", exprs[lit])
	}
	if !c.noPanic {
		b.WriteString("\t\tdefer func() {\n\t\t\tif r := recover(); r != nil {\n\t\t\t\tproofT.Skip(\"panicked, which the contract allows:\", r)\n\t\t\t}\n\t\t}()\n")
	} else {
		// Report the panic rather than crash, so the package's other
		// tests still run.
		g.imports["debug"] = "runtime/debug"
		fmt.Fprintf(b, "\t\tdefer func() {\n\t\t\tif r := recover(); r != nil {\n\t\t\t\tproofT.Errorf(\"%s panicked, which breaks its NoPanic: %%v\\n%%s\", r, debug.Stack())\n\t\t\t}\n\t\t}()\n", callee)
	}
	var callArgs []string
	for _, a := range args[len(args)-sig.Params().Len():] {
		callArgs = append(callArgs, a.name)
	}
	call := callee + "(" + strings.Join(callArgs, ", ")
	if sig.Variadic() {
		call += "..."
	}
	call += ")"
	nres := sig.Results().Len()
	if len(c.ensures) == 0 || nres == 0 {
		fmt.Fprintf(b, "\t\t%s\n", call)
	} else {
		var rs []string
		for i := range nres {
			rs = append(rs, fmt.Sprintf("proofR%d", i))
		}
		fmt.Fprintf(b, "\t\t%s := %s\n", strings.Join(rs, ", "), call)
		verbs := strings.TrimSuffix(strings.Repeat("%v, ", len(callArgs)), ", ")
		resVerbs := strings.TrimSuffix(strings.Repeat("%v, ", nres), ", ")
		for _, lit := range c.ensures {
			fmt.Fprintf(b, "\t\t{\n")
			for i := range nres {
				if name := g.paramName(lit, i); name != "_" {
					fmt.Fprintf(b, "\t\t\t%s := proofR%d\n", name, i)
				}
			}
			fmt.Fprintf(b, "\t\t\tif !(%s) {\n", exprs[lit])
			fmt.Fprintf(b, "\t\t\t\tproofT.Errorf(\"%s(%s) = %s, which breaks the Ensures at %%s: %%s\", %s)\n",
				callee, verbs, resVerbs,
				strings.Join(slices.Concat(callArgs, rs, []string{strconv.Quote(at(lit)), strconv.Quote(exprs[lit])}), ", "))
			fmt.Fprintf(b, "\t\t\t}\n\t\t}\n")
		}
	}
	b.WriteString("\t})\n}\n")
	return ""
}

// paramName returns the name of a predicate's i'th parameter, or _ when
// its expression doesn't use it, since an unused variable doesn't compile.
func (g *gen) paramName(lit *ast.FuncLit, i int) string {
	k := 0
	for _, field := range lit.Type.Params.List {
		names := field.Names
		if len(names) == 0 {
			names = []*ast.Ident{nil}
		}
		for _, id := range names {
			if k == i {
				if id == nil || id.Name == "_" {
					return "_"
				}
				obj := g.pkg.TypesInfo.Defs[id]
				used := false
				ast.Inspect(result(lit), func(n ast.Node) bool {
					if use, ok := n.(*ast.Ident); ok && g.pkg.TypesInfo.Uses[use] == obj {
						used = true
					}
					return !used
				})
				if used {
					return id.Name
				}
				return "_"
			}
			k++
		}
	}
	return "_"
}

// arg works out how the test makes a value of type t named name from the
// fuzz input in.
func (g *gen) arg(name, in string, t types.Type) (arg, bool) {
	a := arg{name: name, in: in}
	ts := types.TypeString(t, g.qualifier)
	var where *ast.FuncLit
	if named, ok := types.Unalias(t).(*types.Named); ok {
		where = g.where[named.Obj()]
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if !fuzzable(u.Kind()) {
			return a, false
		}
		a.kind, a.fuzz, a.where = u.Kind(), types.Typ[u.Kind()].Name(), where
		if types.Identical(t, types.Typ[u.Kind()]) {
			a.decl = fmt.Sprintf("\t\t%s := %s\n", name, in)
		} else {
			a.decl = fmt.Sprintf("\t\t%s := %s(%s)\n", name, ts, in)
		}
	case *types.Slice:
		e, ok := types.Unalias(u.Elem()).(*types.Basic)
		if !ok || e.Info()&types.IsInteger == 0 || e.Kind() == types.Uintptr {
			return a, false
		}
		a.fuzz, a.slice = "[]byte", true
		switch {
		case e.Kind() == types.Uint8 && types.Identical(t, types.NewSlice(types.Typ[types.Uint8])):
			a.decl = fmt.Sprintf("\t\t%s := %s\n", name, in)
		case e.Kind() == types.Uint8:
			a.decl = fmt.Sprintf("\t\t%s := %s(%s)\n", name, ts, in)
		default:
			// Each byte is one element, signed for signed types, so
			// lengths vary as much as bytes do.
			conv := "proofC"
			if e.Info()&types.IsUnsigned == 0 {
				conv = "int8(proofC)"
			}
			a.decl = fmt.Sprintf("\t\t%s := make(%s, len(%s))\n\t\tfor proofI, proofC := range %s {\n\t\t\t%s[proofI] = %s(%s)\n\t\t}\n",
				name, ts, in, in, name, e.Name(), conv)
		}
	default:
		return a, false
	}
	return a, true
}

func fuzzable(k types.BasicKind) bool {
	switch k {
	case types.Bool, types.String, types.Float32, types.Float64,
		types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
		types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64:
		return true
	}
	return false
}

func (g *gen) qualifier(p *types.Package) string {
	if p == g.pkg.Types {
		return ""
	}
	g.imports[p.Name()] = p.Path()
	return p.Name()
}

// useImports adds the imports that the predicates' expressions name, and
// reports false when a name would mean two packages.
func (g *gen) useImports(lits []*ast.FuncLit) bool {
	for _, lit := range lits {
		ok := true
		ast.Inspect(result(lit), func(n ast.Node) bool {
			id, isID := n.(*ast.Ident)
			if !isID {
				return true
			}
			pn, isPkg := g.pkg.TypesInfo.Uses[id].(*types.PkgName)
			if !isPkg {
				return true
			}
			if path, seen := g.imports[id.Name]; seen && path != pn.Imported().Path() {
				ok = false
			}
			g.imports[id.Name] = pn.Imported().Path()
			return ok
		})
		if !ok {
			return false
		}
	}
	return true
}

func (g *gen) text(e ast.Expr) string {
	var b bytes.Buffer
	printer.Fprint(&b, g.pkg.Fset, e)
	return b.String()
}

// seeds returns seed inputs around the integer constants in the contract:
// each constant, one less and one more, with 0, 1 and -1. Every integer
// takes the seed's value, and every length the value and one more.
func (g *gen) seeds(args []arg, lits []*ast.FuncLit) [][]string {
	vals := []int64{0, 1, -1}
	for _, lit := range lits {
		ast.Inspect(result(lit), func(n ast.Node) bool {
			e, ok := n.(ast.Expr)
			if !ok {
				return true
			}
			tv := g.pkg.TypesInfo.Types[e]
			if tv.Value == nil || tv.Value.Kind() != constant.Int {
				return true
			}
			if v, exact := constant.Int64Val(tv.Value); exact {
				for _, d := range []int64{-1, 0, 1} {
					if (d < 0 && v > math.MinInt64) || (d > 0 && v < math.MaxInt64) || d == 0 {
						vals = append(vals, v+d)
					}
				}
			}
			return false
		})
	}
	slices.Sort(vals)
	vals = slices.Compact(vals)
	if len(vals) > 24 {
		vals = vals[:24]
	}
	var rows [][]string
	seen := map[string]bool{}
	add := func(row []string) {
		if key := strings.Join(row, ","); !seen[key] {
			seen[key] = true
			rows = append(rows, row)
		}
	}
	for i, v := range vals {
		for _, extra := range []int64{0, 1} {
			var row []string
			for _, a := range args {
				row = append(row, g.seed(a, v, extra, i%2 == 1))
			}
			add(row)
		}
	}
	// go test -fuzz changes an integer by small steps, so it rarely
	// reaches the ends of a type, where arithmetic wraps. Seed them.
	for k := range 4 {
		var row []string
		for _, a := range args {
			lo, hi := intRange(a.kind)
			v := []int64{lo, lo + 1, hi - 1, hi}[k]
			if a.slice || a.kind == types.String || a.kind == types.Bool || a.kind == types.Float32 || a.kind == types.Float64 {
				v = 0
			}
			row = append(row, g.seed(a, v, 0, false))
		}
		add(row)
	}
	return rows
}

// seed returns the literal for one input: v for a number, a length of v
// plus extra for a string or slice.
func (g *gen) seed(a arg, v, extra int64, flag bool) string {
	if a.slice || a.kind == types.String {
		n := min(max(v, 0), 1<<12) + extra
		s := strconv.Quote(strings.Repeat("a", int(n)))
		if n > 16 {
			g.imports["strings"] = "strings"
			s = fmt.Sprintf("strings.Repeat(%q, %d)", "a", n)
		}
		if a.slice {
			return "[]byte(" + s + ")"
		}
		return s
	}
	switch a.kind {
	case types.Bool:
		return strconv.FormatBool(flag)
	case types.Float32, types.Float64:
		return fmt.Sprintf("%s(%d)", a.fuzz, v)
	}
	lo, hi := intRange(a.kind)
	return fmt.Sprintf("%s(%d)", a.fuzz, max(lo, min(v, hi)))
}

// intRange returns the bounds of an integer kind that fit in an int64.
func intRange(k types.BasicKind) (int64, int64) {
	switch k {
	case types.Int8:
		return math.MinInt8, math.MaxInt8
	case types.Int16:
		return math.MinInt16, math.MaxInt16
	case types.Int32:
		return math.MinInt32, math.MaxInt32
	case types.Uint8:
		return 0, math.MaxUint8
	case types.Uint16:
		return 0, math.MaxUint16
	case types.Uint32:
		return 0, math.MaxUint32
	case types.Uint, types.Uint64:
		return 0, math.MaxInt64 // what fits in an int64
	}
	return math.MinInt64, math.MaxInt64
}

// declare writes the statements that make args from their fuzz inputs,
// skipping inputs that break the Where of their types. The Where holds
// for every value of a type, so it is tested before converting.
func (g *gen) declare(b *bytes.Buffer, indent string, args []arg, exprs map[*ast.FuncLit]string) {
	for _, a := range args {
		if a.where != nil {
			fmt.Fprintf(b, "%sif %s := %s; !(%s) {\n%s\tproofT.Skip()\n%s}\n", indent, g.paramName(a.where, 0), a.in, exprs[a.where], indent, indent)
		}
	}
	for _, a := range args {
		b.WriteString(strings.ReplaceAll(a.decl, "\t\t", indent))
	}
}

// A ctor is a constructor that builds a receiver from fuzz inputs.
type ctor struct {
	fn       *types.Func
	args     []arg
	requires []*ast.FuncLit
	ptr      bool // it returns a pointer
	err      bool // it also returns an error
	addr     bool // the receiver is a pointer to what it returns
	deref    bool // the receiver is what its pointer points to
}

// constructor finds a function of this package that returns a receiver
// of type t, or a value t points to, with an optional error, and whose
// parameters can all come from fuzz inputs. A function named New and the
// type's name comes first, then New, then the other New functions, then
// the rest, each by name. Input names its fuzz inputs.
func (g *gen) constructor(t types.Type, input func() string) (*ctor, string) {
	named, _ := types.Unalias(t).(*types.Named)
	isPtr := false
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		named, isPtr = types.Unalias(p.Elem()).(*types.Named), true
	}
	if named == nil {
		return nil, "it isn't a named type"
	}
	want := "New" + named.Obj().Name()
	rank := func(name string) int {
		switch {
		case name == want:
			return 0
		case name == "New":
			return 1
		case strings.HasPrefix(name, "New"):
			return 2
		}
		return 3
	}
	var cands []*ctor
	for _, decl := range g.decls {
		if decl.Recv != nil {
			continue
		}
		fn, ok := g.pkg.TypesInfo.Defs[decl.Name].(*types.Func)
		if !ok {
			continue
		}
		sig := fn.Signature()
		res := sig.Results()
		if sig.TypeParams().Len() > 0 || res.Len() == 0 || res.Len() > 2 || res.Len() == 2 && !isError(res.At(1).Type()) {
			continue
		}
		k := &ctor{fn: fn, err: res.Len() == 2}
		r := types.Unalias(res.At(0).Type())
		rp, rIsPtr := r.(*types.Pointer)
		switch {
		case types.Identical(r, t):
			k.ptr = rIsPtr
		case isPtr && types.Identical(r, named):
			k.addr = true
		case !isPtr && rIsPtr && types.Identical(rp.Elem(), named):
			k.ptr, k.deref = true, true
		default:
			continue
		}
		cands = append(cands, k)
	}
	if len(cands) == 0 {
		return nil, "no function in its package returns one"
	}
	slices.SortStableFunc(cands, func(a, b *ctor) int {
		if d := rank(a.fn.Name()) - rank(b.fn.Name()); d != 0 {
			return d
		}
		return strings.Compare(a.fn.Name(), b.fn.Name())
	})
	var why []string
	for _, k := range cands {
		if g.ctorArgs(k, input) {
			return k, ""
		}
		why = append(why, k.fn.Name())
	}
	return nil, "can't fuzz the parameters of " + strings.Join(why, ", ")
}

// ctorArgs fills in a constructor's fuzz inputs and Requires, and reports
// false when a parameter can't come from one.
func (g *gen) ctorArgs(k *ctor, input func() string) bool {
	var args []arg
	params := k.fn.Signature().Params()
	for i := range params.Len() {
		v := params.At(i)
		name := v.Name()
		if name == "" || name == "_" {
			name = fmt.Sprintf("proofP%d", i)
		}
		a, ok := g.arg(name, "", v.Type())
		if !ok {
			return false
		}
		args = append(args, a)
	}
	for i := range args {
		a, _ := g.arg(args[i].name, input(), params.At(i).Type())
		args[i] = a
	}
	k.args = args
	for _, decl := range g.decls {
		if g.pkg.TypesInfo.Defs[decl.Name] == k.fn {
			k.requires = g.read(decl).requires
		}
	}
	return true
}

func isError(t types.Type) bool {
	return types.Identical(t, types.Universe.Lookup("error").Type())
}

// construct writes the statements that build the receiver recv from the
// constructor. The constructor runs in a closure, so its parameters can't
// clash with the method's, and a panic in it skips the input rather than
// failing a NoPanic method. An input that breaks its Requires, or on which
// it returns an error or nil, is skipped too.
func (g *gen) construct(b *bytes.Buffer, k *ctor, recv string, exprs map[*ast.FuncLit]string) {
	res := k.fn.Signature().Results()
	results := types.TypeString(res.At(0).Type(), g.qualifier)
	vals := "proofV"
	if k.err {
		results = "(" + results + ", error)"
		vals = "proofV, proofErr"
	}
	fmt.Fprintf(b, "\t\t%s := func() %s {\n", vals, results)
	g.declare(b, "\t\t\t", k.args, exprs)
	for _, lit := range k.requires {
		fmt.Fprintf(b, "\t\t\tif !(%s) {\n\t\t\t\tproofT.Skip()\n\t\t\t}\n", exprs[lit])
	}
	fmt.Fprintf(b, "\t\t\tdefer func() {\n\t\t\t\tif proofE := recover(); proofE != nil {\n\t\t\t\t\tproofT.Skip(%q, proofE)\n\t\t\t\t}\n\t\t\t}()\n", k.fn.Name()+" panicked:")
	var names []string
	for _, a := range k.args {
		names = append(names, a.name)
	}
	call := k.fn.Name() + "(" + strings.Join(names, ", ")
	if k.fn.Signature().Variadic() {
		call += "..."
	}
	fmt.Fprintf(b, "\t\t\treturn %s)\n\t\t}()\n", call)
	if k.err {
		fmt.Fprintf(b, "\t\tif proofErr != nil {\n\t\t\tproofT.Skip(%q, proofErr)\n\t\t}\n", k.fn.Name()+" failed:")
	}
	switch {
	case k.addr:
		fmt.Fprintf(b, "\t\t%s := &proofV\n", recv)
	case k.ptr:
		fmt.Fprintf(b, "\t\tif proofV == nil {\n\t\t\tproofT.Skip()\n\t\t}\n")
		if k.deref {
			fmt.Fprintf(b, "\t\t%s := *proofV\n", recv)
		} else {
			fmt.Fprintf(b, "\t\t%s := proofV\n", recv)
		}
	default:
		fmt.Fprintf(b, "\t\t%s := proofV\n", recv)
	}
}
