package contract

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"
)

// The provable fragment is a conjunction of difference constraints between
// integers and lengths, plus nil tests. Predicates are read as mathematical
// statements: i+1 <= n means the integer i+1, which can't wrap.

// Slot names a value that a predicate talks about. For Requires and Ensures it
// is a parameter, counting the receiver as parameter 0, or a result. For Assume
// it indexes the captured variables in Assumption.Vars.
type Slot struct {
	Result bool
	Index  int
}

type AtomKind uint8

const (
	Zero  AtomKind = iota // the constant 0
	Value                 // the slot's integer value
	Len                   // len of the slot
	Cap                   // cap of the slot
	Call                  // the result of the slot's method Method
)

// Atom is a term of a predicate. Path lists the struct fields that it reads
// from the slot, as indices that go through pointers implicitly, as Go's
// selectors do: v.xs is the slot v with Path [0]. A Call atom is what the
// method named Method returns for that receiver and Args, such as r.Len() or
// m.Get(k); the method promises NoWrite, NoPanic and Terminates, so two calls
// with the same arguments in the same memory state return the same value.
type Atom struct {
	Kind   AtomKind
	Slot   Slot
	Path   []int
	Method string
	Args   []Arg
}

// MaxArgs bounds the arguments of a method call in a predicate.
const MaxArgs = 4

// An Arg is an argument of a Call atom: a constant, or a slot or a field of
// one, plus K for an integer. Int holds an integer or bool constant (1 for
// true), and Str another constant as go/constant writes it, such as "nil" or
// a quoted string.
type Arg struct {
	Const bool
	Int   int64
	Str   string
	Slot  Slot
	Path  []int
	K     int64
}

// Diff states X - Y <= C.
type Diff struct {
	X, Y Atom
	C    int64
}

// NilTest states that a slot, or the field at Path in it, is nil (IsNil) or is
// not.
type NilTest struct {
	Slot  Slot
	Path  []int
	IsNil bool
}

// Pred is one compiled predicate, in disjunctive normal form: at least one of
// its Cases holds.
type Pred struct {
	Src   string
	Cases []Conj
}

// Conj is a conjunction: all of its Diffs, Nils and Mods hold.
type Conj struct {
	Diffs []Diff
	Nils  []NilTest
	Mods  []Mod
}

// Mod states that X is congruent to R modulo M, where M >= 2 and
// 0 <= R < M. X is a Value, Len or Cap atom.
type Mod struct {
	X    Atom
	M, R int64
}

// maxCases bounds the cases of a predicate, which grow as a product under &&.
const maxCases = 8

// Assumption is a compiled constrain.Assume.
type Assumption struct {
	Pred Pred
	Vars []string // the captured variable that each slot names
}

type compiler struct {
	info    *types.Info
	sizes   types.Sizes
	resolve func(*types.Var) (Slot, bool)
	// method accepts a call of a method in a predicate, or is nil where
	// predicates can't call methods.
	method func(call *ast.CallExpr, fn *types.Func)
}

func compile(info *types.Info, sizes types.Sizes, e ast.Expr, resolve func(*types.Var) (Slot, bool), method func(*ast.CallExpr, *types.Func)) (Pred, error) {
	c := &compiler{info: info, sizes: sizes, resolve: resolve, method: method}
	cases, err := c.dnf(e, false)
	if err != nil {
		return Pred{}, err
	}
	if len(cases) == 0 {
		return Pred{}, fmt.Errorf("predicate %s is always false", types.ExprString(e))
	}
	return Pred{Src: types.ExprString(e), Cases: cases}, nil
}

func outside(e ast.Expr) error {
	return fmt.Errorf("%s is outside the provable fragment", types.ExprString(e))
}

// dnf compiles e to a disjunction of conjunctions, or its negation when neg
// is set. No cases means false.
func (c *compiler) dnf(e ast.Expr, neg bool) ([]Conj, error) {
	e = ast.Unparen(e)
	if tv := c.info.Types[e]; tv.Value != nil && tv.Value.Kind() == constant.Bool {
		if constant.BoolVal(tv.Value) != neg {
			return []Conj{{}}, nil
		}
		return nil, nil
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		return c.dnf(u.X, !neg)
	}
	if isBool(c.info.TypeOf(e)) {
		switch e.(type) {
		case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr:
			// A bool is the integer 1 when true and 0 when false.
			s, path, err := c.ref(e)
			b := Atom{Kind: Value, Slot: s, Path: path}
			d := Diff{X: Atom{Kind: Zero}, Y: b, C: -1} // b >= 1
			if neg {
				d = Diff{X: b, Y: Atom{Kind: Zero}, C: 0} // b <= 0
			}
			return []Conj{{Diffs: []Diff{d}}}, err
		}
	}
	b, ok := e.(*ast.BinaryExpr)
	if !ok {
		return nil, outside(e)
	}
	op := b.Op
	if neg {
		op = map[token.Token]token.Token{
			token.LAND: token.LOR, token.LOR: token.LAND,
			token.LSS: token.GEQ, token.GEQ: token.LSS, token.GTR: token.LEQ,
			token.LEQ: token.GTR, token.EQL: token.NEQ, token.NEQ: token.EQL,
		}[op]
	}
	switch op {
	case token.LAND, token.LOR:
		x, err := c.dnf(b.X, neg)
		if err != nil {
			return nil, err
		}
		y, err := c.dnf(b.Y, neg)
		if err != nil {
			return nil, err
		}
		var out []Conj
		if op == token.LOR {
			out = append(x, y...)
		} else {
			for _, p := range x {
				for _, q := range y {
					out = append(out, Conj{
						Diffs: slices.Concat(p.Diffs, q.Diffs),
						Nils:  slices.Concat(p.Nils, q.Nils),
						Mods:  slices.Concat(p.Mods, q.Mods),
					})
				}
			}
		}
		if len(out) > maxCases {
			return nil, fmt.Errorf("%s has more than %d cases", types.ExprString(e), maxCases)
		}
		return out, nil
	case token.EQL, token.NEQ:
		if n, ok, err := c.nilTest(b); ok || err != nil {
			n.IsNil = op == token.EQL
			return []Conj{{Nils: []NilTest{n}}}, err
		}
		if conj, ok, err := c.mod(b); ok || err != nil {
			if op == token.NEQ {
				return nil, fmt.Errorf("%s: a predicate can state only that a remainder equals a constant", types.ExprString(e))
			}
			return []Conj{conj}, err
		}
	case token.LSS, token.LEQ, token.GTR, token.GEQ:
	default:
		return nil, outside(e)
	}
	x, cx, err := c.term(b.X)
	if err != nil {
		return nil, err
	}
	y, cy, err := c.term(b.Y)
	if err != nil {
		return nil, err
	}
	// le states x + cx <= y + cy, or < if strict.
	le := func(x Atom, cx int64, y Atom, cy int64, strict bool) (Diff, error) {
		k, ok := sub(cy, cx)
		if strict {
			k, ok = sub(k, 1)
		}
		if !ok {
			return Diff{}, fmt.Errorf("constants in %s overflow", types.ExprString(e))
		}
		return Diff{X: x, Y: y, C: k}, nil
	}
	one := func(ds ...Diff) []Conj { return []Conj{{Diffs: ds}} }
	switch op {
	case token.LSS, token.LEQ:
		d, err := le(x, cx, y, cy, op == token.LSS)
		return one(d), err
	case token.GTR, token.GEQ:
		d, err := le(y, cy, x, cx, op == token.GTR)
		return one(d), err
	case token.EQL:
		d1, err1 := le(x, cx, y, cy, false)
		d2, err2 := le(y, cy, x, cx, false)
		return one(d1, d2), cmp.Or(err1, err2)
	default: // NEQ: x < y || x > y
		d1, err1 := le(x, cx, y, cy, true)
		d2, err2 := le(y, cy, x, cx, true)
		return append(one(d1), one(d2)...), cmp.Or(err1, err2)
	}
}

// mod reads x % m == r, where m >= 2 and r are constants, as x ≡ r (mod m).
// Go's remainder has the sign of x, so r > 0 also means x > 0 and r < 0
// means x < 0.
func (c *compiler) mod(b *ast.BinaryExpr) (Conj, bool, error) {
	x, y := ast.Unparen(b.X), ast.Unparen(b.Y)
	if c.info.Types[x].Value != nil {
		x, y = y, x
	}
	rem, ok := x.(*ast.BinaryExpr)
	if !ok || rem.Op != token.REM {
		return Conj{}, false, nil
	}
	mv, rv := c.info.Types[rem.Y].Value, c.info.Types[y].Value
	if mv == nil || rv == nil {
		return Conj{}, true, fmt.Errorf("%s: a remainder needs a constant divisor and a constant on the other side", types.ExprString(b))
	}
	m, ok1 := constant.Int64Val(constant.ToInt(mv))
	r, ok2 := constant.Int64Val(constant.ToInt(rv))
	if !ok1 || !ok2 || m < 2 || m > 1<<60 || r <= -m || r >= m {
		return Conj{}, true, fmt.Errorf("%s: a remainder needs a divisor of at least 2 and a result it can take", types.ExprString(b))
	}
	at, k, err := c.term(rem.X)
	if err != nil {
		return Conj{}, true, err
	}
	if at.Kind != Value && at.Kind != Len && at.Kind != Cap {
		return Conj{}, true, outside(rem.X)
	}
	// at + k ≡ r, so at ≡ r - k; k is a constant, so its remainder can't
	// overflow.
	res := ((r-k%m)%m + m) % m
	conj := Conj{Mods: []Mod{{X: at, M: m, R: res}}}
	switch {
	case r > 0: // at + k >= 0, as 0 - at <= k
		conj.Diffs = []Diff{{X: Atom{Kind: Zero}, Y: at, C: k}}
	case r < 0: // at + k <= 0
		nk, ok := sub(0, k)
		if !ok {
			return Conj{}, true, fmt.Errorf("constants in %s overflow", types.ExprString(b))
		}
		conj.Diffs = []Diff{{X: at, Y: Atom{Kind: Zero}, C: nk}}
	}
	return conj, true, nil
}

func (c *compiler) nilTest(b *ast.BinaryExpr) (NilTest, bool, error) {
	x, y := ast.Unparen(b.X), ast.Unparen(b.Y)
	if c.info.Types[x].IsNil() {
		x, y = y, x
	}
	if !c.info.Types[y].IsNil() {
		return NilTest{}, false, nil
	}
	slot, path, err := c.ref(x)
	if err != nil {
		return NilTest{}, true, err
	}
	return NilTest{Slot: slot, Path: path}, true, nil
}

// ref reads e as a slot or a chain of field selections from one.
func (c *compiler) ref(e ast.Expr) (Slot, []int, error) {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		s, err := c.slot(e)
		return s, nil, err
	case *ast.StarExpr:
		return c.ref(e.X)
	case *ast.SelectorExpr:
		sel := c.info.Selections[e]
		if sel == nil || sel.Kind() != types.FieldVal {
			return Slot{}, nil, outside(e)
		}
		s, path, err := c.ref(e.X)
		return s, slices.Concat(path, sel.Index()), err
	}
	return Slot{}, nil, outside(e)
}

func (c *compiler) slot(id *ast.Ident) (Slot, error) {
	v, ok := c.info.Uses[id].(*types.Var)
	if !ok {
		return Slot{}, outside(id)
	}
	s, ok := c.resolve(v)
	if !ok {
		return Slot{}, fmt.Errorf("predicate may not mention %s here", id.Name)
	}
	return s, nil
}

// term reads e as an atom plus a constant.
func (c *compiler) term(e ast.Expr) (Atom, int64, error) {
	e = ast.Unparen(e)
	tv := c.info.Types[e]
	if !isInteger(tv.Type) {
		return Atom{}, 0, outside(e)
	}
	if tv.Value != nil {
		n, ok := constant.Int64Val(constant.ToInt(tv.Value))
		if !ok {
			return Atom{}, 0, fmt.Errorf("constant %s does not fit in int64", types.ExprString(e))
		}
		return Atom{Kind: Zero}, n, nil
	}
	switch e := e.(type) {
	case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr:
		s, path, err := c.ref(e)
		return Atom{Kind: Value, Slot: s, Path: path}, 0, err
	case *ast.CallExpr:
		if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && c.method != nil {
			if s := c.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
				return c.call(e, sel, s)
			}
		}
		if c.info.Types[e.Fun].IsType() && len(e.Args) == 1 {
			// A conversion keeps the mathematical value only if the target
			// type holds every value of the source type.
			if !Lossless(c.info.TypeOf(e.Args[0]), tv.Type, c.sizes) {
				return Atom{}, 0, fmt.Errorf("conversion %s may change the value", types.ExprString(e))
			}
			return c.term(e.Args[0])
		}
		b, ok := c.info.Uses[calleeIdent(e.Fun)].(*types.Builtin)
		if !ok || (b.Name() != "len" && b.Name() != "cap") || len(e.Args) != 1 {
			return Atom{}, 0, outside(e)
		}
		s, path, err := c.ref(e.Args[0])
		if err != nil {
			return Atom{}, 0, err
		}
		kind := Len
		if b.Name() == "cap" {
			kind = Cap
		}
		return Atom{Kind: kind, Slot: s, Path: path}, 0, nil
	case *ast.BinaryExpr:
		if e.Op != token.ADD && e.Op != token.SUB {
			break
		}
		x, y := e.X, e.Y
		if e.Op == token.ADD && c.info.Types[x].Value != nil {
			x, y = y, x
		}
		k := c.info.Types[y].Value
		if k == nil {
			break
		}
		a, n, err := c.term(x)
		if err != nil {
			return Atom{}, 0, err
		}
		m, ok := constant.Int64Val(constant.ToInt(k))
		sum, ok2 := add(n, m)
		if e.Op == token.SUB {
			sum, ok2 = sub(n, m)
		}
		if !ok || !ok2 {
			return Atom{}, 0, fmt.Errorf("constants in %s overflow", types.ExprString(e))
		}
		return a, sum, nil
	}
	return Atom{}, 0, outside(e)
}

// call reads r.M(), a method call without arguments on a slot or a field of
// one. A promoted method, or a pointer method on a value, would need the
// address of a field, so the receiver must be what the method takes.
func (c *compiler) call(e *ast.CallExpr, sel *ast.SelectorExpr, s *types.Selection) (Atom, int64, error) {
	fn := s.Obj().(*types.Func)
	sig := fn.Signature()
	if sig.Variadic() || sig.Params().Len() > MaxArgs {
		return Atom{}, 0, fmt.Errorf("%s: a method in a predicate takes at most %d arguments and isn't variadic", types.ExprString(e), MaxArgs)
	}
	if len(s.Index()) > 1 {
		return Atom{}, 0, fmt.Errorf("%s: call %s on the embedded field that declares it", types.ExprString(e), fn.Name())
	}
	_, ptrRecv := sig.Recv().Type().Underlying().(*types.Pointer)
	_, ptrArg := c.info.TypeOf(sel.X).Underlying().(*types.Pointer)
	if ptrRecv && !ptrArg {
		return Atom{}, 0, fmt.Errorf("%s: %s has a pointer receiver, so call it on a pointer", types.ExprString(e), fn.Name())
	}
	slot, path, err := c.ref(sel.X)
	if err != nil {
		return Atom{}, 0, err
	}
	var args []Arg
	for i, x := range e.Args {
		a, err := c.arg(x, sig.Params().At(i).Type())
		if err != nil {
			return Atom{}, 0, err
		}
		args = append(args, a)
	}
	c.method(e, fn)
	return Atom{Kind: Call, Slot: slot, Path: path, Method: fn.Name(), Args: args}, 0, nil
}

// arg reads an argument of a method call: a constant, or a slot or a field
// of one with the parameter's own type, plus or minus a constant for an
// integer, as in m.Get(i+1).
func (c *compiler) arg(e ast.Expr, param types.Type) (Arg, error) {
	tv := c.info.Types[ast.Unparen(e)]
	if tv.IsNil() {
		return Arg{Const: true, Str: "nil"}, nil
	}
	if tv.Value != nil {
		switch {
		case isInteger(param):
			n, ok := constant.Int64Val(constant.ToInt(tv.Value))
			if !ok {
				return Arg{}, fmt.Errorf("constant %s does not fit in int64", types.ExprString(e))
			}
			return Arg{Const: true, Int: n}, nil
		case isBool(param):
			n := int64(0)
			if constant.BoolVal(tv.Value) {
				n = 1
			}
			return Arg{Const: true, Int: n}, nil
		case tv.Value.Kind() == constant.String:
			return Arg{Const: true, Str: tv.Value.ExactString()}, nil
		}
		return Arg{}, fmt.Errorf("%s: a constant argument must be an integer, bool, string or nil", types.ExprString(e))
	}
	if !types.Identical(tv.Type, param) {
		return Arg{}, fmt.Errorf("%s: pass an argument of the parameter's type, %s", types.ExprString(e), param)
	}
	bad := fmt.Errorf("%s: an argument must be a constant or a value, plus or minus a constant for an integer, as in m.Get(k) or m.Get(i+1)", types.ExprString(e))
	if isInteger(param) {
		at, k, err := c.term(e)
		if err != nil || at.Kind != Value {
			return Arg{}, bad
		}
		return Arg{Slot: at.Slot, Path: at.Path, K: k}, nil
	}
	slot, path, err := c.ref(e)
	if err != nil {
		return Arg{}, bad
	}
	return Arg{Slot: slot, Path: path}, nil
}

func calleeIdent(e ast.Expr) *ast.Ident {
	id, _ := ast.Unparen(e).(*ast.Ident)
	return id
}

func isBool(t types.Type) bool {
	b, ok := t.(*types.Basic)
	if t != nil {
		b, ok = t.Underlying().(*types.Basic)
	}
	return ok && b.Info()&types.IsBoolean != 0
}

func isInteger(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func add(a, b int64) (int64, bool) {
	s := a + b
	return s, (b >= 0) == (s >= a)
}

func sub(a, b int64) (int64, bool) {
	if b == math.MinInt64 {
		return 0, false
	}
	return add(a, -b)
}

// Range returns the bounds of an integer type that fit in int64. hasMax is
// false when the type's maximum exceeds math.MaxInt64.
func Range(t types.Type, sizes types.Sizes) (min, max int64, hasMax bool) {
	if isBool(t) {
		return 0, 1, true
	}
	b, ok := t.Underlying().(*types.Basic)
	if !ok || b.Info()&types.IsInteger == 0 {
		return 0, 0, false
	}
	bits := 8 * sizes.Sizeof(b)
	if b.Info()&types.IsUnsigned != 0 {
		if bits >= 64 {
			return 0, 0, false
		}
		return 0, 1<<bits - 1, true
	}
	if bits >= 64 {
		return math.MinInt64, math.MaxInt64, true
	}
	return -(1 << (bits - 1)), 1<<(bits-1) - 1, true
}

// Lossless reports whether converting an integer of type from to type to always
// keeps its value.
func Lossless(from, to types.Type, sizes types.Sizes) bool {
	if !isInteger(from) || !isInteger(to) {
		return false
	}
	fmin, fmax, fok := Range(from, sizes)
	tmin, tmax, tok := Range(to, sizes)
	if tmin > fmin {
		return false
	}
	return !tok || (fok && fmax <= tmax)
}
