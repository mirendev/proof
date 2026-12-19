package contract

import (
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
)

// Atom is a term of a predicate. Path lists the struct fields that it reads
// from the slot, as indices that go through pointers implicitly, as Go's
// selectors do: v.xs is the slot v with Path [0].
type Atom struct {
	Kind AtomKind
	Slot Slot
	Path []int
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

// Pred is one compiled predicate: all of its Diffs and Nils hold.
type Pred struct {
	Src   string
	Diffs []Diff
	Nils  []NilTest
}

// Assumption is a compiled constrain.Assume.
type Assumption struct {
	Pred Pred
	Vars []string // the captured variable that each slot names
}

type compiler struct {
	info    *types.Info
	sizes   types.Sizes
	resolve func(*types.Var) (Slot, bool)
	pred    Pred
}

func compile(info *types.Info, sizes types.Sizes, e ast.Expr, resolve func(*types.Var) (Slot, bool)) (Pred, error) {
	c := &compiler{info: info, sizes: sizes, resolve: resolve, pred: Pred{Src: types.ExprString(e)}}
	if err := c.conj(e); err != nil {
		return Pred{}, err
	}
	return c.pred, nil
}

func outside(e ast.Expr) error {
	return fmt.Errorf("%s is outside the provable fragment", types.ExprString(e))
}

func (c *compiler) conj(e ast.Expr) error {
	e = ast.Unparen(e)
	if tv := c.info.Types[e]; tv.Value != nil && tv.Value.Kind() == constant.Bool {
		if constant.BoolVal(tv.Value) {
			return nil
		}
		return fmt.Errorf("predicate %s is always false", types.ExprString(e))
	}
	b, ok := e.(*ast.BinaryExpr)
	if !ok {
		return outside(e)
	}
	switch b.Op {
	case token.LAND:
		if err := c.conj(b.X); err != nil {
			return err
		}
		return c.conj(b.Y)
	case token.EQL, token.NEQ:
		if ok, err := c.nilTest(b); ok || err != nil {
			return err
		}
		if b.Op == token.NEQ {
			return outside(e)
		}
	case token.LSS, token.LEQ, token.GTR, token.GEQ:
	default:
		return outside(e)
	}
	x, cx, err := c.term(b.X)
	if err != nil {
		return err
	}
	y, cy, err := c.term(b.Y)
	if err != nil {
		return err
	}
	// x + cx  op  y + cy
	le := func(x Atom, cx int64, y Atom, cy int64, strict bool) error {
		k, ok := sub(cy, cx)
		if strict {
			k, ok = sub(k, 1)
		}
		if !ok {
			return fmt.Errorf("constants in %s overflow", types.ExprString(e))
		}
		c.pred.Diffs = append(c.pred.Diffs, Diff{X: x, Y: y, C: k})
		return nil
	}
	switch b.Op {
	case token.LSS:
		return le(x, cx, y, cy, true)
	case token.LEQ:
		return le(x, cx, y, cy, false)
	case token.GTR:
		return le(y, cy, x, cx, true)
	case token.GEQ:
		return le(y, cy, x, cx, false)
	default: // EQL
		if err := le(x, cx, y, cy, false); err != nil {
			return err
		}
		return le(y, cy, x, cx, false)
	}
}

func (c *compiler) nilTest(b *ast.BinaryExpr) (bool, error) {
	x, y := ast.Unparen(b.X), ast.Unparen(b.Y)
	if c.info.Types[x].IsNil() {
		x, y = y, x
	}
	if !c.info.Types[y].IsNil() {
		return false, nil
	}
	slot, path, err := c.ref(x)
	if err != nil {
		return true, err
	}
	c.pred.Nils = append(c.pred.Nils, NilTest{Slot: slot, Path: path, IsNil: b.Op == token.EQL})
	return true, nil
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

func calleeIdent(e ast.Expr) *ast.Ident {
	id, _ := ast.Unparen(e).(*ast.Ident)
	return id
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
