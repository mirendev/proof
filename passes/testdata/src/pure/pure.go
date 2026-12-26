package pure

import "miren.dev/proof/constrain"

type Ring struct {
	buf []int
}

func (r *Ring) Len() int {
	constrain.Requires(func() bool { return r != nil })
	constrain.Ensures(func(n int) bool { return n == len(r.buf) })
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return len(r.buf)
}

// Peek's callers prove against Len, and Len's Ensures proves the index.
// Len's Requires comes with it, so r isn't nil.
func (r *Ring) Peek(i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < r.Len() })
	constrain.NoPanic()
	return r.buf[i]
}

func (r *Ring) Push(x int) {
	constrain.Requires(func() bool { return r != nil })
	r.buf = append(r.buf, x)
}

func Sum(r *Ring) int {
	constrain.NoPanic()
	if r == nil {
		return 0
	}
	s := 0
	for i := 0; i < r.Len(); i++ {
		s += r.Peek(i)
	}
	return s
}

// A caller that knows the field proves through Len's Ensures.
func ByField(r *Ring, i int) int {
	if r == nil || i < 0 || i >= len(r.buf) {
		return 0
	}
	return r.Peek(i)
}

func OffByOne(r *Ring, i int) int {
	if r == nil || i < 0 || i > r.Len() {
		return 0
	}
	return r.Peek(i) // want `cannot prove Peek's precondition`
}

// Push writes memory, so the Len before it says nothing after it.
func AfterWrite(r *Ring) int {
	if r == nil || r.Len() == 0 {
		return 0
	}
	r.Push(1)
	return r.Peek(0) // want `cannot prove Peek's precondition`
}

func Unchecked(r *Ring) int {
	return r.Peek(0) // want `cannot prove Peek's precondition`
}

type Box struct{ n int }

func (b Box) N() int {
	constrain.Ensures(func(v int) bool { return v == b.n })
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return b.n
}

// A value method on a pointer dereferences it, so b isn't nil here.
func (b *Box) Slot(xs []int) int {
	constrain.Requires(func() bool { return 0 <= b.N() && b.N() < len(xs) })
	constrain.NoPanic()
	return xs[b.n]
}

func UseBox(b *Box, xs []int) int {
	if b == nil || b.N() < 0 || b.N() >= len(xs) {
		return 0
	}
	return b.Slot(xs)
}

func NewBox(xs []int) int {
	b := &Box{n: 1}
	if len(xs) > 1 {
		return b.Slot(xs)
	}
	return 0
}

func NilBox(xs []int) int {
	var b *Box
	if len(xs) > 1 {
		return b.Slot(xs) // want `cannot prove Slot's precondition`
	}
	return 0
}

// A method that doesn't promise purity reads as nothing.
func (r *Ring) Cap() int {
	return cap(r.buf)
}

// Size has no Ensures, so only the same call in the same memory state can
// prove Get's precondition.
func (r *Ring) Size() int {
	constrain.Requires(func() bool { return r != nil })
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return len(r.buf)
}

func (r *Ring) Get(i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < r.Size() })
	return i
}

func UseSize(r *Ring, i int) int {
	if r == nil || i < 0 || i >= r.Size() {
		return 0
	}
	return r.Get(i)
}

func OtherRing(r, q *Ring, i int) int {
	if r == nil || q == nil || i < 0 || i >= q.Size() {
		return 0
	}
	return r.Get(i) // want `cannot prove Get's precondition`
}

// r.Len() >= 0 follows from Len's Ensures, but calling Len needs r != nil.
func (r *Ring) Any() int {
	constrain.Requires(func() bool { return r.Len() >= 0 })
	return 0
}

func NilAny() int {
	var r *Ring
	return r.Any() // want `cannot prove Any's precondition`
}

func SomeAny(r *Ring) int {
	if r == nil {
		return 0
	}
	return r.Any()
}

type Table struct {
	slots map[string]int
	rows  []uint8
}

// Row has no Ensures, so only a call with the same key proves At's
// precondition.
func (t *Table) Row(k string) int {
	constrain.Requires(func() bool { return t != nil })
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return t.slots[k]
}

func (t *Table) At(k string, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < t.Row(k) })
	return i
}

func SameKey(t *Table, k string, i int) int {
	if t == nil || i < 0 || i >= t.Row(k) {
		return 0
	}
	return t.At(k, i)
}

func OtherKey(t *Table, k, j string, i int) int {
	if t == nil || i < 0 || i >= t.Row(j) {
		return 0
	}
	return t.At(k, i) // want `cannot prove At's precondition`
}

// Each use of "a" is its own constant in go/ssa, and they are equal.
func ConstKey(t *Table, i int) int {
	if t == nil || i < 0 || i >= t.Row("a") {
		return 0
	}
	return t.At("a", i)
}

func OtherConst(t *Table, i int) int {
	if t == nil || i < 0 || i >= t.Row("a") {
		return 0
	}
	return t.At("b", i) // want `cannot prove At's precondition`
}

func (t *Table) Byte(i int) int {
	constrain.Requires(func() bool { return t != nil && 0 <= i && i < len(t.rows) })
	constrain.Ensures(func(v int) bool { return v >= 0 })
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return int(t.rows[i])
}

// Proving t.Byte(2) >= 0 needs Byte's Requires with i = 2.
func (t *Table) Two() int {
	constrain.Requires(func() bool { return t.Byte(2) >= 0 })
	return 0
}

func ThreeRows(t *Table) int {
	if t == nil || len(t.rows) < 3 {
		return 0
	}
	return t.Two()
}

func TwoRows(t *Table) int {
	if t == nil || len(t.rows) < 2 {
		return 0
	}
	return t.Two() // want `cannot prove Two's precondition`
}

func (t *Table) Need5(i int) int {
	constrain.Requires(func() bool { return t.Byte(i) >= 5 })
	return 0
}

func SameRow(t *Table, i int) int {
	if t == nil || i < 0 || i >= len(t.rows) || t.Byte(i) < 5 {
		return 0
	}
	return t.Need5(i)
}

func OtherRow(t *Table, i, j int) int {
	if t == nil || i < 0 || i >= len(t.rows) || j < 0 || j >= len(t.rows) || t.Byte(i) < 5 {
		return 0
	}
	return t.Need5(j) // want `cannot prove Need5's precondition`
}

// Each i+1 in code is its own value in go/ssa, and they are the same
// argument. i < len(t.rows) keeps i+1 from wrapping, which the prover needs
// to relate i+1 to i.
func NextRow(t *Table, i int) int {
	if t == nil || i < 0 || i >= len(t.rows) || i+1 >= len(t.rows) || t.Byte(i+1) < 5 {
		return 0
	}
	return t.Need5(i + 1)
}

func (t *Table) NextAtLeast5(i int) int {
	constrain.Requires(func() bool { return t.Byte(i+1) >= 5 })
	return 0
}

func CheckNext(t *Table, i int) int {
	if t == nil || i < 0 || i >= len(t.rows) || i+1 >= len(t.rows) || t.Byte(i+1) < 5 {
		return 0
	}
	return t.NextAtLeast5(i)
}

func CheckSame(t *Table, i int) int {
	if t == nil || i < 0 || i >= len(t.rows) || t.Byte(i) < 5 {
		return 0
	}
	return t.NextAtLeast5(i) // want `cannot prove NextAtLeast5's precondition`
}

func (t *Table) Small(n int8) int {
	constrain.Requires(func() bool { return t != nil })
	constrain.Ensures(func(v int) bool { return v >= 0 })
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return len(t.rows)
}

// The predicate means the integer n+1, which must fit in an int8.
func (t *Table) After(n int8) int {
	constrain.Requires(func() bool { return t.Small(n+1) >= 0 })
	return 0
}

func AfterSmall(t *Table, n int8) int {
	if t == nil || n > 100 {
		return 0
	}
	return t.After(n)
}

func AfterAny(t *Table, n int8) int {
	if t == nil {
		return 0
	}
	return t.After(n) // want `cannot prove After's precondition`
}

func (t *Table) PrevAtLeast5(i int) int {
	constrain.Requires(func() bool { return t.Byte(i-1) >= 5 })
	return 0
}

func CheckPrev(t *Table, i int) int {
	if t == nil || i < 1 || i > len(t.rows) || t.Byte(i-1) < 5 {
		return 0
	}
	return t.PrevAtLeast5(i)
}

func (t *Table) Before(n int8) int {
	constrain.Requires(func() bool { return t.Small(n-1) >= 0 })
	return 0
}

func BeforeAny(t *Table, n int8) int {
	if t == nil {
		return 0
	}
	return t.Before(n) // want `cannot prove Before's precondition`
}

func BeforeBig(t *Table, n int8) int {
	if t == nil || n < -100 {
		return 0
	}
	return t.Before(n)
}
