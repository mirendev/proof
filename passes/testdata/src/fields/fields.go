package fields

import (
	"b"

	"miren.dev/proof/constrain"
)

type Vec struct {
	xs []int
	n  int
}

func (v *Vec) At(i int) int {
	constrain.Requires(func() bool { return v != nil && 0 <= i && i < len(v.xs) })
	constrain.NoPanic()
	constrain.NoWrite()
	return v.xs[i]
}

func (v *Vec) Reset() { v.xs = nil }

// Get is At without NoWrite, and it writes v.n, so a caller forgets what it
// knew about fields.
func (v *Vec) Get(i int) int {
	constrain.Requires(func() bool { return v != nil && 0 <= i && i < len(v.xs) })
	v.n++
	return v.xs[i]
}

func ForgetAfterGet(v *Vec, i int) {
	if v != nil && i >= 0 && i < len(v.xs) {
		_ = v.Get(i)
		_ = v.Get(i) // want `cannot prove Get's precondition`
	}
}

// Peek doesn't promise NoWrite, but its body writes nothing, so it is
// inferred NoWrite and a caller keeps what it knew.
func (v *Vec) Peek(i int) int {
	constrain.Requires(func() bool { return v != nil && 0 <= i && i < len(v.xs) })
	return v.xs[i]
}

func KeepAfterPeek(v *Vec, i int) {
	if v != nil && i >= 0 && i < len(v.xs) {
		_ = v.Peek(i)
		_ = v.Peek(i)
	}
}

func Callers(v *Vec, w *Vec, c chan int, i int) {
	if v == nil || i < 0 || i >= len(v.xs) {
		return
	}
	_ = v.At(i)
	n := len(v.xs)
	_ = v.At(n - 1)
	_ = v.At(i)
	if w != nil {
		w.xs = nil  // w may be v
		_ = v.At(i) // want `cannot prove At's precondition`
	}
}

func AfterCall(v *Vec, i int) {
	if v != nil && i >= 0 && i < len(v.xs) {
		v.Reset()
		_ = v.At(i) // want `cannot prove At's precondition`
	}
}

func AfterReceive(v *Vec, c chan int, i int) {
	if v != nil && i >= 0 && i < len(v.xs) {
		<-c
		_ = v.At(i) // want `cannot prove At's precondition`
	}
}

func (v *Vec) Sum() int {
	constrain.Requires(func() bool { return v != nil })
	constrain.NoPanic()
	s := 0
	for i := 0; i < len(v.xs); i++ {
		s += v.xs[i]
	}
	return s
}

func (v *Vec) Zero() {
	constrain.Requires(func() bool { return v != nil })
	constrain.NoPanic()
	// Each store starts a new memory state, but the loop condition reads
	// v.xs again in each iteration.
	for i := 0; i < len(v.xs); i++ {
		v.xs[i] = 0
	}
}

func (v *Vec) Stale() {
	constrain.Requires(func() bool { return v != nil })
	constrain.NoPanic()
	n := len(v.xs)
	for i := 0; i < n; i++ {
		v.xs[i] = 0 // want `index is in range`
		v.Reset()
	}
}

func (v *Vec) Stored(t [4]int) int {
	constrain.Requires(func() bool { return v != nil })
	constrain.NoPanic()
	v.n = 3
	s := t[v.n]
	v.n = 4
	return s + t[v.n] // want `index is in range`
}

func (v Vec) First() int {
	constrain.Requires(func() bool { return len(v.xs) > 0 })
	constrain.NoPanic()
	return v.xs[0]
}

func (v *Vec) Push(x int) {
	constrain.Requires(func() bool { return v != nil })
	constrain.Ensures(func() bool { return len(v.xs) > 0 })
	v.xs = append(v.xs, x)
}

func (v *Vec) BadPush(x int) { // want `cannot prove postcondition len\(v.xs\) > 1`
	constrain.Requires(func() bool { return v != nil })
	constrain.Ensures(func() bool { return len(v.xs) > 1 })
	v.xs = append(v.xs, x)
}

func UsePush() int {
	constrain.NoPanic()
	v := &Vec{}
	v.Push(1)
	return v.xs[0] + v.First()
}

type Node struct {
	next *Node
	v    int
}

func Second(n *Node) int {
	constrain.Requires(func() bool { return n != nil && n.next != nil })
	constrain.NoPanic()
	return n.next.v
}

func Third(n *Node) int {
	constrain.Requires(func() bool { return n != nil && n.next != nil })
	constrain.NoPanic()
	return n.next.next.v // want `pointer to struct is not nil`
}

func UseNodes(n *Node) int {
	if n != nil && n.next != nil {
		return Second(n)
	}
	return Second(n) // want `cannot prove Second's precondition`
}

var table []int

func Global(i int, b bool) int {
	constrain.NoPanic()
	if b && i >= 0 && i < len(table) {
		return table[i]
	}
	if i >= 0 && i < len(table) {
		reload()
		return table[i] // want `index is in range`
	}
	return 0
}

func reload() { table = nil }

func Bytes(buf *b.Buf, i int) byte {
	if buf != nil && i >= 0 && i < 10 {
		return buf.Byte(i) // want `cannot prove Byte's precondition`
	}
	return 0
}

func TwoStores(xs []int) int {
	constrain.NoPanic()
	n := 0
	constrain.Assume(func() bool { return n >= 0 }) // want `assigned once`
	if n < len(xs) {
		n = len(xs)
		return xs[n] // want `index is in range`
	}
	return 0
}

type Peeker interface{ Peek() int }

func _() {
	var p Peeker
	constrain.Method(p.Peek, constrain.NoWrite)
}

func ThroughInterface(v *Vec, p Peeker, i int) int {
	if v == nil || i < 0 || i >= len(v.xs) {
		return 0
	}
	_ = p.Peek()
	return v.At(i)
}

func ThroughPlainInterface(v *Vec, r interface{ Read() int }, i int) int {
	if v == nil || i < 0 || i >= len(v.xs) {
		return 0
	}
	_ = r.Read()
	return v.At(i) // want `cannot prove At's precondition`
}

type Opts struct {
	n, m int
	name string
	in   struct{ lo, hi int }
}

// Each branch stores a field or checked it, so both hold where they meet.
func Defaults(o Opts) Opts {
	constrain.Ensures(func(r Opts) bool { return r.n > 0 && r.m >= 4 && len(r.name) > 0 })
	if o.n <= 0 {
		o.n = 10
	}
	if o.m < 4 {
		o.m = 4
	}
	if o.name == "" {
		o.name = "x"
	}
	return o
}

func DefaultsPtr(o *Opts) {
	constrain.Requires(func() bool { return o != nil })
	constrain.Ensures(func() bool { return o.n > 0 && o.in.hi >= 1 })
	if o.n <= 0 {
		o.n = 10
	}
	if o.in.hi < 1 {
		o.in.hi = 1
		o.in.lo = 0
	}
}

func WrongGuard(o Opts) Opts {
	constrain.Ensures(func(r Opts) bool { return r.n > 0 })
	if o.n < 0 {
		o.n = 10
	}
	return o // want `cannot prove postcondition r.n > 0`
}

func OneBranch(o *Opts, b bool) { // want `cannot prove postcondition o.n > 0`
	constrain.Requires(func() bool { return o != nil && o.n > 0 })
	constrain.Ensures(func() bool { return o.n > 0 })
	if b {
		o.n = 0
	}
}

// A store through another pointer may reach the field.
func OtherBase(o, p *Opts) { // want `cannot prove postcondition o.n > 0`
	constrain.Requires(func() bool { return o != nil && p != nil })
	constrain.Ensures(func() bool { return o.n > 0 })
	o.n = 10
	p.n = 0
}

// Storing a struct stores its fields, and storing a field changes the struct.
func Whole(o *Opts) { // want `cannot prove postcondition o.in.lo == 1`
	constrain.Requires(func() bool { return o != nil })
	constrain.Ensures(func() bool { return o.in.lo == 1 })
	o.in.lo = 1
	o.in = struct{ lo, hi int }{}
}

// A base that changes names another struct.
func Rebased(o, p *Opts) { // want `cannot prove postcondition o.n > 0`
	constrain.Requires(func() bool { return o != nil && p != nil })
	constrain.Ensures(func() bool { return o.n > 0 })
	q := o
	for range 2 {
		q.n = 1
		q.m = 0
		q = p
	}
}

func CallBetween(o *Opts) { // want `cannot prove postcondition o.n > 0`
	constrain.Requires(func() bool { return o != nil })
	constrain.Ensures(func() bool { return o.n > 0 })
	o.n = 1
	o.reset()
	o.m = 2
}

func (o *Opts) reset() { o.n = 0 }

func positive(x int) {
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Requires(func() bool { return x > 0 })
}

// Paths that meet in code that never runs don't hide that it never runs.
func DeadJoin(o *Opts, k int) {
	constrain.Requires(func() bool { return o != nil && k > 0 })
	if k <= 0 {
		if o.n == 0 {
			o.n = 1
		}
		positive(o.m)
	}
}

func LoopKeeps(o *Opts, k int) {
	constrain.Requires(func() bool { return o != nil })
	constrain.Ensures(func() bool { return o.n >= 1 })
	o.n = 1
	for i := 0; i < k; i++ {
		if o.n < 100 {
			o.n++
		}
		o.m = i
	}
}

func LoopBreaks(o *Opts, k int) { // want `cannot prove postcondition o.n >= 1`
	constrain.Requires(func() bool { return o != nil })
	constrain.Ensures(func() bool { return o.n >= 1 })
	o.n = 1
	for i := 0; i < k; i++ {
		o.n--
	}
}
