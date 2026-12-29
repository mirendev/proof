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
