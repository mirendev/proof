package a

import (
	"slices"
	"strings"

	"b"

	"miren.dev/proof/constrain"
)

type Reader interface{ Read() int }

func Calls(c chan int, r Reader) {
	constrain.NoBlock()
	b.Quiet()
	_ = b.Id(3)
	_ = strings.ToUpper("x")
	b.Loud(c)    // want `NoBlock: calls b.Loud, which does not promise NoBlock`
	_ = r.Read() // want `NoBlock: calls \(a.Reader\).Read through an interface, which does not promise NoBlock`
	go b.Loud(c)
	func() {
		c <- 1 // want `NoBlock: channel send may block`
	}()
}

func Channels(c chan int) {
	constrain.NoBlock()
	select {
	case v := <-c:
		_ = v
	default:
	}
	<-c      // want `channel receive may block`
	select { // a select with one case is a plain receive
	case <-c: // want `channel receive may block`
	}
	select { // want `select without default may block`
	case <-c:
	case c <- 1:
	}
}

func Panics(x any) int {
	constrain.NoPanic()
	if n, ok := x.(int); ok {
		return n
	}
	_ = x.(string) // want `type assertion without ok may panic`
	panic("no")    // want `explicit panic`
}

func Allocs(xs []int, i int, s string) any {
	constrain.Requires(func() bool { return i < len(xs) })
	constrain.NoAlloc()
	_ = xs[i]
	_ = make([]int, i) // want `may allocate`
	xs = append(xs, 1) // want `append may allocate`
	_ = s + "x"        // want `string concatenation allocates`
	return i           // want `may allocate`
}

func Escape(c chan int) {
	constrain.Trusted("reviewed: the send never waits because c is buffered")
	constrain.NoBlock()
	c <- 1
}

type box struct{ n int }

var shared box

func Writes(p *box, m map[int]int, xs []int, c chan int) int {
	constrain.NoWrite()
	local := box{}
	local.n = 1
	q := &box{}
	q.n = 2
	fresh := map[int]int{}
	fresh[1] = 1
	var arr [2]int
	arr[1] = 3
	p.n = 1            // want `NoWrite: store to memory that may exist`
	shared.n = 2       // want `NoWrite: store to memory that may exist`
	m[1] = 2           // want `NoWrite: write to a map`
	xs[0] = 1          // want `NoWrite: store to memory that may exist`
	xs = append(xs, 1) // want `NoWrite: append may write`
	<-c                // want `NoWrite: channel receive may block and synchronizes`
	func() {
		local.n = 3
	}()
	b.Loud(c)   // want `NoWrite: calls b.Loud, which does not promise NoWrite`
	_ = b.Id(1) // its body writes nothing, so it is inferred NoWrite
	return q.n + arr[0] + local.n
}

func Search(s string, xs []int) int {
	constrain.NoPanic()
	constrain.NoWrite()
	n := strings.LastIndex(s, "/")
	if strings.HasPrefix(s, "a") {
		n++
	}
	_ = strings.Repeat(s, n)       // want `NoPanic\|NoWrite: calls strings.Repeat, which does not promise NoPanic\|NoWrite`
	return n + slices.Index(xs, 1) // want `calls slices.Index, which does not promise NoPanic$`
}

// Comparing or hashing an interface panics when its dynamic type isn't
// comparable, except against nil or a value of a comparable type.
func Compares(x, y any, err error, m map[any]int) bool {
	constrain.NoPanic()
	_ = m[x] // want `NoPanic: a map key whose dynamic type isn't comparable panics`
	_ = m[1]
	return x == y || // want `NoPanic: comparing values whose dynamic type isn't comparable panics`
		err == nil || x == "s"
}

// A NoPanic inferred for a non-nil receiver doesn't hold through an
// interface, which may hold a nil pointer.
type Getter interface{ Get() int }

func _() {
	var g Getter
	constrain.Method(g.Get, constrain.NoPanic)
}

type cell struct{ v int }

func (c *cell) Get() int { return c.v }

func UseGetter(c *cell) Getter {
	return c // want `NoPanic: converts \*a.cell to a.Getter, but \(\*a.cell\).Get does not promise NoPanic`
}
