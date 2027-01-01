package a

import (
	"bytes"
	"maps"
	"path"
	"path/filepath"
	"slices"
	"strings"
	"unicode"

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

func Search(s string, xs []any) int {
	constrain.NoPanic()
	constrain.NoWrite()
	n := strings.LastIndex(s, "/")
	if strings.HasPrefix(s, "a") {
		n++
	}
	_ = strings.Repeat(s, n)       // want `NoPanic\|NoWrite: calls strings.Repeat, which does not promise NoPanic\|NoWrite`
	return n + slices.Index(xs, 1) // want `NoPanic: slices.Index compares elements with ==`
}

type kv struct {
	k string
	n int
}

type hasAny struct {
	x any
}

func ComparableGenerics(ss []string, s string, kvs []kv, item kv, ms map[string]int, anys []any, bads []hasAny, bad hasAny, mv map[string]any, mk map[any]int, x, y any) bool {
	constrain.NoPanic()
	ok := slices.Contains(ss, s) &&
		slices.Equal(ss, ss) &&
		slices.Contains(kvs, item) &&
		maps.Equal(ms, ms) &&
		b.Eq(s, "x")
	_ = slices.Contains(anys, x)   // want `NoPanic: slices.Contains compares elements with ==`
	_ = slices.Contains(bads, bad) // want `NoPanic: slices.Contains compares elements with ==`
	_ = slices.Equal(anys, anys)   // want `NoPanic: slices.Equal compares elements with ==`
	_ = maps.Equal(mv, mv)         // want `NoPanic: maps.Equal compares elements with ==`
	_ = maps.Equal(mk, mk)         // keys were hashed going into the map
	_ = b.Eq(x, y)                 // want `NoPanic: calls b.Eq, which does not promise NoPanic`
	_ = b.Eq(bad, bad)             // want `NoPanic: calls b.Eq, which does not promise NoPanic`
	return ok
}

// A contract can't say that T must hold no interface, so a declared NoPanic
// doesn't keep == on T.
func DeclaredEq[T comparable](x, y T) bool {
	constrain.NoPanic()
	return x == y // want `NoPanic: comparing values whose dynamic type isn't comparable panics`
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

// Path, rune and byte search helpers only read their arguments. path.Clean
// builds a new string when the path isn't clean already.
func Scans(p string, data []byte, r rune) int {
	constrain.NoBlock()
	constrain.NoPanic()
	constrain.NoWrite()
	constrain.Terminates()
	constrain.NoAlloc()
	n := len(path.Ext(p)) + len(filepath.Ext(p))
	n += bytes.IndexRune(data, r) + bytes.IndexAny(data, "\r\n") + bytes.LastIndexAny(data, "/.")
	if bytes.ContainsAny(data, "ab") || bytes.ContainsRune(data, r) {
		n++
	}
	return n + int(unicode.ToLower(r)+unicode.ToUpper(r)+unicode.ToTitle(r))
}

func Cleans(p string) string {
	constrain.NoPanic()
	constrain.Terminates()
	constrain.NoAlloc()
	return path.Clean(p) // want `NoAlloc: calls path.Clean, which does not promise NoAlloc`
}
