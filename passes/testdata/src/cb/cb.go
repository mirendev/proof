package cb

import (
	"b"
	"iter"
	"maps"
	"slices"
	"sort"
	"time"

	"miren.dev/proof/constrain"
)

func Each(xs []int, f func(int)) {
	constrain.Func(f, constrain.NoBlock)
	constrain.NoBlock()
	for _, x := range xs {
		f(x)
	}
}

func Map[T any](xs []T, f func(T)) {
	constrain.Func(f, constrain.NoBlock)
	constrain.NoBlock()
	for _, x := range xs {
		f(x)
	}
}

func Other(f, g func()) {
	constrain.Func(f, constrain.NoBlock)
	constrain.NoBlock()
	f()
	g() // want `NoBlock: dynamic call through func\(\)`
}

func Weak(f func()) {
	constrain.Func(f, constrain.NoPanic)
	constrain.NoBlock()
	f() // want `NoBlock: calls a func parameter whose Func contract does not promise NoBlock`
}

func Reassigned(f, g func()) {
	constrain.Func(f, constrain.NoBlock)
	constrain.NoBlock()
	if g != nil {
		f = g
	}
	f() // want `NoBlock: dynamic call`
}

func Nested(f func()) {
	constrain.Func(f, constrain.NoBlock)
	constrain.NoBlock()
	func() {
		f() // want `NoBlock: dynamic call`
	}()
}

func quiet(int) { constrain.NoBlock() }

var loudc chan int

func loud(n int) { loudc <- n }

type T struct{ c chan int }

func (t T) Quiet(int) { constrain.NoBlock() }

func (t T) Send(n int) { t.c <- n }

func Callers(xs []int, c chan int, t T, h func(int), q func()) {
	Each(xs, quiet)
	Each(xs, loud) // want `NoBlock: passes cb.loud for f, which does not promise NoBlock`
	Each(xs, func(int) {})
	Each(xs, func(n int) {
		c <- n // want `NoBlock: channel send may block`
	})
	Each(xs, t.Quiet)
	Each(xs, t.Send) // want `passes \(cb.T\).Send for f, which does not promise NoBlock`
	Each(xs, nil)    // want `NoBlock: passes nil for f, which is called`
	Each(xs, h)      // want `can't show that the function passed for f promises NoBlock`
	Map(xs, quiet)
	Map(xs, loud) // want `passes cb.loud for f`
	b.Apply(func() {})
	b.Apply(q)        // want `can't show that the function passed for f promises NoBlock`
	go Each(xs, loud) // want `passes cb.loud for f`
	g := Each
	g(xs, loud) // want `passes cb.loud for f`
	sink = Each // want `cb.Each has Func contracts, so it can only be called directly`
}

func Forward(xs []int, f func(int)) {
	constrain.Func(f, constrain.NoBlock)
	Each(xs, f)
}

func ForwardWeak(xs []int, f func(int)) {
	constrain.Func(f, constrain.NoPanic)
	Each(xs, f) // want `can't show that the function passed for f promises NoBlock`
}

type Iter interface{ Each([]int, func(int)) }

type It struct{}

func (It) Each(xs []int, f func(int)) {
	constrain.Func(f, constrain.NoBlock)
}

var sink func([]int, func(int))

func useIter(Iter) {}

func Side() {
	useIter(It{})    // want `\(cb.It\).Each has Func contracts, so it can't be called through cb.Iter`
	sink = It{}.Each // want `\(cb.It\).Each has Func contracts, so it can only be called directly`
}

type Check func(string) bool

var saved func()

func Scoped(f func(), g Check) {
	constrain.Func(f, constrain.Scoped)
	constrain.Func(g, constrain.Scoped)
	f()
	defer f()
	PassOn(f)
	_ = PassCheck(Check(g))
}

func PassOn(f func()) {
	constrain.Func(f, constrain.Scoped)
	f()
}

func PassCheck(g Check) bool {
	constrain.Func(g, constrain.Scoped)
	return g("x")
}

func Keeps(f func()) {
	constrain.Func(f, constrain.Scoped)
	saved = f // want `constrain.Scoped: may keep f past the call`
}

func Captures(f func()) func() {
	constrain.Func(f, constrain.Scoped)
	return func() { f() } // want `constrain.Scoped: may keep f`
}

func Starts(f func()) {
	constrain.Func(f, constrain.Scoped)
	go f() // want `constrain.Scoped: may keep f`
}

func Leaks(f func()) {
	constrain.Func(f, constrain.Scoped)
	Store(f) // want `constrain.Scoped: may keep f`
}

func Store(f func()) { saved = f }

// Checking an optional callback for nil keeps nothing; keeping it after the
// check still counts.
func Optional(progress func(string), g Check) {
	constrain.Func(progress, constrain.Scoped)
	constrain.Func(g, constrain.Scoped)
	if progress != nil {
		progress("done")
	}
	if g == nil {
		return
	}
	_ = g("x")
}

func OptionalKeeps(f func()) {
	constrain.Func(f, constrain.Scoped)
	if f != nil {
		saved = f // want `constrain.Scoped: may keep f past the call`
	}
}

// The new value is a different function, so f itself is never kept.
func Reassigns(f func()) {
	constrain.Func(f, constrain.Scoped)
	f = func() {}
	f()
}

func Aliases(f func()) {
	constrain.Func(f, constrain.Scoped)
	g := f
	saved = g // want `constrain.Scoped: may keep f`
}

func UsesScoped() {
	n := 0
	Scoped(func() { n++ }, func(string) bool { return true })
	Scoped(nil, nil)
}

func SortBy(xs []int, less func(i, j int) bool) {
	constrain.Func(less, constrain.Scoped)
	sort.Slice(xs, less)
}

func SortLater(xs []int, less func(i, j int) bool) {
	constrain.Func(less, constrain.Scoped)
	time.AfterFunc(time.Second, func() { // want `constrain.Scoped: may keep less`
		sort.Slice(xs, less)
	})
}

// An iterator from maps or slices keeps NoBlock and NoWrite; the loop body
// is a closure of this function, checked with it.
func RangeQuiet(m map[string]int) int {
	constrain.NoBlock()
	constrain.NoWrite()
	n := 0
	for _, v := range maps.All(m) {
		n += v
	}
	return n
}

func RangeLoud(xs []int) {
	constrain.NoBlock()
	for x := range slices.Values(xs) {
		loudc <- x // want `NoBlock: channel send may block`
	}
}

func keysOf(m map[string]int) func(func(string) bool) {
	return func(yield func(string) bool) {
		for k := range m {
			if !yield(k) {
				return
			}
		}
	}
}

func RangeUnknown(m map[string]int) {
	constrain.NoBlock()
	// keysOf's result is a closure that only reads m and calls yield, so
	// inference describes it like an iterator in the table.
	for range keysOf(m) {
	}
}

// An iterator passed in could do anything.
func RangeParam(seq iter.Seq[int]) {
	constrain.NoBlock()
	for range seq { // want `NoBlock: dynamic call through iter.Seq\[int\]`
	}
}

func PassedYield(xs []int, yield func(int) bool) {
	constrain.NoBlock()
	slices.Values(xs)(yield) // want `NoBlock: can't show that the function passed to the iterator from slices.Values promises NoBlock`
}
