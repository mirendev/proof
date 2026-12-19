package cb

import (
	"b"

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

func loud(int) {}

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
