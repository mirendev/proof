// Package inf has no contracts except where a case needs one; effects.Infer
// infers what each body keeps.
package inf

import (
	"sort"

	"b"
	"miren.dev/proof/constrain"
)

var (
	ch   chan int
	g    int
	keep func()
)

func Pure(n int) int { return n + 1 } // want Pure:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func Writes(n int) { g = n } // want Writes:`^inferred\(NoBlock\|NoAlloc\)$`

// Callers come before their callees, so one pass in source order would get
// these wrong.
func CallsSender(n int) int { // want CallsSender:`^inferred\(NoAlloc\)$`
	send(n)
	return Pure(n)
}

func send(n int) { ch <- n } // want send:`^inferred\(NoAlloc\)$`

func CallsPure(n int) int { return Pure(n) + b.Id(n) } // want CallsPure:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func Allocates(xs []int) []int { return append(xs, 1) } // want Allocates:`^inferred\(NoBlock\)$`

// A cycle keeps an effect only when nothing in it breaks the effect.
func even(n int) bool { // want even:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`
	if n == 0 {
		return true
	}
	return odd(n - 1)
}

func odd(n int) bool { // want odd:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`
	if n == 0 {
		return false
	}
	return even(n - 1)
}

func ping(n int) { // want ping:`^inferred\(NoAlloc\)$`
	if n > 0 {
		pong(n - 1)
	}
}

func pong(n int) { // want pong:`^inferred\(NoAlloc\)$`
	ch <- n
	ping(n)
}

func InClosure() { // want InClosure:`^inferred\(NoAlloc\)$`
	func() { ch <- 1 }()
}

type Shape interface{ Area() int }

// A call through an interface could reach anything, so nothing is inferred.
func Through(s Shape) int { return s.Area() }

type Box struct{ n int }

func (x Box) Get() int { return x.n } // want Get:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func First[T any](xs []T, d T) T { // want First:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`
	if len(xs) == 0 {
		return d
	}
	return xs[0]
}

// A Trusted function's contract is what callers get.
func Trusted() int {
	constrain.Trusted("reviewed")
	return 1
}

// Scoped: a callback that is only called, or passed on to a Scoped
// parameter, is kept Scoped.
func Calls(f func()) { // want Calls:`^inferred\( func0=Scoped\)$`
	f()
	defer f()
}

func Sorts(xs []int, less func(i, j int) bool) { // want Sorts:`^inferred\( func1=Scoped\)$`
	sort.Slice(xs, less)
}

func Forwards(f func()) { // want Forwards:`^inferred\( func0=Scoped\)$`
	Calls(f)
}

// Passing f to a function, defined later, that keeps it loses Scoped.
func ForwardsToKeeper(f func()) { // want ForwardsToKeeper:`^inferred\(NoBlock\|NoAlloc\)$`
	keeper(f)
}

func keeper(f func()) { keep = f } // want keeper:`^inferred\(NoBlock\|NoAlloc\)$`

// Capturing f allocates a closure, which runs only when the caller calls
// it; the closure calls f through a captured variable, so its result gets
// nothing.
func Captures(f func()) func() { // want Captures:`^inferred\(NoBlock\|NoWrite\)$`
	return func() { f() }
}

func Starts(f func()) { // want Starts:`^inferred\(NoBlock\)$`
	go f()
}

// A function declared without a body is in assembly or linked from
// elsewhere, so nothing is inferred for it or for its callers.
func asm(n int) int

func CallsAsm(n int) int { return asm(n) }

// A closure that is only returned doesn't run in the function that makes
// it, so keysOf keeps NoBlock and NoWrite. Calling its result keeps
// NoBlock, NoAlloc and NoWrite apart from yield, which it calls only during
// the call.
func keysOf(m map[string]int) func(func(string) bool) { // want keysOf:`^inferred\(NoBlock\|NoWrite res0=NoBlock\|NoAlloc\|NoWrite\(func0=Scoped\)\)$`
	return func(yield func(string) bool) {
		for k := range m {
			if !yield(k) {
				return
			}
		}
	}
}

// Every return must give a closure whose call keeps the effect.
func either(b bool) func() { // want either:`^inferred\(NoBlock\|NoAlloc\|NoWrite res0=NoAlloc\)$`
	if b {
		return func() { g++ }
	}
	return func() { ch <- 1 }
}

// A result that isn't always a closure of this function gets nothing.
func passThrough(f func()) func() { return f } // want passThrough:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

// A closure that the function also calls runs in it.
func callsAndReturns() func() { // want callsAndReturns:`^inferred\(NoAlloc res0=NoAlloc\)$`
	f := func() { ch <- 1 }
	f()
	return f
}

// Ranging over a local iterator from this package uses its result fact.
func SumKeys(m map[string]int) int { // want SumKeys:`^inferred\(NoBlock\|NoWrite\)$`
	n := 0
	for k := range keysOf(m) {
		n += len(k)
	}
	return n
}

// What the loop body does counts: this one writes a global.
func WriteKeys(m map[string]int) { // want WriteKeys:`^inferred\(NoBlock\)$`
	for k := range keysOf(m) {
		g = len(k)
	}
}
