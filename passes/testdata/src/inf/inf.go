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

// Capturing f allocates a closure that may call it later, so nothing is
// inferred.
func Captures(f func()) func() {
	return func() { f() }
}

func Starts(f func()) { // want Starts:`^inferred\(NoBlock\)$`
	go f()
}

// A function declared without a body is in assembly or linked from
// elsewhere, so nothing is inferred for it or for its callers.
func asm(n int) int

func CallsAsm(n int) int { return asm(n) }
