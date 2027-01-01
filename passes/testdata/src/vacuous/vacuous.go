// Package vacuous has contracts that can never hold, which would make every
// check that relies on them prove nothing, and near misses that can hold.
package vacuous

import "miren.dev/proof/constrain"

func Impossible(xs []int, i int) int {
	constrain.Requires(func() bool { return i < 0 && i > 5 }) // want `precondition i < 0 && i > 5 can never hold, so no caller can call Impossible`
	constrain.NoPanic()
	return xs[i] / i
}

func NegativeLen(xs []int) int {
	constrain.Requires(func() bool { return len(xs) < 0 }) // want `precondition len\(xs\) < 0 can never hold`
	constrain.NoPanic()
	return xs[3]
}

// The second precondition contradicts the first, so it carries the finding.
func Together(xs []int, i int) int {
	constrain.Requires(func() bool { return i < len(xs) })
	constrain.Requires(func() bool { return len(xs) <= i }) // want `precondition len\(xs\) <= i can never hold together with the preconditions before it`
	constrain.NoPanic()
	return xs[i]
}

// A remainder can contradict a length.
func Remainder(b []byte) byte {
	constrain.Requires(func() bool { return len(b)%32 == 0 && len(b) == 5 }) // want `can never hold`
	constrain.NoPanic()
	return b[4]
}

// One case of a disjunction is enough.
func EitherSide(xs []int, i int) int {
	constrain.Requires(func() bool { return len(xs) < 0 || (0 <= i && i < len(xs)) })
	constrain.NoPanic()
	return xs[i]
}

// A narrow precondition can still hold.
func Exactly(xs []int, i int) int {
	constrain.Requires(func() bool { return i == 3 && len(xs) == 4 })
	constrain.NoPanic()
	return xs[i]
}

func HiddenIndex(xs []int) int {
	constrain.NoPanic()
	constrain.Assume(func() bool { return len(xs) < 0 }) // want `Assume len\(xs\) < 0 contradicts what holds here, so nothing after it is checked`
	return xs[3]
}

func AgainstBranch(xs []int) int {
	constrain.NoPanic()
	if len(xs) > 4 {
		n := len(xs)
		constrain.Assume(func() bool { return n < 2 }) // want `Assume n < 2 contradicts`
		return xs[3]
	}
	return 0
}

// An Assume that adds a fact, or restates one, is fine.
func Adds(xs []int, i int) int {
	constrain.NoPanic()
	constrain.Assume(func() bool { return 0 <= i && i < len(xs) })
	constrain.Assume(func() bool { return i < len(xs) })
	return xs[i]
}

// Code that can't run is often defensive, so an Assume in it isn't reported.
func DeadBranch(xs []int) int {
	constrain.NoPanic()
	if len(xs) > 10 && len(xs) < 5 {
		n := len(xs)
		constrain.Assume(func() bool { return n < 0 })
		return xs[20]
	}
	return 0
}

// Each pass of a loop keeps i < len(xs), and the Assume adds only that.
func InLoop(xs []int) int {
	constrain.NoPanic()
	s := 0
	for i := 0; i < len(xs); i++ {
		j := i
		constrain.Assume(func() bool { return j < len(xs) })
		s += xs[j]
	}
	return s
}

// Nothing checks a Trusted function's Ensures, so a caller that relies on
// impossible ones is told.
func Negative(n uint) uint {
	constrain.Trusted("test")
	constrain.Ensures(func(r uint) bool { return r < 0 })
	return n
}

func Between(n int) int {
	constrain.Trusted("test")
	constrain.Requires(func() bool { return n > 0 })
	constrain.Ensures(func(r int) bool { return r > n && r < n })
	return n
}

// Its Ensures can hold, and a branch that contradicts them is only dead.
func Bounded(n int) int {
	constrain.Trusted("test")
	constrain.Ensures(func(r int) bool { return r <= n })
	return n
}

// A Trusted Ensures that can hold is fine.
func Half(n int) int {
	constrain.Trusted("test")
	constrain.Requires(func() bool { return n >= 0 })
	constrain.Ensures(func(r int) bool { return 0 <= r && r <= n })
	return n / 2
}

func UseNegative(xs []int) int {
	constrain.NoPanic()
	return xs[Negative(3)] // want `Negative is Trusted, and its postconditions can never hold here`
}

func UseBetween(xs []int) int {
	constrain.NoPanic()
	if len(xs) > 0 {
		return xs[Between(len(xs))] // want `Between is Trusted, and its postconditions can never hold here`
	}
	return 0
}

func UseBounded(xs []int) int {
	constrain.NoPanic()
	if len(xs) > 5 && Bounded(len(xs)) > 7 {
		return 0
	}
	if r := Bounded(-1); r < 0 {
		return xs[0] // want `NoPanic: cannot prove the index is in range`
	}
	return 0
}

func UseHalf(xs []int) int {
	constrain.NoPanic()
	h := Half(len(xs))
	if h < len(xs) {
		return xs[h]
	}
	return 0
}

// A call in code that can't run isn't reported.
func DeadTrusted(xs []int) int {
	constrain.NoPanic()
	if len(xs) > 10 && len(xs) < 5 {
		return xs[Negative(1)]
	}
	return 0
}
