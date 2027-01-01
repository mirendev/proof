// Package unneeded has preconditions that no check in their function needs,
// which -unneeded reports, and preconditions that each kind of check needs.
package unneeded

import "miren.dev/proof/constrain"

// Each precondition carries half of the index check.
func At(xs []int, i int) int {
	constrain.Requires(func() bool { return 0 <= i })
	constrain.Requires(func() bool { return i < len(xs) })
	constrain.NoPanic()
	return xs[i]
}

// The guard does the precondition's work.
func Guarded(xs []int, i int) int {
	constrain.Requires(func() bool { return i < len(xs) }) // want `no check in Guarded needs precondition i < len\(xs\), yet every caller must meet it`
	constrain.NoPanic()
	if 0 <= i && i < len(xs) {
		return xs[i]
	}
	return 0
}

// Nothing in the body is checked.
func Name(n int) string {
	constrain.Requires(func() bool { return n >= 0 }) // want `no check in Name needs precondition n >= 0`
	return "x"
}

func Pos(n int) int {
	constrain.Requires(func() bool { return n > 0 })
	constrain.Ensures(func(r int) bool { return r > 0 })
	return n
}

// A callee's precondition needs it.
func Call(xs []int, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	return At(xs, i)
}

func Inc(i int) int {
	constrain.Requires(func() bool { return i < 100 })
	constrain.NoOverflow()
	return i + 1
}

// get promises nothing, but NoPanic is inferred for it only with its
// precondition, and Last relies on that.
func get(xs []int, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	return xs[i]
}

func Last(xs []int) int {
	constrain.NoPanic()
	if len(xs) == 0 {
		return 0
	}
	return get(xs, len(xs)-1)
}

// pick's inferred postcondition r < n holds only with its precondition, and
// Use relies on it.
func pick(i, n int) int {
	constrain.Requires(func() bool { return 0 <= i && i < n })
	return i
}

func Use(xs []int) int {
	constrain.NoPanic()
	if len(xs) > 2 {
		return xs[pick(1, len(xs))]
	}
	return 0
}
