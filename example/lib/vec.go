package lib

import "miren.dev/proof/constrain"

// At reads xs[i] without a bounds check failure; callers prove i is in range.
func At(xs []int, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	constrain.NoPanic()
	return xs[i]
}

// Prefix returns the first n elements.
func Prefix(xs []int, n int) []int {
	constrain.Requires(func() bool { return 0 <= n && n <= len(xs) })
	constrain.Ensures(func(r []int) bool { return len(r) == n })
	constrain.NoPanic()
	return xs[:n]
}
