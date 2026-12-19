package app

import (
	"example/lib"

	"miren.dev/proof/constrain"
)

func SumFirst(xs []int, n int) int {
	constrain.NoPanic()
	if n < 0 || n > len(xs) {
		return 0
	}
	p := lib.Prefix(xs, n)
	s := 0
	for i := 0; i < n; i++ {
		s += lib.At(p, i) // proved from Prefix's Ensures: len(p) == n
	}
	// Flagged: n may equal len(xs), one past the end.
	return s + lib.At(xs, n)
}
