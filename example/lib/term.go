package lib

import "miren.dev/proof/constrain"

// Sum terminates: its loop's index counts up to len(xs).
func Sum(xs []int) int {
	constrain.Terminates()
	s := 0
	for _, x := range xs {
		s += x
	}
	return s
}

// Count has no contract.
func Count(xs []int) int { return len(xs) }
