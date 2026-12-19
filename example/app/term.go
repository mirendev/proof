package app

import (
	"example/lib"

	"miren.dev/proof/constrain"
)

func SumAll(xs []int) int {
	constrain.Terminates()
	// Flagged: Count has no Terminates contract, and Terminates isn't
	// inferred, so SumAll can't rely on it.
	return lib.Sum(xs) + lib.Count(xs)
}
