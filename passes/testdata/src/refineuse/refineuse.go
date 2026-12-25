package refineuse

import (
	"refine"

	"miren.dev/proof/constrain"
)

// A refinement reaches importers as a fact on the type.
func Use(i refine.Index) int {
	constrain.NoPanic()
	var a [4096]int
	return a[i]
}

func Make(n int) refine.Index {
	return refine.Index(n) // want `cannot prove this Index meets its refinement 0 <= i && i < 4096`
}
