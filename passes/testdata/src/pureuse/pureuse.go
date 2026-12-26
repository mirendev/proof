package pureuse

import (
	"pure"

	"miren.dev/proof/constrain"
)

// Another package can't see Ring's buf, but can prove against Len.
func Sum(r *pure.Ring) int {
	constrain.NoPanic()
	if r == nil {
		return 0
	}
	s := 0
	for i := range r.Len() {
		s += r.Peek(i)
	}
	return s
}

func Last(r *pure.Ring) int {
	if r == nil || r.Len() == 0 {
		return 0
	}
	return r.Peek(r.Len() - 1)
}

func PastEnd(r *pure.Ring) int {
	if r == nil {
		return 0
	}
	return r.Peek(r.Len()) // want `cannot prove Peek's precondition`
}
