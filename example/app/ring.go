package app

import (
	"example/lib"

	"miren.dev/proof/constrain"
)

func Total(r *lib.Ring) int {
	constrain.Requires(func() bool { return r != nil })
	constrain.NoPanic()
	s := 0
	for i := 0; i < r.Len(); i++ {
		s += r.Peek(i) // proved: Len and Peek are NoWrite, so len(r.buf) is unchanged
	}
	r.Push(7)
	s += r.Peek(0) // proved from Push's Ensures: len(r.buf) > 0
	// Flagged: Push only ensures one element, so index 1 may be out of range.
	return s + r.Peek(1)
}
