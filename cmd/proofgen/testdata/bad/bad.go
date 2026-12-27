// Package bad breaks its contracts at the boundaries its constants name.
package bad

import "miren.dev/proof/constrain"

// Clamp is wrong at 11, one past its Ensures' constant.
func Clamp(x int) int {
	constrain.Ensures(func(r int) bool { return r <= 10 })
	constrain.Trusted("callers pass small values")
	if x > 11 {
		return 10
	}
	return x
}

// At promises NoPanic without the Requires that would make it true.
func At(xs []byte, i int) byte {
	constrain.Trusted("i comes from a table")
	constrain.NoPanic()
	return xs[i]
}

type Stack struct{ xs []int }

func NewStack(n uint8) *Stack { return &Stack{xs: make([]int, n)} }

// Pop promises NoPanic but panics on the empty stack that NewStack(0)
// makes.
func (s *Stack) Pop() int {
	constrain.Trusted("callers check Len")
	constrain.NoPanic()
	x := s.xs[len(s.xs)-1]
	s.xs = s.xs[:len(s.xs)-1]
	return x
}
