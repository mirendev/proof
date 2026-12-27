// Package bad breaks its contracts at the boundaries its constants name.
package bad

import (
	"errors"
	"fmt"
	"io"

	"miren.dev/proof/constrain"
)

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

type Queue struct{ xs []int }

func NewQueue() *Queue { return &Queue{} }

func (q *Queue) Push(x int) { q.xs = append(q.xs, x) }

// Second reads xs[1] when the queue holds one element, which only a Push
// before it reaches: a fresh Queue breaks its Requires.
func (q *Queue) Second() int {
	constrain.Requires(func() bool { return len(q.xs) > 0 })
	constrain.Trusted("callers push twice")
	constrain.NoPanic()
	return q.xs[1]
}

// Small breaks its Ensures after three pushes.
func (q *Queue) Small() int {
	constrain.Ensures(func(n int) bool { return n < 3 })
	constrain.Trusted("callers push at most twice")
	return len(q.xs)
}

var (
	ErrMissing = errors.New("missing")
	ErrOther   = errors.New("other")
)

type sliceError []string

func (e sliceError) Error() string { return "slice error" }

// WrongSentinel returns an unlisted sentinel.
func WrongSentinel(x int) (int, error) {
	constrain.Fails(ErrMissing)
	constrain.Trusted("reviewed")
	if x == 0 {
		return 0, ErrOther
	}
	return x, nil
}

// JoinedLeak wraps an errors.Join that mixes a listed and an unlisted error.
func JoinedLeak(x int) error {
	constrain.Fails(ErrMissing)
	constrain.Trusted("reviewed")
	return fmt.Errorf("outer: %w", errors.Join(ErrMissing, ErrOther))
}

// UncomparableErr returns an uncomparable error type when only a sentinel is listed.
func UncomparableErr(x int) error {
	constrain.Fails(ErrMissing)
	constrain.Trusted("reviewed")
	return sliceError{"bad"}
}

// BreaksEmptyFails promises Fails() but returns io.EOF.
func BreaksEmptyFails(x int) error {
	constrain.Fails()
	constrain.Trusted("reviewed")
	if x == 0 {
		return io.EOF
	}
	return nil
}

type TagError struct{ Tag string }

func (e TagError) Error() string { return e.Tag }

// WrongPtr lists TagError{} by value but returns *TagError.
func WrongPtr(x int) error {
	constrain.Fails(TagError{})
	constrain.Trusted("reviewed")
	return &TagError{Tag: "ptr"}
}
