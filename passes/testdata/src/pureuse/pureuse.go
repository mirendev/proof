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

func Rows(t *pure.Table, k string, i int) int {
	if t == nil || i < 0 || i >= t.Row(k) {
		return 0
	}
	return t.At(k, i) + t.At(k, i+1) // want `cannot prove At's precondition`
}

func Bytes(t *pure.Table) int {
	if t == nil || t.Row("n") < 3 {
		return 0
	}
	return t.At("n", 2)
}

func Next(t *pure.Table, i int) int {
	if t == nil || i < 0 || i >= t.Row("n") || i+1 >= t.Row("n") {
		return 0
	}
	return t.At("n", i+1) + t.At("n", i+2) // want `cannot prove At's precondition`
}
