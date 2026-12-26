package lib

import "miren.dev/proof/constrain"

type Ring struct {
	buf  []int
	head int
}

// Len is pure, so contracts can use it in place of the unexported buf.
func (r *Ring) Len() int {
	constrain.Requires(func() bool { return r != nil })
	constrain.Ensures(func(n int) bool { return n == len(r.buf) })
	constrain.NoPanic()
	constrain.NoWrite()
	constrain.Terminates()
	return len(r.buf)
}

func (r *Ring) Peek(i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < r.Len() })
	constrain.NoPanic()
	constrain.NoWrite()
	return r.buf[i]
}

func (r *Ring) Push(x int) {
	constrain.Requires(func() bool { return r != nil })
	constrain.Ensures(func() bool { return r.Len() > 0 })
	r.buf = append(r.buf, x)
}
