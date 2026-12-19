package lib

import "miren.dev/proof/constrain"

type Ring struct {
	buf  []int
	head int
}

func (r *Ring) Len() int {
	constrain.Requires(func() bool { return r != nil })
	constrain.Ensures(func(n int) bool { return n == len(r.buf) })
	constrain.NoPanic()
	constrain.NoWrite()
	return len(r.buf)
}

func (r *Ring) Peek(i int) int {
	constrain.Requires(func() bool { return r != nil && 0 <= i && i < len(r.buf) })
	constrain.NoPanic()
	constrain.NoWrite()
	return r.buf[i]
}

func (r *Ring) Push(x int) {
	constrain.Requires(func() bool { return r != nil })
	constrain.Ensures(func() bool { return len(r.buf) > 0 })
	r.buf = append(r.buf, x)
}
