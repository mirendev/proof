package ownerdep

import "miren.dev/proof/constrain"

type Pool struct{ free [][]byte }

func (p *Pool) Get() []byte {
	if n := len(p.free); n > 0 {
		b := p.free[n-1]
		p.free = p.free[:n-1]
		return b
	}
	return make([]byte, 0, 64)
}

func (p *Pool) Put(b []byte) {
	constrain.Takes(b)
	p.free = append(p.free, b[:0])
}

type Reader struct {
	buf []byte
	n   int
}

func (r *Reader) Next() bool {
	r.n++
	return r.n < 3
}

func (r *Reader) Bytes() []byte {
	constrain.Borrowed()
	return r.buf
}

func (r *Reader) Len() int {
	return len(r.buf)
}
