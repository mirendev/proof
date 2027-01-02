// Package impure declares a package-level default constrain.Needs(constrain.Fs).
package impure

import "miren.dev/proof/constrain"

func _() { constrain.Needs(constrain.Fs) }

func Inherit(x int) int {
	constrain.Ensures(func(r int) bool { return r >= 0 })
	return x
}

func Override(x int) int {
	constrain.Needs(constrain.Clock)
	constrain.Ensures(func(r int) bool { return r >= 0 })
	return x
}

func Pure(x int) int {
	constrain.Needs()
	constrain.Ensures(func(r int) bool { return r <= 10 })
	return min(x, 10)
}

type Handle struct{ n int }

func NewHandle(n int) *Handle { return &Handle{n: n} }

func (h *Handle) Value() int {
	constrain.Needs()
	constrain.Ensures(func(r int) bool { return r >= 0 })
	return h.n
}

type Mem struct{ n int }

func NewMem() *Mem   { constrain.Needs(); return &Mem{} }
func (m *Mem) Sync() { m.n = -1 } // inherits Fs; must be omitted from call script
func (m *Mem) Inc()  { constrain.Needs(); m.n++ }
func (m *Mem) Get() int {
	constrain.Needs()
	constrain.Ensures(func(r int) bool { return r >= 0 })
	return m.n
}
