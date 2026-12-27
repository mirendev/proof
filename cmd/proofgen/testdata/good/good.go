// Package good keeps its contracts, so its generated tests pass.
package good

import (
	"errors"
	"math"
	"time"

	"miren.dev/proof/constrain"
)

type Slot int

func _() {
	constrain.Where(func(s Slot) bool { return 0 <= s && s < 64 })
}

func Prefix(xs []int, n int) []int {
	constrain.Requires(func() bool { return 0 <= n && n <= len(xs) })
	constrain.Ensures(func(r []int) bool { return len(r) == n })
	constrain.NoPanic()
	return xs[:n]
}

func Clamp(x int) int {
	constrain.Ensures(func(r int) bool { return r <= 10 })
	if x > 10 {
		return 10
	}
	return x
}

// Next relies on its parameter's Where, which the test meets.
func Next(s Slot) Slot {
	constrain.Ensures(func(r Slot) bool { return r != s })
	constrain.NoPanic()
	if s == 63 {
		return 0
	}
	return s + 1
}

func (s Slot) Double() int {
	constrain.Ensures(func(n int) bool { return 0 <= n && n < 128 })
	return int(s) * 2
}

// Head names one result and ignores the other.
func Head(s string) (byte, error) {
	constrain.Requires(func() bool { return len(s) > 0 })
	constrain.Ensures(func(_ byte, err error) bool { return err == nil })
	return s[0], nil
}

// Half panics on a short input without promising NoPanic, which the test
// allows.
func Half(b []byte, d time.Duration) time.Duration {
	constrain.Ensures(func(r time.Duration) bool { return r <= math.MaxInt64 })
	_ = b[1]
	return d / 2
}

type Box struct{ n int }

// Get can't be tested: proofgen can't build a *Box.
func (b *Box) Get() int {
	constrain.Ensures(func(n int) bool { return n == b.n })
	return b.n
}

// Drain can't be tested: proofgen can't fuzz a channel.
func Drain(ch chan int) int {
	constrain.Ensures(func(n int) bool { return n >= 0 })
	return 0
}

type Counter struct{ n, max int }

// NewCounter is the constructor proofgen picks for Counter's methods. Its
// Requires and its error each skip an input.
func NewCounter(max int) (*Counter, error) {
	constrain.Requires(func() bool { return max > 0 })
	if max > 1000 {
		return nil, errors.New("too big")
	}
	return &Counter{max: max}, nil
}

// OtherCounter would also build one, but NewCounter comes first.
func OtherCounter(max uint8) *Counter { return &Counter{max: -1} }

func (c *Counter) Inc() int {
	constrain.Ensures(func(n int) bool { return 0 < n && n <= c.max })
	if c.n < c.max {
		c.n++
	}
	return c.n
}

// Max has a value receiver, which the test makes from *Counter.
func (c Counter) Max() int {
	constrain.Ensures(func(r int) bool { return 0 < r && r <= 1000 })
	return c.max
}

type Window struct{ lo, hi int }

// MakeWindow returns a value, and Width's receiver points to it.
func MakeWindow(lo, hi int8) Window {
	constrain.Requires(func() bool { return lo <= hi })
	return Window{int(lo), int(hi)}
}

func (w *Window) Width() int {
	constrain.Ensures(func(n int) bool { return 0 <= n && n <= 255 })
	return w.hi - w.lo
}

type Fragile struct{ n int }

// NewFragile panics on a negative n, which skips the input rather than
// failing Get's NoPanic.
func NewFragile(n int) *Fragile {
	if n < 0 {
		panic("negative")
	}
	return &Fragile{n}
}

func (f *Fragile) Get() int {
	constrain.Ensures(func(r int) bool { return r >= 0 })
	constrain.NoPanic()
	return f.n
}

// Break panics on 0, which a script calling it skips rather than failing
// Get's NoPanic.
func (f *Fragile) Break(n int) {
	if n == 0 {
		panic("zero")
	}
	f.n = n & 0xff
}
