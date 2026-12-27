// Package good keeps its contracts, so its generated tests pass.
package good

import (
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
