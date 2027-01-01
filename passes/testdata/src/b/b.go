package b

import (
	"sync"

	"miren.dev/proof/constrain"
)

func Quiet() { // want Quiet:`contract\(NoBlock trusted="" requires=0\)`
	constrain.NoBlock()
}

func Loud(c chan int) { c <- 1 }

func Id[T any](x T) T { // want Id:`contract\(NoBlock`
	constrain.NoBlock()
	return x
}

func Eq[T comparable](a, b T) bool { return a == b }

func Get(xs []int, i int) int { // want Get:`requires=1`
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	return xs[i]
}

func Half(n int) int { // want Half:`requires=1`
	constrain.Requires(func() bool { return n >= 0 })
	constrain.Ensures(func(r int) bool { return 0 <= r && r <= n })
	return n / 2
}

type Buf struct{ data []byte }

func (b *Buf) Byte(i int) byte { // want Byte:`requires=1`
	constrain.Requires(func() bool { return b != nil && 0 <= i && i < len(b.data) })
	return b.data[i]
}

type Shared struct { // want Shared:`types\(guards=1 levels=1\)`
	Mu sync.Mutex
	N  int
}

func _() {
	var s Shared
	constrain.GuardedBy(&s.N, &s.Mu)
	constrain.LockLevel(&s.Mu, 5)
}

func (s *Shared) Bump() {
	s.Mu.Lock()
	s.N++
	s.Mu.Unlock()
}

type Sizer interface {
	Size() int // want Size:`contract\(NoBlock\|NoPanic`
}

func _() {
	var s Sizer
	constrain.Method(s.Size, constrain.NoBlock, constrain.NoPanic)
}

func Apply(f func()) { // want Apply:`func0=NoBlock`
	constrain.Func(f, constrain.NoBlock)
	constrain.NoBlock()
	f()
}

func (s *Shared) Lock() { // want Lock:`holds=1`
	constrain.Acquires(func() *sync.Mutex { return &s.Mu })
	s.Mu.Lock()
}

func (s *Shared) Unlock() { // want Unlock:`holds=1`
	constrain.Releases(func() *sync.Mutex { return &s.Mu })
	s.Mu.Unlock()
}
