package lk

import (
	"sync"

	"b"

	"miren.dev/proof/constrain"
)

type Counter struct {
	mu   sync.Mutex
	n    int
	free int
}

type Bank struct {
	mu    sync.Mutex
	total int
}

type Cache struct {
	mu sync.RWMutex
	m  map[string]int
}

func _() {
	var c Counter
	constrain.GuardedBy(&c.n, &c.mu)
	constrain.LockLevel(&c.mu, 2)
	var k Bank
	constrain.GuardedBy(&k.total, &k.mu)
	constrain.LockLevel(&k.mu, 3)
	var ca Cache
	constrain.GuardedBy(&ca.m, &ca.mu)
}

func (c *Counter) Inc() { // want Inc:`acquires\(max=2 unknown=false\)`
	c.mu.Lock()
	c.n++
	c.free++
	c.mu.Unlock()
	c.free++
}

func (c *Counter) IncDefer() int { // want IncDefer:`max=2`
	c.mu.Lock()
	defer c.mu.Unlock()
	c.n++
	return c.n
}

func (c *Counter) Racy() int {
	return c.n // want `reads c.n without holding c.mu`
}

func (c *Counter) RacyWrite() {
	c.n = 1 // want `writes c.n without holding c.mu`
}

func (c *Counter) incLocked() {
	constrain.Holds(func() *sync.Mutex { return &c.mu })
	c.n++
}

func (c *Counter) Twice() { // want Twice:`max=2`
	c.mu.Lock()
	c.incLocked()
	c.mu.Unlock()
	c.incLocked() // want `calls incLocked without holding c.mu`
}

func (c *Counter) Leak() { // want Leak:`max=2`
	c.mu.Lock()
} // want `may return holding c.mu`

func (c *Counter) Double() { // want Double:`max=2`
	c.mu.Lock()
	c.mu.Lock() // want `locks c.mu, which it may already hold`
	c.mu.Unlock()
}

func (c *Counter) Releases() {
	constrain.Holds(func() *sync.Mutex { return &c.mu })
	c.mu.Unlock()
} // want `may return without c.mu, which its caller holds`

func (c *Counter) NoLock() {
	c.mu.Unlock() // want `unlocks c.mu, which it doesn't hold`
}

func Branch(c *Counter, x bool) { // want Branch:`max=2`
	if x {
		c.mu.Lock()
	}
	c.n++ // want `reads c.n without holding c.mu`
	if x {
		c.mu.Unlock()
	}
} // want `may return holding c.mu`

func Other(a, z *Counter) { // want Other:`max=2`
	a.mu.Lock()
	z.n++ // want `reads z.n without holding z.mu`
	a.mu.Unlock()
}

func Loop(cs []*Counter) { // want Loop:`max=2`
	for _, c := range cs {
		c.mu.Lock()
		c.n++
		c.mu.Unlock()
	}
}

func New() *Counter {
	c := &Counter{n: 1}
	return c
}

func Local() int {
	var c Counter
	c.n = 3
	return c.n
}

func Escaped(c *Counter) {
	p := &c.n
	*p = 2 // want `writes c.n without holding c.mu`
}

func (ca *Cache) Get(k string) int {
	ca.mu.RLock()
	defer ca.mu.RUnlock()
	return ca.m[k]
}

func (ca *Cache) Put(k string, v int) {
	ca.mu.RLock()
	ca.m[k] = v // the map itself isn't written, only read from the field
	ca.m = nil  // want `writes ca.m holding only a read lock on ca.mu`
	ca.mu.RUnlock()
}

func (ca *Cache) get(k string) int {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	return ca.m[k]
}

func (ca *Cache) Use(k string) int {
	ca.mu.Lock()
	defer ca.mu.Unlock()
	return ca.get(k)
}

func (k *Bank) Deposit(n int) { // want Deposit:`acquires\(max=3 unknown=false\)`
	k.mu.Lock()
	k.total += n
	k.mu.Unlock()
}

func Order(k *Bank, c *Counter) { // want Order:`acquires\(max=3`
	k.mu.Lock()
	c.mu.Lock()
	c.n = k.total
	c.mu.Unlock()
	k.mu.Unlock()
}

func BadOrder(k *Bank, c *Counter) { // want BadOrder:`max=3`
	c.mu.Lock()
	k.mu.Lock() // want `locks k.mu \(level 3\) while holding c.mu \(level 2\)`
	k.mu.Unlock()
	c.mu.Unlock()
}

func CallWhileHolding(k *Bank, c *Counter, s *b.Shared, f func()) { // want CallWhileHolding:`acquires\(max=5 unknown=true\)`
	c.mu.Lock()
	k.Deposit(1) // want `calls Deposit, which may acquire a lock of level 3, while holding c.mu \(level 2\)`
	s.Bump()     // want `calls Bump, which may acquire a lock of level 5`
	f()          // want `calls through an unknown target while holding c.mu`
	c.mu.Unlock()
	f()
}

func Imported(s *b.Shared) int { // want Imported:`max=5`
	s.Mu.Lock()
	n := s.N
	s.Mu.Unlock()
	return n + s.N // want `reads s.N without holding s.Mu`
}

func Spawn(c *Counter) { // want Spawn:`max=2`
	c.mu.Lock()
	go c.incLocked() // want `a goroutine doesn't hold its creator's locks`
	c.mu.Unlock()
}

type Embedded struct {
	sync.Mutex
	n int
}

func _() {
	var e Embedded
	constrain.GuardedBy(&e.n, &e.Mutex)
}

func (e *Embedded) Inc() {
	e.Lock()
	e.n++
	e.Unlock()
	e.n++ // want `reads e.n without holding e.Mutex`
}

func Closure(c *Counter) { // want Closure:`max=2`
	c.mu.Lock()
	// A closure is checked on its own, so it doesn't see its parent's lock.
	func() {
		c.n++ // want `without holding`
	}()
	c.mu.Unlock()
}

type Notifier interface{ Notify() }

type Hook interface{ Fire() }

func _() {
	var n Notifier
	constrain.Method(n.Notify, constrain.NoBlock)
}

func Notify(c *Counter, n Notifier, h Hook) { // want Notify:`acquires\(max=2 unknown=true\)`
	c.mu.Lock()
	n.Notify()
	h.Fire() // want `calls through an unknown target while holding c.mu`
	c.mu.Unlock()
}

func Visit(c *Counter, f func()) { // want Visit:`max=2`
	constrain.Func(f, constrain.NoBlock)
	c.mu.Lock()
	f()
	c.mu.Unlock()
}
