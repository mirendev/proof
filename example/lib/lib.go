package lib

import (
	"sync"

	"miren.dev/proof/constrain"
)

// Counter's n is guarded by mu, at lock level 1.
type Counter struct {
	mu sync.Mutex
	n  int
}

func _() {
	var c Counter
	constrain.GuardedBy(&c.n, &c.mu)
	constrain.LockLevel(&c.mu, 1)
}

// Peek reads n, so its caller must hold mu.
func (c *Counter) Peek() int {
	constrain.Holds(func() *sync.Mutex { return &c.mu })
	constrain.NoBlock()
	return c.n
}

func (c *Counter) Inc() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.n++
}

// Lock and Unlock are wrappers; their contracts say what they change, so
// callers' locks are tracked through them.
func (c *Counter) Lock() {
	constrain.Acquires(func() *sync.Mutex { return &c.mu })
	c.mu.Lock()
}

func (c *Counter) Unlock() {
	constrain.Releases(func() *sync.Mutex { return &c.mu })
	c.mu.Unlock()
}
