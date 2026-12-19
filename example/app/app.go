package app

import (
	"strings"
	"sync"

	"example/lib"

	"miren.dev/proof/constrain"
)

type Registry struct {
	mu    sync.Mutex
	items map[string]*lib.Counter
}

func _() {
	var r Registry
	constrain.GuardedBy(&r.items, &r.mu)
	constrain.LockLevel(&r.mu, 2)
}

func (r *Registry) Hit(name string) {
	r.mu.Lock()
	c := r.items[name]
	r.mu.Unlock()
	if c != nil {
		c.Inc()
	}
}

// HitWhileLocked calls Inc, which takes a level-1 lock, while holding
// r.mu at level 2. Taking locks from high levels to low is allowed.
func (r *Registry) HitWhileLocked(name string) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if c := r.items[name]; c != nil {
		c.Inc()
	}
}

// Size is flagged: it reads r.items without holding r.mu. Lock r.mu, or
// declare constrain.Holds so that callers must.
func (r *Registry) Size() int {
	return len(r.items)
}

// Hot is flagged: it promises NoBlock but calls Inc, which takes a lock.
func Hot(c *lib.Counter) int {
	constrain.NoBlock()
	c.Inc()
	return 0
}

// Mid states a fact the prover can't derive with Assume. proofreport lists
// every Assume for review.
func Mid(xs []int) int {
	constrain.NoPanic()
	if len(xs) == 0 {
		return 0
	}
	m := len(xs) / 2
	constrain.Assume(func() bool { return 0 <= m && m < len(xs) })
	return xs[m]
}

// Shout relies on strings.ToUpper never blocking, which inference proves
// from its body; proofreport lists the call.
func Shout(s string) string {
	constrain.NoBlock()
	return strings.ToUpper(s)
}

// Unsafe is Trusted: its contract is taken without proof, and proofreport
// lists it with its reason.
func Unsafe(xs []int, i int) int {
	constrain.Trusted("i comes from a table built with len(xs)")
	constrain.NoPanic()
	return xs[i]
}
