// Package plain has no contracts, like the standard library.
package plain

import "sync"

type Namer interface{ Name() string }

// Describe calls through an interface, as fmt does with String methods.
func Describe(n Namer) string { return n.Name() }

// Without contracts there is no way to state a lock handoff, so these
// common idioms aren't reported as unbalanced.
type T struct{ mu sync.Mutex }

func (t *T) lock()   { t.mu.Lock() }
func (t *T) unlock() { t.mu.Unlock() }

func (t *T) lockTwice() {
	t.mu.Lock()
	t.mu.Lock()
}
