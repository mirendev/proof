//go:build !proofcheck

package constrain

import "sync"

// These are the clauses that the proofcheck build tag checks at run time, in
// checked_proofcheck.go. In every other build they are empty like the rest.

// Requires states a precondition. Each caller must establish it; only a
// build with the proofcheck tag checks it at run time.
func Requires(func() bool) {}

// Assume states a fact without proof inside a function body. proofvet lists
// every Assume so reviewers can read them.
func Assume(func() bool) {}

// Holds states that the caller holds a lock exclusively: a sync.Mutex, or a
// sync.RWMutex's write lock. The closure names the lock, as in
//
//	constrain.Holds(func() *sync.Mutex { return &c.mu })
//
// and never runs, so it can't dereference c. The function must return still
// holding the lock.
func Holds[L sync.Mutex | sync.RWMutex](func() *L) {}

// HoldsRead states that the caller holds at least a sync.RWMutex's read lock.
func HoldsRead(func() *sync.RWMutex) {}

// Releases states that the caller holds a lock exclusively and the function
// returns without it, as an Unlock wrapper does.
func Releases[L sync.Mutex | sync.RWMutex](func() *L) {}

// ReleasesRead states that the caller holds at least a sync.RWMutex's read
// lock and the function returns without it.
func ReleasesRead(func() *sync.RWMutex) {}
