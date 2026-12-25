//go:build proofcheck

package constrain

import (
	"fmt"
	"runtime"
	"sync"
)

// Requires panics, blaming the caller, when the precondition doesn't hold.
func Requires(f func() bool) {
	if !f() {
		at, caller := frames()
		panic(fmt.Sprintf("constrain: precondition of %s at %s:%d does not hold at the call from %s at %s:%d", at.Function, at.File, at.Line, caller.Function, caller.File, caller.Line))
	}
}

// Assume panics when the fact doesn't hold.
func Assume(f func() bool) {
	if !f() {
		at, _ := frames()
		panic(fmt.Sprintf("constrain: assumption in %s at %s:%d does not hold", at.Function, at.File, at.Line))
	}
}

func Holds[L sync.Mutex | sync.RWMutex](f func() *L) { held(any(f()), false, "Holds") }

func HoldsRead(f func() *sync.RWMutex) { held(f(), true, "HoldsRead") }

func Releases[L sync.Mutex | sync.RWMutex](f func() *L) { held(any(f()), false, "Releases") }

func ReleasesRead(f func() *sync.RWMutex) { held(f(), true, "ReleasesRead") }

// held panics when nobody holds mu as the clause needs, which a TryLock that
// succeeds shows. It can't tell the caller from another goroutine, so a lock
// that someone else holds passes.
func held(mu any, read bool, clause string) {
	free := false
	switch mu := mu.(type) {
	case *sync.Mutex:
		if free = mu.TryLock(); free {
			mu.Unlock()
		}
	case *sync.RWMutex:
		if read {
			// A read lock or a write lock makes TryLock fail.
			if free = mu.TryLock(); free {
				mu.Unlock()
			}
		} else if free = mu.TryRLock(); free {
			// Only a write lock makes TryRLock fail.
			mu.RUnlock()
		}
	}
	if free {
		at, caller := framesFrom(4)
		panic(fmt.Sprintf("constrain: %s of %s at %s:%d names a lock that isn't held at the call from %s at %s:%d", clause, at.Function, at.File, at.Line, caller.Function, caller.File, caller.Line))
	}
}

// frames returns the function whose contract failed, at the failing clause,
// and its caller, for a clause that calls frames directly.
func frames() (at, caller runtime.Frame) { return framesFrom(4) }

// framesFrom skips skip frames, counting runtime.Callers, framesFrom and the
// frames between it and the clause, and returns the next two.
func framesFrom(skip int) (at, caller runtime.Frame) {
	pcs := make([]uintptr, 2)
	fs := runtime.CallersFrames(pcs[:runtime.Callers(skip, pcs)])
	at, _ = fs.Next()
	caller, _ = fs.Next()
	return at, caller
}
