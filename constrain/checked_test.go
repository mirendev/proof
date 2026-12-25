//go:build proofcheck

package constrain_test

import (
	"strings"
	"sync"
	"testing"

	"miren.dev/proof/constrain"
)

func at(xs []int, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	return xs[i]
}

func half(n int) int {
	m := n / 2
	constrain.Assume(func() bool { return m < 10 })
	return m
}

type counter struct {
	mu sync.Mutex
	rw sync.RWMutex
}

func (c *counter) locked() {
	constrain.Holds(func() *sync.Mutex { return &c.mu })
}

func (c *counter) writing() {
	constrain.Holds(func() *sync.RWMutex { return &c.rw })
}

func (c *counter) reading() {
	constrain.HoldsRead(func() *sync.RWMutex { return &c.rw })
}

func (c *counter) unlock() {
	constrain.Releases(func() *sync.Mutex { return &c.mu })
	c.mu.Unlock()
}

// panics returns the message that f panics with, or "".
func panics(f func()) (msg string) {
	defer func() {
		if r := recover(); r != nil {
			msg = r.(string)
		}
	}()
	f()
	return ""
}

func TestRequires(t *testing.T) {
	if msg := panics(func() { at([]int{1, 2}, 1) }); msg != "" {
		t.Fatalf("a met precondition panicked: %s", msg)
	}
	msg := panics(func() { at([]int{1, 2}, 2) }) // the call this test blames
	for _, want := range []string{"precondition of miren.dev/proof/constrain_test.at", "checked_test.go:14", "the call from miren.dev/proof/constrain_test.TestRequires", "checked_test.go:61"} {
		if !strings.Contains(msg, want) {
			t.Errorf("message lacks %q: %s", want, msg)
		}
	}
}

func TestAssume(t *testing.T) {
	if msg := panics(func() { half(4) }); msg != "" {
		t.Fatalf("a true assumption panicked: %s", msg)
	}
	msg := panics(func() { half(40) })
	if !strings.Contains(msg, "assumption in miren.dev/proof/constrain_test.half at") || !strings.Contains(msg, "checked_test.go:20") {
		t.Errorf("message: %s", msg)
	}
}

func TestLocks(t *testing.T) {
	var c counter
	if msg := panics(c.locked); !strings.Contains(msg, "Holds of miren.dev/proof/constrain_test.(*counter).locked") || !strings.Contains(msg, "the call from") {
		t.Errorf("Holds without the lock: %q", msg)
	}
	c.mu.Lock()
	if msg := panics(c.locked); msg != "" {
		t.Errorf("Holds with the lock: %s", msg)
	}
	if msg := panics(c.unlock); msg != "" {
		t.Errorf("Releases with the lock: %s", msg)
	}
	if msg := panics(c.unlock); !strings.Contains(msg, "Releases of") {
		t.Errorf("Releases without the lock: %q", msg)
	}

	if msg := panics(c.reading); !strings.Contains(msg, "HoldsRead of") {
		t.Errorf("HoldsRead without the lock: %q", msg)
	}
	c.rw.RLock()
	if msg := panics(c.reading); msg != "" {
		t.Errorf("HoldsRead with a read lock: %s", msg)
	}
	// A read lock isn't the write lock that Holds needs.
	if msg := panics(c.writing); !strings.Contains(msg, "Holds of") {
		t.Errorf("Holds with only a read lock: %q", msg)
	}
	c.rw.RUnlock()
	c.rw.Lock()
	if msg := panics(c.writing); msg != "" {
		t.Errorf("Holds with the write lock: %s", msg)
	}
	if msg := panics(c.reading); msg != "" {
		t.Errorf("HoldsRead with the write lock: %s", msg)
	}
	c.rw.Unlock()
}
