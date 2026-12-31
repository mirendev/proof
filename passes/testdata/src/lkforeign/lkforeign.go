package lkforeign

import (
	"io"
	"sync"

	"miren.dev/proof/constrain"
)

type Server struct {
	mu sync.Mutex
	n  int
}

func _() {
	var s Server
	constrain.GuardedBy(&s.n, &s.mu)
	constrain.LockLevel(&s.mu, 1)
	var w io.Writer
	constrain.Method(w.Write, constrain.NoLock)
}

// The rule lets a lock holder write to any io.Writer.
func (s *Server) Report(w io.Writer) { // want Report:`acquires\(max=1 unknown=false\)`
	s.mu.Lock()
	defer s.mu.Unlock()
	s.n++
	w.Write(nil)
}

// Other methods of the interface keep no promise.
func (s *Server) Close(c io.Closer) { // want Close:`acquires\(max=1 unknown=true\)`
	s.mu.Lock()
	defer s.mu.Unlock()
	c.Close() // want `calls through an unknown target while holding s.mu \(level 1\), which may acquire any lock`
}

type locking struct{ s *Server }

func (l locking) Write(p []byte) (int, error) { // want Write:`acquires\(max=1 unknown=false\)`
	l.s.mu.Lock()
	defer l.s.mu.Unlock()
	return len(p), nil
}

type quiet struct{}

func (quiet) Write(p []byte) (int, error) { return len(p), nil }

// Conversions in this package are checked against the rule.
func Use(s *Server) { // want Use:`acquires\(max=1 unknown=false\)`
	s.Report(quiet{})
	s.Report(locking{s}) // want `NoLock: converts lkforeign.locking to io.Writer, but \(lkforeign.locking\).Write .*`
}
