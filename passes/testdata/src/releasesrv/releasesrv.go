package releasesrv

import "miren.dev/proof/constrain"

// Server closes itself after Serve when Auto is set.
type Server struct{ Auto bool }

func (s *Server) Close() error { return nil }

func (s *Server) Serve() {
	if s.Auto {
		s.Close()
	}
}

func _() {
	var s *Server
	constrain.MustRelease(s.Close)
}
