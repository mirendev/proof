package release

import (
	"context"

	"golang.org/x/sync/errgroup"
)

func Fetch(urls []string) error {
	var g errgroup.Group
	if len(urls) == 0 {
		return nil // fine: no goroutine yet
	}
	for _, u := range urls {
		g.Go(func() error { return get(u) })
	}
	return g.Wait()
}

func FetchEarly(urls []string, stop bool) error {
	var g errgroup.Group
	for _, u := range urls {
		g.Go(func() error { return get(u) })
	}
	if stop {
		return nil // want `Release: returns without releasing the \*golang.org/x/sync/errgroup.Group made on line 21, which runs goroutines; call Wait, or defer it`
	}
	return g.Wait()
}

func FetchTry(u string) {
	g := new(errgroup.Group)
	if g.TryGo(func() error { return get(u) }) {
		return // want `returns without releasing the \*golang.org/x/sync/errgroup.Group made on line 32`
	}
	g.Wait()
}

func FetchDeferred(urls []string) {
	var g errgroup.Group
	defer g.Wait() // fine: covers the goroutines started below
	for _, u := range urls {
		g.Go(func() error { return get(u) })
	}
}

func FetchCtx(ctx context.Context, u string) error {
	g, ctx := errgroup.WithContext(ctx)
	if u == "" {
		return nil // want `returns without releasing the \*golang.org/x/sync/errgroup.Group from golang.org/x/sync/errgroup.WithContext on line 48; call Wait`
	}
	g.Go(func() error { return getCtx(ctx, u) })
	return g.Wait()
}

func NewGroup(ctx context.Context) (*errgroup.Group, context.Context) { // want NewGroup:"owns\\(gives=\\[0\\] takes=\\[\\]\\)"
	return errgroup.WithContext(ctx) // fine: hands it to the caller
}

type Server struct{ g errgroup.Group }

func (s *Server) Start(u string) {
	s.g.Go(func() error { return get(u) }) // fine: the Server waits for its own group
}

func get(string) error                     { return nil }
func getCtx(context.Context, string) error { return nil }
