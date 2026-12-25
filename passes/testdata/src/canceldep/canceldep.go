// Package canceldep doesn't use constrain; its facts come from its bodies.
package canceldep

import (
	"context"
	"sync"
)

// Wait waits until ctx ends.
func Wait(ctx context.Context) { // want Wait:"waits\\(until param 0 ends\\)"
	<-ctx.Done()
}

// Get waits on ch forever, unless ctx ends first.
func Get(ctx context.Context, ch chan int) (int, error) { // want Get:"waits\\(until param 0 ends\\)"
	select {
	case v := <-ch:
		return v, nil
	case <-ctx.Done():
		return 0, ctx.Err()
	}
}

func Push(ch chan int, v int) { // want Push:"waits\\(forever: channel send in canceldep.Push\\)"
	ch <- v
}

func Join(wg *sync.WaitGroup) { // want Join:"waits\\(forever: \\(\\*sync.WaitGroup\\).Wait\\)"
	wg.Wait()
}

type Counter struct {
	mu sync.Mutex
	n  int
}

// Inc takes a lock, which isn't a wait.
func (c *Counter) Inc() {
	c.mu.Lock()
	c.n++
	c.mu.Unlock()
}

// WithDeadline wraps context.WithTimeout, so its result is derived from ctx.
func WithDeadline(ctx context.Context) (context.Context, context.CancelFunc) { // want WithDeadline:"waits\\(derives from param 0\\)"
	return context.WithTimeout(ctx, 1)
}
