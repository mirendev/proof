package cancel

import (
	"context"
	"net"
	"net/http"
	"sync"
	"time"

	"canceldep"
	"miren.dev/proof/constrain"
)

type Watcher struct {
	events  chan int
	results chan int
	ctx     context.Context
}

// Run is the leak the contract is for: the send waits for a caller that may
// have given up.
func (w *Watcher) Run(ctx context.Context) error { // want Run:"waits\\(until param 1 ends\\)"
	constrain.Cancelable(ctx)
	for {
		select {
		case ev := <-w.events:
			w.results <- ev // want `Cancelable: channel send can wait after ctx ends`
		case <-ctx.Done():
			return ctx.Err()
		}
	}
}

func (w *Watcher) Fixed(ctx context.Context) error { // want Fixed:"waits\\(until param 1 ends\\)"
	constrain.Cancelable(ctx)
	for {
		select {
		case ev := <-w.events:
			select {
			case w.results <- ev:
			case <-ctx.Done():
				return ctx.Err()
			}
		case <-ctx.Done():
			return ctx.Err()
		}
	}
}

func Derived(ctx context.Context, ch chan int) { // want Derived:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	tctx, cancel := context.WithTimeout(ctx, time.Second)
	defer cancel()
	vctx := context.WithValue(tctx, key{}, 1)
	select {
	case <-ch:
	case <-vctx.Done():
	}
}

type key struct{}

func Unrelated(ctx context.Context, ch chan int) { // want Unrelated:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	other := context.WithoutCancel(ctx)
	select { // want `Cancelable: select can wait after ctx ends; add a case for <-ctx.Done\(\)`
	case <-ch:
	case <-other.Done():
	}
}

func Field(w *Watcher, ctx context.Context) { // want Field:"waits\\(until param 1 ends\\)"
	constrain.Cancelable(ctx)
	<-w.ctx.Done() // want `Cancelable: channel receive can wait after ctx ends`
}

func Timer(ctx context.Context, ch chan int) { // want Timer:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	select {
	case <-ch:
	case <-time.After(time.Second):
	}
	t := time.NewTimer(time.Second)
	select {
	case <-ch:
	case <-t.C:
	}
	select {
	case <-ch:
	default:
	}
}

func Waits(ctx context.Context, wg *sync.WaitGroup, c *canceldep.Counter) { // want Waits:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	c.Inc()
	wg.Wait()                            // want `Cancelable: calls \(\*sync.WaitGroup\).Wait, which can wait after ctx ends$`
	time.Sleep(1)                        // want `Cancelable: calls time.Sleep, which can wait after ctx ends$`
	canceldep.Join(wg)                   // want `Cancelable: calls canceldep.Join, which can wait after ctx ends \(\(\*sync.WaitGroup\).Wait\)`
	canceldep.Wait(ctx)                  // fine: it waits on ctx
	canceldep.Wait(context.Background()) // want `Cancelable: calls canceldep.Wait with a context that ctx doesn't cancel`
}

func push(ch chan int) { // want push:"waits\\(forever: channel send in cancel.push\\)"
	ch <- 1
}

func get(ctx context.Context, ch chan int) int { // want get:"waits\\(until param 0 ends\\)"
	select {
	case v := <-ch:
		return v
	case <-ctx.Done():
		return 0
	}
}

func Helpers(ctx context.Context, ch chan int) { // want Helpers:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	_ = get(ctx, ch)
	push(ch) // want `Cancelable: calls cancel.push, which can wait after ctx ends \(channel send in cancel.push\)`
	cctx, cancel := context.WithCancel(ctx)
	defer cancel()
	_, _ = canceldep.Get(cctx, ch)
	canceldep.Push(ch, 1) // want `Cancelable: calls canceldep.Push, which can wait after ctx ends \(channel send in canceldep.Push\)`
}

// A goroutine the function starts has to stop too.
func Starts(ctx context.Context, ch chan int) { // want Starts:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	go func() {
		select {
		case ch <- 1:
		case <-ctx.Done():
		}
	}()
	go func() {
		ch <- 2 // want `Cancelable: channel send can wait after ctx ends`
	}()
	go push(ch) // want `Cancelable: starts cancel.push, which can wait after ctx ends \(channel send in cancel.push\)`
}

func Range(ctx context.Context, ch chan int) int { // want Range:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	n := 0
	for v := range ch { // want `Cancelable: channel receive can wait after ctx ends`
		n += v
	}
	return n
}

// Calls through interfaces and func values are taken not to wait.
func Dynamic(ctx context.Context, f func()) { // want Dynamic:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	f()
}

func Fetch(ctx context.Context, c *http.Client, url string) error { // want Fetch:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	req, err := http.NewRequestWithContext(ctx, "GET", url, nil)
	if err != nil {
		return err
	}
	if _, err := c.Do(req); err != nil {
		return err
	}
	bare, _ := http.NewRequest("GET", url, nil)
	_, err = c.Do(bare) // want `Cancelable: calls \(\*net/http.Client\).Do with a context that ctx doesn't cancel`
	var d net.Dialer
	if conn, err := d.DialContext(ctx, "tcp", "x:1"); err == nil {
		conn.Close()
	}
	_, _ = d.DialContext(context.Background(), "tcp", "x:1") // want `Cancelable: calls \(\*net.Dialer\).DialContext with a context that ctx doesn't cancel`
	return err
}

func tagged(ctx context.Context) context.Context { // want tagged:"waits\\(derives from param 0\\)"
	return context.WithValue(ctx, key{}, 2)
}

func Wrapped(ctx context.Context) { // want Wrapped:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	dctx, cancel := canceldep.WithDeadline(tagged(ctx))
	defer cancel()
	canceldep.Wait(dctx)
	// Deriving a context doesn't wait, whatever its parent.
	bctx, stop := context.WithTimeout(context.Background(), time.Second)
	defer stop()
	canceldep.Wait(bctx) // want `Cancelable: calls canceldep.Wait with a context that ctx doesn't cancel`
}

// A send into a buffer that always has room can't wait, which is how to fix
// the leak.
func Buffered(ctx context.Context, work func() error) error { // want Buffered:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	errc := make(chan error, 1)
	go func() { errc <- work() }()
	select {
	case err := <-errc:
		return err
	case <-ctx.Done():
		return ctx.Err()
	}
}

func Overfull(ctx context.Context, work func() error) { // want Overfull:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	errc := make(chan error, 1)
	errc <- work() // want `Cancelable: channel send can wait after ctx ends`
	errc <- work() // want `Cancelable: channel send can wait after ctx ends`
}

func Looping(ctx context.Context, xs []int) { // want Looping:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	out := make(chan int, 1)
	for _, x := range xs {
		out <- x // want `Cancelable: channel send can wait after ctx ends`
	}
}

func Escapes(ctx context.Context) chan int { // want Escapes:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	out := make(chan int, 1)
	out <- 1 // want `Cancelable: channel send can wait after ctx ends`
	return out
}
