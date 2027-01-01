package cancel

import (
	"context"
	"net"
	"net/http"
	"os/exec"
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

func work(ctx context.Context, x int) error {
	select {
	case <-ctx.Done():
		return ctx.Err()
	case <-time.After(time.Millisecond):
		return nil
	}
}

// One result per goroutine into a buffer with room for all of them, and one
// receive per goroutine: neither side waits after the workers stop.
func FanOut(ctx context.Context, xs []int) error { // want FanOut:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	done := make(chan error, len(xs))
	for _, x := range xs {
		go func() {
			done <- work(ctx, x)
		}()
	}
	var first error
	for range xs {
		if err := <-done; err != nil && first == nil {
			first = err
			cancel()
		}
	}
	return first
}

// A goroutine that may return without sending leaves a receive waiting.
func FanOutSkips(ctx context.Context, xs []int) { // want FanOutSkips:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	done := make(chan error, len(xs))
	for _, x := range xs {
		go func() {
			if x < 0 {
				return
			}
			done <- work(ctx, x)
		}()
	}
	for range xs {
		<-done // want `Cancelable: channel receive can wait after ctx ends`
	}
}

// A goroutine started on only some passes sends fewer values than the
// loop receives. Its send is counted only when every pass starts one.
func FanOutSome(ctx context.Context, xs []int) { // want FanOutSome:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	done := make(chan error, len(xs))
	for _, x := range xs {
		if x > 0 {
			go func() { done <- work(ctx, x) }() // want `Cancelable: channel send can wait after ctx ends`
		}
	}
	for range xs {
		<-done // want `Cancelable: channel receive can wait after ctx ends`
	}
}

// A smaller buffer can fill before the receives start.
func FanOutSmall(ctx context.Context, xs []int) { // want FanOutSmall:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	done := make(chan error, 1)
	for _, x := range xs {
		go func() {
			done <- work(ctx, x) // want `Cancelable: channel send can wait after ctx ends`
		}()
	}
	for range xs {
		<-done
	}
}

// Receiving over another slice counts nothing.
func FanOutOther(ctx context.Context, xs, ys []int) { // want FanOutOther:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	done := make(chan error, len(xs))
	for _, x := range xs {
		go func() { done <- work(ctx, x) }()
	}
	for range ys {
		<-done // want `Cancelable: channel receive can wait after ctx ends`
	}
}

// A closure that a function only returns runs when its caller calls it, so
// the function that makes it doesn't wait for it.
func source(ch chan int) func(context.Context) {
	return func(ctx context.Context) { ch <- 1 }
}

func sources() (func(), error) {
	ch := make(chan int)
	return func() { <-ch }, nil
}

func UsesSources(ctx context.Context, ch chan int) error { // want UsesSources:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	_ = source(ch)
	_, err := sources()
	return err
}

// One it calls does charge it.
func calls(ch chan int) { // want calls:"waits\\(forever: channel send in cancel.calls\\$1\\)"
	f := func() { ch <- 1 }
	f()
}

type Request struct{ Items []int }

// The goroutines read the request they range over, and the context they
// share is the one derived from ctx.
func FanOutRequest(ctx context.Context, r Request) error { // want FanOutRequest:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	done := make(chan error, len(r.Items))
	for i := range r.Items {
		go func() { done <- work(ctx, r.Items[i]) }()
	}
	var first error
	for range r.Items {
		if err := <-done; err != nil && first == nil {
			first = err
		}
	}
	return first
}

// One that writes the request can change what the receive loop ranges over.
func FanOutWrites(ctx context.Context, r Request) { // want FanOutWrites:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	done := make(chan error, len(r.Items))
	for _, x := range r.Items {
		go func() {
			r.Items = nil
			done <- work(ctx, x) // want `Cancelable: channel send can wait after ctx ends`
		}()
	}
	for range r.Items {
		<-done // want `Cancelable: channel receive can wait after ctx ends`
	}
}

type Source func(context.Context) error

// A closure returned as a named func type.
func named(ch chan int) Source {
	return func(ctx context.Context) error { ch <- 1; return nil }
}

func UsesNamed(ctx context.Context, ch chan int) { // want UsesNamed:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	_ = named(ch)
}

// A worker keeps the context it was made with, and its methods wait until
// that one ends.
type worker struct {
	ctx    context.Context
	cancel context.CancelFunc
	queue  chan int
	done   chan struct{}
}

func newWorker(ctx context.Context) *worker { // want newWorker:"waits\\(until param 0 ends, derives from param 0\\)"
	ctx, cancel := context.WithCancel(ctx)
	w := &worker{ctx: ctx, cancel: cancel, queue: make(chan int), done: make(chan struct{})}
	go func() {
		w.run()
		close(w.done)
	}()
	return w
}

// done is closed once run returns, which it does once w.ctx ends.
func (w *worker) close() { // want close:"waits\\(until param 0 ends\\)"
	w.cancel()
	<-w.done
}

func (w *worker) run() { // want run:"waits\\(until param 0 ends\\)"
	for {
		select {
		case <-w.ctx.Done():
			return
		case <-w.queue:
		}
	}
}

func (w *worker) submit(x int) error { // want submit:"waits\\(until param 0 ends\\)"
	select {
	case w.queue <- x:
		return nil
	case <-w.ctx.Done():
		return w.ctx.Err()
	}
}

func UsesWorker(ctx context.Context) error { // want UsesWorker:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	w := newWorker(ctx)
	defer w.close()
	return w.submit(1)
}

// One made with another context can wait after ctx ends.
func UsesOtherWorker(ctx context.Context) error { // want UsesOtherWorker:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	w := newWorker(context.Background()) // want `Cancelable: calls cancel.newWorker with a context that ctx doesn't cancel`
	return w.submit(1)                   // want `Cancelable: calls \(\*cancel.worker\).submit with a context that ctx doesn't cancel`
}

// A type whose context field is assigned after it is made keeps nothing.
type rebound struct {
	ctx context.Context
}

func (r *rebound) reset() { r.ctx = context.Background() }

func (r *rebound) wait() { // want wait:"waits\\(forever: channel receive in \\(\\*cancel.rebound\\).wait\\)"
	select {
	case <-r.ctx.Done():
	}
}

// A worker that may return without closing done leaves its receivers
// waiting.
type leaky struct {
	ctx  context.Context
	done chan struct{}
}

func newLeaky(ctx context.Context, skip bool) *leaky { // want newLeaky:"waits\\(until param 0 ends, derives from param 0\\)"
	l := &leaky{ctx: ctx, done: make(chan struct{})}
	go func() {
		<-l.ctx.Done()
		if skip {
			return
		}
		close(l.done)
	}()
	return l
}

func UsesLeaky(ctx context.Context) { // want UsesLeaky:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	l := newLeaky(ctx, true)
	<-l.done // want `Cancelable: channel receive can wait after ctx ends`
}

// A Cmd from exec.CommandContext is killed when ctx ends, and a positive
// WaitDelay bounds the wait for the pipes a grandchild may hold open.
func RunCommand(ctx context.Context, name string) ([]byte, error) { // want RunCommand:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	cmd := exec.CommandContext(ctx, name)
	cmd.WaitDelay = time.Second
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	if err := cmd.Wait(); err != nil {
		return nil, err
	}
	again := exec.CommandContext(ctx, name)
	again.WaitDelay = 100 * time.Millisecond
	return again.CombinedOutput()
}

func NoWaitDelay(ctx context.Context, name string) error { // want NoWaitDelay:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	cmd := exec.CommandContext(ctx, name)
	return cmd.Run() // want `Cancelable: calls \(\*os/exec.Cmd\).Run, which can wait after ctx ends \(\(\*os/exec.Cmd\).Run with no WaitDelay set\)`
}

func WaitDelaySometimes(ctx context.Context, name string, slow bool, d time.Duration) error { // want WaitDelaySometimes:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	cmd := exec.CommandContext(ctx, name)
	if slow {
		cmd.WaitDelay = time.Second
	}
	_, err := cmd.Output() // want `Cancelable: calls \(\*os/exec.Cmd\).Output, which can wait after ctx ends`
	zero := exec.CommandContext(ctx, name)
	zero.WaitDelay = time.Second
	zero.WaitDelay = 0
	_ = zero.Run() // want `Cancelable: calls \(\*os/exec.Cmd\).Run, which can wait after ctx ends`
	unknown := exec.CommandContext(ctx, name)
	unknown.WaitDelay = d
	_ = unknown.Run() // want `Cancelable: calls \(\*os/exec.Cmd\).Run, which can wait after ctx ends`
	late := exec.CommandContext(ctx, name)
	_ = late.Run() // want `Cancelable: calls \(\*os/exec.Cmd\).Run, which can wait after ctx ends`
	late.WaitDelay = time.Second
	return err
}

func OtherContexts(ctx context.Context, name string) error { // want OtherContexts:"waits\\(until param 0 ends\\)"
	constrain.Cancelable(ctx)
	bare := exec.Command(name)
	bare.WaitDelay = time.Second
	_ = bare.Run() // want `Cancelable: calls \(\*os/exec.Cmd\).Run, which can wait after ctx ends`
	other := exec.CommandContext(context.Background(), name)
	other.WaitDelay = time.Second
	return other.Run() // want `Cancelable: calls \(\*os/exec.Cmd\).Run, which can wait after ctx ends`
}
