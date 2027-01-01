package release

import (
	"io"
	"net"
	"net/http"

	"miren.dev/proof/constrain"

	"releasesrv"
)

// Worker runs a goroutine until Close.
type Worker struct {
	ops  chan func()
	done chan struct{}
	quit bool
}

func (w *Worker) Close() error {
	close(w.ops)
	<-w.done
	return nil
}

func _() {
	var w *Worker
	constrain.MustRelease(w.Close)
}

func (w *Worker) run() {
	for f := range w.ops {
		w.do(f)
	}
	close(w.done)
}

func (w *Worker) do(f func()) { f() }

// The goroutine only uses the worker, so the caller must close it.
func StartWorker() *Worker { // want StartWorker:"owns\\(gives=\\[0\\] takes=\\[\\]\\)"
	w := &Worker{ops: make(chan func()), done: make(chan struct{})}
	go w.run()
	return w
}

func StartClosure() (*Worker, error) { // want StartClosure:"owns\\(gives=\\[0\\] takes=\\[\\]\\)"
	w := &Worker{ops: make(chan func()), done: make(chan struct{})}
	go func() { w.run() }()
	return w, nil
}

func LeakWorker() {
	w := StartWorker()
	w.ops <- nil
} // want `Release: returns without releasing the \*release.Worker from release.StartWorker on line 54`

func LeakClosure() error {
	w, err := StartClosure()
	if err != nil {
		return err
	}
	w.ops <- nil
	return nil // want `Release: returns without releasing the \*release.Worker from release.StartClosure on line 59`
}

func CloseWorker() {
	w := StartWorker()
	defer w.Close()
	w.ops <- nil
}

// runOnce closes the worker itself on some path, so who must close it isn't
// clear, and the caller isn't asked to.
func (w *Worker) runOnce() {
	if w.stop() {
		return
	}
	(<-w.ops)()
}

func (w *Worker) stop() bool {
	if w.quit {
		w.Close()
	}
	return w.quit
}

func StartOnce() *Worker {
	w := &Worker{ops: make(chan func()), done: make(chan struct{})}
	go w.runOnce()
	return w
}

func UseOnce() { StartOnce().ops <- nil }

// Starting a goroutine and not returning the worker still hands it on.
func Detach() {
	w := &Worker{ops: make(chan func()), done: make(chan struct{})}
	go w.run()
}

var workers = map[string]*Worker{}

// A worker stored elsewhere too has another owner.
func Register(name string) *Worker {
	w := &Worker{ops: make(chan func()), done: make(chan struct{})}
	workers[name] = w
	go w.run()
	return w
}

func UseRegistered() { Register("x").ops <- nil }

// Serve closes the listener.
func ServeHTTP(s *http.Server) (net.Listener, error) {
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return nil, err
	}
	go s.Serve(ln)
	return ln, nil
}

func UseHTTP(s *http.Server) string {
	ln, err := ServeHTTP(s)
	if err != nil {
		return ""
	}
	return ln.Addr().String()
}

// A goroutine may also release the worker in any of these ways, so their
// callers aren't asked to.

var idle = make(chan *Worker)

func (w *Worker) pool() {
	select {
	case idle <- w:
	case <-w.done:
	}
}

func (w *Worker) closeIf() {
	if w.quit {
		w.Close()
	}
}

func closeVar(w **Worker) { (*w).Close() }

func closeAny(v any) {
	if c, ok := v.(io.Closer); ok {
		c.Close()
	}
}

func StartPooled() *Worker {
	w := &Worker{}
	go w.pool()
	return w
}

func StartClosing() *Worker {
	w := &Worker{}
	go w.Close()
	return w
}

func StartVar() *Worker {
	w := &Worker{}
	go func() { closeVar(&w) }()
	return w
}

func StartAny() *Worker {
	w := &Worker{}
	go closeAny(w)
	return w
}

func StartEither(b bool) *Worker {
	w := &Worker{}
	if b {
		go w.run()
	} else {
		go w.closeIf()
	}
	return w
}

// Derived gets Close from the type it embeds.
type Derived struct {
	*Worker
	n int
}

func _() {
	var d *Derived
	constrain.MustRelease(d.Close)
}

func (d *Derived) start() { d.runOnce() }

func StartDerived() *Derived {
	d := &Derived{Worker: &Worker{}}
	go d.start()
	return d
}

func StartDep() *releasesrv.Server {
	s := &releasesrv.Server{}
	go func() { s.Serve() }()
	return s
}

func UseMaybe() {
	StartPooled().quit = true
	StartClosing().quit = true
	StartVar().quit = true
	StartAny().quit = true
	StartEither(true).quit = true
	StartDerived().n = 1
	StartDep().Auto = true
}
