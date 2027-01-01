package release

import (
	"io"
	"net"
	"os"

	"miren.dev/proof/constrain"
	"releasedep"
)

type DB struct{}

type Tx struct{ db *DB }

func _() {
	var tx *Tx
	constrain.MustRelease(tx.Commit, tx.Rollback)
}

func (db *DB) Begin() (*Tx, error) { // want Begin:"owns\\(gives=\\[0\\] takes=\\[\\]\\)"
	return &Tx{db: db}, nil
}

func (tx *Tx) Set(k, v []byte) error { return nil }
func (tx *Tx) Commit() error         { return nil }
func (tx *Tx) Rollback() error       { return nil }

func Put(db *DB, k, v []byte) error {
	tx, err := db.Begin()
	if err != nil {
		return err // fine: no tx when err != nil
	}
	if err := tx.Set(k, v); err != nil {
		return err // want `Release: returns without releasing the \*release.Tx from \(\*release.DB\).Begin on line 30; call Commit or Rollback, or defer it`
	}
	return tx.Commit()
}

func PutDeferred(db *DB, k, v []byte) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	if err := tx.Set(k, v); err != nil {
		return err
	}
	return tx.Commit()
}

func Read(name string) ([]byte, error) {
	f, err := os.Open(name)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	return io.ReadAll(f)
}

func Leak(name string) []byte {
	f, _ := os.Open(name)
	b, _ := io.ReadAll(f)
	return b // want `Release: returns without releasing the \*os.File from os.Open on line 62; call Close, or defer it`
}

type Reader struct{ f *os.File }

// Handing the file to a struct passes the duty on.
func NewReader(name string) (*Reader, error) {
	f, err := os.Open(name)
	if err != nil {
		return nil, err
	}
	return &Reader{f: f}, nil
}

func Helpers(name string) error {
	f, err := os.Open(name)
	if err != nil {
		return err
	}
	releasedep.CloseIt(f)
	g, err := releasedep.OpenLog(name)
	if err != nil {
		return err
	}
	_ = releasedep.Name(g)
	return nil // want `Release: returns without releasing the \*os.File from releasedep.OpenLog on line 84`
}

func Closures(name string) error {
	f, err := os.Open(name)
	if err != nil {
		return err
	}
	defer func() { _ = f.Close() }()
	g, err := os.Open(name)
	if err != nil {
		return err
	}
	go func() {
		defer g.Close()
	}()
	h, err := os.Open(name)
	if err != nil {
		return err
	}
	defer func() { println(h.Name()) }()
	return nil // want `Release: returns without releasing the \*os.File from os.Open on line 105`
}

func Loop(names []string) {
	var last *os.File
	for _, n := range names {
		f, err := os.Open(n) // want `Release: gets another \*os.File here before releasing the last one; call Close`
		if err != nil {
			continue
		}
		last = f
		_ = last.Name()
	}
} // want `Release: returns without releasing the \*os.File from os.Open on line 116`

func maybe() *os.File { // want maybe:"owns\\(gives=\\[0\\] takes=\\[\\]\\)"
	f, err := os.Open("x")
	if err != nil {
		return nil
	}
	return f
}

func NilCheck() {
	f := maybe()
	if f == nil {
		return
	}
	var c io.Closer = f
	c.Close()
}

func Conditional(name string) error {
	f, err := os.Open(name)
	if err == nil {
		defer f.Close()
	}
	return err
}

func Serve(ln net.Listener, handle func(net.Conn)) error {
	for {
		conn, err := ln.Accept()
		if err != nil {
			return err
		}
		go handle(conn)
	}
}

// The goroutine's err is the enclosing function's variable.
func AcceptLoop(ln net.Listener, conns chan net.Conn) error { // want AcceptLoop:"owns\\(gives=\\[\\] takes=\\[0\\]\\)"
	var acceptErr error
	done := make(chan struct{})
	go func() {
		defer close(done)
		for {
			var c net.Conn
			c, acceptErr = ln.Accept()
			if acceptErr != nil {
				return
			}
			conns <- c
		}
	}()
	<-done
	return acceptErr
}

// A callee reached through a func value may keep what it is passed.
func Wrap(name string, wrap func(*os.File) io.Reader) io.Reader {
	f, err := os.Open(name)
	if err != nil {
		return nil
	}
	return wrap(f)
}

// A variable captured by a later goroutine is allocated in a cell; a Close
// after a conditional assignment still releases it.
func CapturedConditionalClose(existing net.Listener, fail bool) error { // want CapturedConditionalClose:"owns\\(gives=\\[\\] takes=\\[0\\]\\)"
	ln := existing
	if ln == nil {
		var err error
		ln, err = net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			return err
		}
	}
	if fail {
		ln.Close()
		return io.EOF
	}
	go func() {
		ln.Close()
	}()
	return nil
}

// Overwriting a captured variable without closing the first value still leaks.
func CapturedOverwriteLeak(a, b string) error {
	f, err := os.Open(a)
	if err != nil {
		return err
	}
	f, err = os.Open(b)
	if err != nil {
		return err // want "returns without releasing the \\*os\\.File from os\\.Open"
	}
	go func() {
		f.Close()
	}()
	return nil
}

// A local closure that hands on its parameter releases it for the caller,
// while one that only inspects it does not.
func LocalClosureHandOff(ch chan net.Listener) error {
	handOff := func(ln net.Listener) {
		ch <- ln
	}
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return err
	}
	handOff(ln)
	return nil
}

func LocalClosureNoRelease(name string) error {
	peek := func(f *os.File) {
		_ = f.Name()
	}
	f, err := os.Open(name)
	if err != nil {
		return err
	}
	peek(f)
	return nil // want "returns without releasing the \\*os\\.File from os\\.Open"
}

// A select send hands off the resource on the send branch, while other cases
// must still release it.
func SelectSendOK(ln net.Listener, ch chan net.Conn, done <-chan struct{}) error { // want SelectSendOK:"owns\\(gives=\\[\\] takes=\\[0\\]\\)"
	defer ln.Close()
	c, err := ln.Accept()
	if err != nil {
		return err
	}
	select {
	case ch <- c:
		return nil
	case <-done:
		c.Close()
		return io.EOF
	}
}

func SelectSendLeak(ln net.Listener, ch chan net.Conn, done <-chan struct{}) error { // want SelectSendLeak:"owns\\(gives=\\[\\] takes=\\[0\\]\\)"
	defer ln.Close()
	c, err := ln.Accept()
	if err != nil {
		return err
	}
	select {
	case ch <- c:
		return nil
	case <-done:
		return io.EOF // want "returns without releasing the net\\.Conn from \\(net\\.Listener\\)\\.Accept"
	}
}

// *net.TCPConn's Close is promoted from its embedded net.conn.
func DialDeferred(addr *net.TCPAddr) error {
	c, err := net.DialTCP("tcp4", nil, addr)
	if err != nil {
		return err
	}
	defer c.Close()
	return c.CloseWrite()
}

func DialClosed(addr *net.TCPAddr) error {
	c, err := net.DialTCP("tcp4", nil, addr)
	if err != nil {
		return err
	}
	c.CloseWrite()
	return c.Close()
}

// CloseWrite only half-closes the connection.
func DialHalfClosed(addr *net.TCPAddr) error {
	c, err := net.DialTCP("tcp4", nil, addr)
	if err != nil {
		return err
	}
	return c.CloseWrite() // want `Release: returns without releasing the \*net.TCPConn from net.DialTCP on line \d+; call Close, or defer it`
}

// An *os.Root holds an open directory, as an *os.File does.
func ReadInRoot(dir, name string) ([]byte, error) {
	root, err := os.OpenRoot(dir)
	if err != nil {
		return nil, err
	}
	defer root.Close()
	sub, err := root.OpenRoot("sub")
	if err != nil {
		return nil, err
	}
	defer sub.Close()
	return sub.ReadFile(name)
}

func OpenRootLeak(dir, name string) ([]byte, error) {
	root, err := os.OpenRoot(dir)
	if err != nil {
		return nil, err
	}
	return root.ReadFile(name) // want `Release: returns without releasing the \*os.Root from os.OpenRoot on line \d+; call Close, or defer it`
}

func SubRootLeak(root *os.Root) error {
	sub, err := root.OpenRoot("sub")
	if err != nil {
		return err
	}
	_, err = sub.Stat(".")
	return err // want `Release: returns without releasing the \*os.Root from \(\*os.Root\).OpenRoot on line \d+; call Close, or defer it`
}

// Returning the root hands it to the caller.
func OpenData(dir string) (*os.Root, error) { // want OpenData:"owns\\(gives=\\[0\\] takes=\\[\\]\\)"
	return os.OpenRoot(dir)
}
