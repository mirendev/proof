package owner

import (
	"bufio"
	"bytes"
	"io"
	"ownerdep"
	"sync"

	"miren.dev/proof/constrain"
)

func Copy(p *ownerdep.Pool, dst []byte) int {
	b := p.Get()
	b = append(b, 1, 2)
	n := copy(dst, b)
	p.Put(b)
	return n
}

func UseAfter(p *ownerdep.Pool) byte {
	b := append(p.Get(), 1)
	p.Put(b)
	return b[0] // want `uses a value after passing it to Put at line 23, which takes it`
}

// A slice cut from b shares its array.
func Alias(p *ownerdep.Pool) byte {
	b := append(p.Get(), 1, 2)
	head := b[:1]
	p.Put(b)
	return head[0] // want `uses a value after passing it to Put`
}

// Cutting a slice from b is a use; it's put back by the whole.
func PutCut(p *ownerdep.Pool) int {
	b := append(p.Get(), 1, 2)
	p.Put(b[1:])
	return len(b) + cap(b)
}

func Twice(p *ownerdep.Pool) {
	b := p.Get()
	p.Put(b)
	p.Put(b) // want `uses a value after passing it to Put`
}

func Branch(p *ownerdep.Pool, done bool) []byte {
	b := p.Get()
	if done {
		p.Put(b)
		return nil
	}
	return b
}

func Join(p *ownerdep.Pool, done bool) []byte {
	b := p.Get()
	if done {
		p.Put(b)
	}
	return b // want `uses a value after passing it to Put`
}

// Each pass gets a new buffer.
func Loop(p *ownerdep.Pool, n int) {
	for range n {
		b := p.Get()
		b = append(b, 1)
		p.Put(b)
	}
}

// The same buffer goes back on every pass.
func LoopSame(p *ownerdep.Pool, n int) {
	b := p.Get()
	for range n {
		p.Put(b) // want `uses a value after passing it to Put`
	}
}

func Deferred(p *ownerdep.Pool) byte {
	b := append(p.Get(), 1)
	defer p.Put(b)
	return b[0]
}

func Release(p *ownerdep.Pool, b []byte) {
	p.Put(b) // want `passes b to Put, which takes it; declare constrain.Takes\(b\)`
}

func ReleaseDeclared(p *ownerdep.Pool, b []byte) {
	constrain.Takes(b)
	p.Put(b)
}

func ViaRelease(p *ownerdep.Pool) byte {
	b := append(p.Get(), 1)
	ReleaseDeclared(p, b)
	return b[0] // want `uses a value after passing it to ReleaseDeclared`
}

var pool = sync.Pool{New: func() any { return new(bytes.Buffer) }}

func Pooled() string {
	buf := pool.Get().(*bytes.Buffer)
	buf.Reset()
	buf.WriteString("x")
	pool.Put(buf)
	return buf.String() // want `uses a value after passing it to Put`
}

func PooledOK() string {
	buf := pool.Get().(*bytes.Buffer)
	defer pool.Put(buf)
	buf.Reset()
	buf.WriteString("x")
	return buf.String()
}

func Lines(r io.Reader) [][]byte {
	var out [][]byte
	sc := bufio.NewScanner(r)
	for sc.Scan() {
		out = append(out, sc.Bytes()) // want `stores a view from Bytes, which is valid only until its receiver changes; copy what it keeps`
	}
	return out
}

func LinesCopied(r io.Reader) [][]byte {
	var out [][]byte
	sc := bufio.NewScanner(r)
	for sc.Scan() {
		out = append(out, bytes.Clone(sc.Bytes()))
	}
	return out
}

func Total(r io.Reader) int {
	n := 0
	sc := bufio.NewScanner(r)
	for sc.Scan() {
		n += len(sc.Bytes()) + bytes.Count(sc.Bytes(), []byte{','})
	}
	return n
}

func Stale(r io.Reader) byte {
	sc := bufio.NewScanner(r)
	sc.Scan()
	first := sc.Bytes()
	sc.Scan()
	return first[0] // want `uses a view from Bytes at line 151 after a call that may change its receiver`
}

func Fields(rd *ownerdep.Reader) byte {
	b := rd.Bytes()
	if rd.Len() == 0 || len(b) == 0 {
		return 0
	}
	x := b[0] // Len doesn't write, so b is still valid
	rd.Next()
	return x + b[0] // want `uses a view from Bytes at line 157 after a call that may change rd`
}

type Wrap struct{ r *ownerdep.Reader }

func (w *Wrap) Peek() []byte {
	return w.r.Bytes() // want `returns, without declaring constrain.Borrowed, a view from Bytes`
}

func (w *Wrap) PeekDeclared() []byte {
	constrain.Borrowed()
	return w.r.Bytes()
}

// Two loads of w.r name the same reader.
func (w *Wrap) Through() byte {
	b := w.r.Bytes()
	w.r.Next()
	if len(b) == 0 {
		return 0
	}
	return b[0] // want `uses a view from Bytes`
}

func Send(rd *ownerdep.Reader, ch chan []byte) {
	ch <- rd.Bytes() // want `sends a view from Bytes`
}

func Buffer() byte {
	var buf bytes.Buffer
	buf.WriteString("ab")
	b := buf.Bytes()
	buf.WriteString("c")
	return b[0] // want `uses a view from Bytes`
}

func Trusted(p *ownerdep.Pool) byte {
	constrain.Trusted("the pool keeps nothing")
	b := append(p.Get(), 1)
	p.Put(b)
	return b[0]
}

// Nothing changes buf after its view is kept.
func Encode(x byte) []byte {
	var buf bytes.Buffer
	buf.WriteByte(x)
	return buf.Bytes()
}

type Msg struct{ body []byte }

func Build(x byte) Msg {
	var buf bytes.Buffer
	buf.WriteByte(x)
	m := Msg{body: buf.Bytes()}
	return m
}

func BuildThenWrite(x byte) *Msg {
	var buf bytes.Buffer
	buf.WriteByte(x)
	m := &Msg{body: buf.Bytes()} // want `stores a view from Bytes`
	buf.WriteByte(x)
	return m
}

var shared *bytes.Buffer

// Once buf escapes, other code can change it.
func Escaped(x byte) []byte {
	var buf bytes.Buffer
	shared = &buf
	buf.WriteByte(x)
	return buf.Bytes() // want `returns, without declaring constrain.Borrowed, a view from Bytes`
}

var ints sync.Pool

// Each Put boxes a new copy of 1.
func Boxed() {
	for range 3 {
		ints.Put(1)
		ints.Put("c")
	}
}

type Lexer struct {
	rd   *ownerdep.Reader
	keep []byte
	n    int
}

// Storing next to rd leaves rd as it was.
func (l *Lexer) Token() byte {
	b := l.rd.Bytes()
	l.keep = nil
	l.n++
	if len(b) == 0 {
		return 0
	}
	return b[0]
}

func (l *Lexer) Advance(b []byte) { l.n++ }

// A call handed l can change what l holds.
func (l *Lexer) Through() byte {
	b := l.rd.Bytes()
	l.Advance(nil)
	if len(b) == 0 {
		return 0
	}
	return b[0] // want `uses a view from Bytes`
}

type Ring struct {
	buf  []byte
	head int
}

func (r *Ring) Front() []byte {
	constrain.Borrowed()
	return r.buf[r.head:]
}

// A Borrowed method may change its receiver's bookkeeping before it hands
// the view on.
func (r *Ring) Pop() []byte {
	constrain.Borrowed()
	b := r.Front()
	r.head++
	return b
}

func logf(format string, args ...any) {}

func Logged(rd *ownerdep.Reader) {
	logf("%s", rd.Bytes())
}

func Fresh(x byte) []byte {
	b := bytes.NewBuffer(nil)
	b.WriteByte(x)
	return b.Bytes()
}

func FreshReused(x byte) []byte {
	b := bytes.NewBuffer(nil)
	b.WriteByte(x)
	v := b.Bytes()
	b.WriteByte(x)
	return v // want `uses a view from Bytes`
}

// Each pass reads a new view into line, so the old one is let go.
func Reread(rd *bufio.Reader) int {
	line, err := rd.ReadSlice('\n')
	for err == bufio.ErrBufferFull {
		line, err = rd.ReadSlice('\n')
	}
	if len(line) == 0 {
		return 0
	}
	return int(line[0])
}

func KeepOld(rd *bufio.Reader) byte {
	line, _ := rd.ReadSlice('\n')
	prev := line
	for range 2 {
		line, _ = rd.ReadSlice('\n')
	}
	if len(prev) == 0 || len(line) == 0 {
		return 0
	}
	return prev[0] + line[0] // want `uses a view from ReadSlice at line 331`
}

// Each pass puts back the buffer it got last.
func Swap(p *ownerdep.Pool, n int) byte {
	b := p.Get()
	for range n {
		p.Put(b)
		b = p.Get()
	}
	return append(b, 1)[0]
}

func SwapLate(p *ownerdep.Pool, n int) byte {
	b := p.Get()
	for range n {
		p.Put(b)
		if n > 3 {
			b = p.Get()
		}
	}
	return append(b, 1)[0] // want `uses a value after passing it to Put`
}

type Frames struct{ br *bufio.Reader }

// Discard leaves Peek's view valid.
func (f *Frames) Read(n int) ([]byte, error) {
	constrain.Borrowed()
	p, err := f.br.Peek(n)
	f.br.Discard(len(p))
	if len(p) > 0 && p[0] == 0 {
		return nil, err
	}
	return p, err
}

// The deferred Discard runs after the last use.
func (f *Frames) Sum(n int) int {
	b, err := f.br.Peek(n)
	if err != nil {
		return 0
	}
	defer f.br.Discard(n)
	s := 0
	for _, x := range b {
		s += int(x)
	}
	return s
}

func PeekRead(br *bufio.Reader) byte {
	p, _ := br.Peek(1)
	br.ReadByte()
	if len(p) == 0 {
		return 0
	}
	return p[0] // want `uses a view from Peek`
}
