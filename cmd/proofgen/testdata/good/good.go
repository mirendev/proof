// Package good keeps its contracts, so its generated tests pass.
package good

import (
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"time"

	"miren.dev/proof/constrain"
)

type Slot int

func _() {
	constrain.Where(func(s Slot) bool { return 0 <= s && s < 64 })
}

func Prefix(xs []int, n int) []int {
	constrain.Requires(func() bool { return 0 <= n && n <= len(xs) })
	constrain.Ensures(func(r []int) bool { return len(r) == n })
	constrain.NoPanic()
	return xs[:n]
}

func Clamp(x int) int {
	constrain.Ensures(func(r int) bool { return r <= 10 })
	if x > 10 {
		return 10
	}
	return x
}

// Next relies on its parameter's Where, which the test meets.
func Next(s Slot) Slot {
	constrain.Ensures(func(r Slot) bool { return r != s })
	constrain.NoPanic()
	if s == 63 {
		return 0
	}
	return s + 1
}

func (s Slot) Double() int {
	constrain.Ensures(func(n int) bool { return 0 <= n && n < 128 })
	return int(s) * 2
}

// Head names one result and ignores the other.
func Head(s string) (byte, error) {
	constrain.Requires(func() bool { return len(s) > 0 })
	constrain.Ensures(func(_ byte, err error) bool { return err == nil })
	return s[0], nil
}

// Half panics on a short input without promising NoPanic, which the test
// allows.
func Half(b []byte, d time.Duration) time.Duration {
	constrain.Ensures(func(r time.Duration) bool { return r <= math.MaxInt64 })
	_ = b[1]
	return d / 2
}

type Box struct{ n int }

// Get can't be tested: proofgen can't build a *Box.
func (b *Box) Get() int {
	constrain.Ensures(func(n int) bool { return n == b.n })
	return b.n
}

// Drain can't be tested: proofgen can't fuzz a channel.
func Drain(ch chan int) int {
	constrain.Ensures(func(n int) bool { return n >= 0 })
	return 0
}

type Counter struct{ n, max int }

// NewCounter is the constructor proofgen picks for Counter's methods. Its
// Requires and its error each skip an input.
func NewCounter(max int) (*Counter, error) {
	constrain.Requires(func() bool { return max > 0 })
	if max > 1000 {
		return nil, errors.New("too big")
	}
	return &Counter{max: max}, nil
}

// OtherCounter would also build one, but NewCounter comes first.
func OtherCounter(max uint8) *Counter { return &Counter{max: -1} }

func (c *Counter) Inc() int {
	constrain.Ensures(func(n int) bool { return 0 < n && n <= c.max })
	if c.n < c.max {
		c.n++
	}
	return c.n
}

// Max has a value receiver, which the test makes from *Counter.
func (c Counter) Max() int {
	constrain.Ensures(func(r int) bool { return 0 < r && r <= 1000 })
	return c.max
}

type Window struct{ lo, hi int }

// MakeWindow returns a value, and Width's receiver points to it.
func MakeWindow(lo, hi int8) Window {
	constrain.Requires(func() bool { return lo <= hi })
	return Window{int(lo), int(hi)}
}

func (w *Window) Width() int {
	constrain.Ensures(func(n int) bool { return 0 <= n && n <= 255 })
	return w.hi - w.lo
}

type Fragile struct{ n int }

// NewFragile panics on a negative n, which skips the input rather than
// failing Get's NoPanic.
func NewFragile(n int) *Fragile {
	if n < 0 {
		panic("negative")
	}
	return &Fragile{n}
}

func (f *Fragile) Get() int {
	constrain.Ensures(func(r int) bool { return r >= 0 })
	constrain.NoPanic()
	return f.n
}

// Break panics on 0, which a script calling it skips rather than failing
// Get's NoPanic.
func (f *Fragile) Break(n int) {
	if n == 0 {
		panic("zero")
	}
	f.n = n & 0xff
}

var (
	ErrMissing = errors.New("missing")
	ErrUnused  = errors.New("unused")
)

type CodeError struct{ Code int }

func (e *CodeError) Error() string { return fmt.Sprintf("code %d", e.Code) }

type TagError struct{ Tag string }

func (e TagError) Error() string { return e.Tag }

// Lookup exercises sentinels, %w wrapping, pointer and value error types,
// errors.Join of allowed kinds, and %v formatting of an unlisted cause.
func Lookup(k int) (int, error) {
	constrain.Requires(func() bool { return k <= 3 })
	constrain.Fails(ErrMissing, (*CodeError)(nil), TagError{}, io.EOF)
	switch {
	case k == -1:
		return 0, fmt.Errorf("lookup %d: %w", k, ErrMissing)
	case k == 0:
		return 0, &CodeError{Code: k}
	case k == 1:
		return 0, TagError{Tag: "one"}
	case k == 2:
		return 0, errors.Join(ErrMissing, &CodeError{Code: k})
	case k == 3:
		return 0, fmt.Errorf("%w: %v", io.EOF, errors.New("unlisted"))
	}
	return k, nil
}

// OpenPath returns a listed wrapper type whose inner error is unlisted;
// matching *fs.PathError stops before unwrapping it.
func OpenPath(s string) error {
	constrain.Fails((*fs.PathError)(nil))
	return &fs.PathError{Op: "open", Path: s, Err: errors.New("unlisted")}
}

type customIsErr struct{}

func (customIsErr) Error() string        { return "custom is" }
func (customIsErr) Is(target error) bool { return target == ErrMissing }

type customAsErr struct{}

func (customAsErr) Error() string { return "custom as" }
func (customAsErr) As(target any) bool {
	if p, ok := target.(**CodeError); ok {
		*p = &CodeError{Code: 9}
		return true
	}
	return false
}

// AliasErr combines Ensures and Fails, matches via custom Is and As, and
// lists ErrUnused to verify proofvet doesn't flag the generated test.
func AliasErr(n int) (int, error) {
	constrain.Ensures(func(r int, err error) bool { return err != nil || r == n })
	constrain.Fails(ErrMissing, ErrUnused, (*CodeError)(nil))
	if n < 0 {
		return 0, customIsErr{}
	}
	if n == 0 {
		return 0, customAsErr{}
	}
	return n, nil
}

func AlwaysOK(x int) error {
	constrain.Fails()
	return nil
}

// Mode has a Where with typed constants of Mode itself.
type Mode uint8

const (
	ModeA Mode = iota
	ModeB
)

func _() {
	constrain.Where(func(m Mode) bool { return ModeA <= m && m <= ModeB })
}

type Key [16]byte

func NewKey(b []byte) Key {
	var k Key
	copy(k[:], b)
	return k
}

func (k *Key) Set(b []byte) {
	constrain.Requires(func() bool { return k != nil })
	copy(k[:], b)
}

type strErr string

func (e strErr) Error() string { return string(e) }

// ValueMethod has a value receiver while Key also has a pointer method with
// a nil check, takes a Mode with typed-constant Where and a [16]byte Key,
// and declares a string error type in Fails.
func (k Key) Check(m Mode, other Key) error {
	constrain.Fails(strErr(""))
	if m == ModeB && k == other {
		return strErr("same")
	}
	return nil
}

// Generate declares side-effecting capabilities, so proofgen skips it.
func Generate(version int, namespace, name string) (string, error) {
	constrain.Needs(constrain.Clock, constrain.Random, constrain.Net, constrain.Proc)
	constrain.Ensures(func(_ string, err error) bool { return err != nil || (1 <= version && version <= 7) })
	return "", ErrMissing
}

// PureNeeds declares an empty Needs(), so proofgen still tests it.
func PureNeeds(x int) int {
	constrain.Needs()
	constrain.Ensures(func(r int) bool { return r <= 10 })
	return min(x, 10)
}

type DiskStore struct{ n int }

func NewDiskStore(path string) *DiskStore {
	constrain.Needs(constrain.Fs)
	return &DiskStore{n: 1}
}

func MakeDiskStore(chan int) *DiskStore { return &DiskStore{} }

func (d *DiskStore) Count() int {
	constrain.Ensures(func(n int) bool { return n >= 0 })
	return d.n
}

var (
	dynCap  = constrain.Fs
	capList = []constrain.Capability{constrain.Net}
)

func MultiNeeds(x int) int {
	constrain.Needs(constrain.Fs)
	constrain.Needs(constrain.Net | constrain.Env)
	constrain.Ensures(func(r int) bool { return r >= 0 })
	return x
}

func DynNeeds(x int) int {
	constrain.Needs(dynCap)
	constrain.Ensures(func(r int) bool { return r >= 0 })
	return x
}

func SpreadNeeds(x int) int {
	constrain.Needs(capList...)
	constrain.Ensures(func(r int) bool { return r >= 0 })
	return x
}

func BadBitNeeds(x int) int {
	constrain.Needs(constrain.Capability(64))
	constrain.Ensures(func(r int) bool { return r >= 0 })
	return x
}

type Cache struct{ n int }

// NewCache and Flush declare Fs, so proofgen uses OpenCache and Bump instead;
// calling either impure one would break Size's Ensures.
func NewCache(path string) *Cache {
	constrain.Needs(constrain.Fs)
	return &Cache{n: -1}
}

func OpenCache() *Cache { return &Cache{} }

func (c *Cache) Flush(path string) {
	constrain.Needs(constrain.Fs)
	c.n = -1
}

func (c *Cache) Bump() { c.n++ }

func (c *Cache) Size() int {
	constrain.Ensures(func(n int) bool { return n >= 0 })
	return c.n
}
