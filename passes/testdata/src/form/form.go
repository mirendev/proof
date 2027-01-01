package form

import (
	"errors"
	"io"
	"io/fs"
	"strings"
	"sync"

	"miren.dev/proof/constrain"
)

func f() bool { return true }

var ok = func() bool { return true }

func Remainders(xs []int, i, k int) { // want Remainders:`requires=1`
	constrain.Requires(func() bool { return len(xs)%32 == 8 && (i+3)%4 == -1 })
	constrain.Requires(func() bool { return i%k == 0 })   // want `a remainder needs a constant divisor`
	constrain.Requires(func() bool { return i%4 != 0 })   // want `can state only that a remainder equals a constant`
	constrain.Requires(func() bool { return i%1 == 0 })   // want `a divisor of at least 2`
	constrain.Requires(func() bool { return i%4 == 4 })   // want `a divisor of at least 2 and a result it can take`
	constrain.Requires(func() bool { return i%4 == k })   // want `a constant on the other side`
	constrain.Requires(func() bool { return i*2%4 == 0 }) // want `outside the provable fragment`
}

func Misplaced() {
	x := 1
	constrain.NoBlock() // want `must be in the leading block`
	_ = x
}

func Predicates(xs []int, i int) (n int, err error) { // want Predicates:`requires=1`
	constrain.Requires(ok)                         // want `must be a function literal`
	constrain.Requires(func() bool { return f() }) // want `may only use operators`
	constrain.Requires(func() bool { return int64(i) < int64(len(xs)) })
	constrain.Requires(func() bool { x := i > 0; return x }) // want `single return statement`
	constrain.Ensures(func(n int) bool { return n >= 0 })    // want `takes \(n int\), want the function's results`
	constrain.Ensures(func(n int, err error) bool { return err != nil || n >= 0 })
	constrain.Ensures(func(m int, err error) bool { return err == nil && m >= 0 && m < len(xs) })
	constrain.Trusted("") // want `constant, non-empty reason`
	constrain.Assume(func() bool { return i >= 0 })
	return 0, nil
}

func InClosure() {
	_ = func() {
		constrain.NoBlock() // want `must be in the leading block`
	}
}

func Later(i int) { // want Later:`contract\(NoBlock`
	constrain.NoBlock()
	i++
	constrain.Assume(func() bool { return i > 0 })
}

type T struct {
	xs   []int
	next *T
	E
}

type E struct{ n int }

func (T) M() int { return 0 }

func (t *T) Pure() int { // want Pure:`contract\(NoBlock\|NoPanic\|NoWrite\|Terminates `
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return len(t.xs)
}

func (t *T) Arg(i int) int { // want Arg:`contract\(NoBlock\|NoPanic\|NoWrite\|Terminates `
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return i
}

func (t *T) Has(k string) int { // want Has:`contract\(NoBlock\|NoPanic\|NoWrite\|Terminates `
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return len(k)
}

func (t *T) Any(x any) int { // want Any:`contract\(NoBlock\|NoPanic\|NoWrite\|Terminates `
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return 0
}

func (e E) Size() int { // want Size:`contract\(NoBlock\|NoPanic\|NoWrite\|Terminates `
	constrain.NoWrite()
	constrain.NoPanic()
	constrain.Terminates()
	return e.n
}

func Calls(t *T, v T, i int, c Count) { // want Calls:`requires=4`
	constrain.Requires(func() bool { return t.Pure() > 0 && t.E.Size() >= 0 })
	constrain.Requires(func() bool { return t.Arg(1) > t.Arg(i) && t.Has("k") >= 0 })
	constrain.Requires(func() bool { return t.Arg(i+1) > 0 })
	constrain.Requires(func() bool { return t.Arg(len(t.xs)) > 0 }) // want `an argument must be a constant or a value, plus or minus a constant for an integer`
	constrain.Requires(func() bool { return t.Arg(i*2) > 0 })       // want `an argument must be a constant or a value`
	constrain.Requires(func() bool { return t.Arg(int(c)) > 0 })
	constrain.Requires(func() bool { return t.Any(i) > 0 }) // want `pass an argument of the parameter's type, any`
	constrain.Requires(func() bool { return t.Size() > 0 }) // want `call Size on the embedded field that declares it`
	constrain.Requires(func() bool { return v.Pure() > 0 }) // want `Pure has a pointer receiver, so call it on a pointer`
}

func _() {
	constrain.Where(func(c Count) bool { return c < Count(limit()) }) // want `may only use operators`
}

type Count int

func limit() int { return 3 }

func (t *T) Fragment(a, b int, u uint8, w uint64, s string) { // want Fragment:`requires=9`
	constrain.Requires(func() bool { return t != nil && 0 <= a && a+1 < len(t.xs) })
	constrain.Requires(func() bool { return a+1 <= b-2 && len(s) == 3 })
	constrain.Requires(func() bool { return int(u) < b })
	constrain.Requires(func() bool { return int8(a) < 3 })  // want `may change the value`
	constrain.Requires(func() bool { return int64(w) < 3 }) // want `may change the value`
	constrain.Requires(func() bool { return a*2 < b })      // want `a \* 2 is outside`
	constrain.Requires(func() bool { return a != b })
	constrain.Requires(func() bool { return t != nil })
	constrain.Requires(func() bool { return uint64(u) <= w })
	constrain.Requires(func() bool { return t.next != nil && t.next.n < len((*t).next.xs) })
	constrain.Requires(func() bool { return t.E.n == t.n })
	constrain.Requires(func() bool { return t.M() > 0 })         // want `M can be called in a predicate only if it promises NoWrite, NoPanic and Terminates`
	constrain.Requires(func() bool { return len(t.xs[1:]) > 0 }) // want `t.xs\[1:\] is outside`
	constrain.Requires(func() bool { return 1 > 2 })             // want `always false`
}

func Assumes(xs []int) {
	n := len(xs)
	constrain.Assume(func() bool { return n > 0 && len(xs) == n })
	constrain.Assume(func() bool { return n > global }) // want `may not mention global`
}

var global int
var globalMu *sync.Mutex

type Locked struct { // want Locked:`types\(guards=1 levels=0\)`
	mu  sync.Mutex
	n   int
	p   *Locked
	not int
}

func _() {
	var l Locked
	var other Locked
	constrain.GuardedBy(&l.n, &l.mu)
	constrain.GuardedBy(&l.n, &other.mu) // want `needs a lock in the same variable`
	constrain.LockLevel(&l.mu, -1)       // want `constant level of at least 0`
	constrain.LockLevel(&l.p.mu, 1)      // want `can't follow a pointer`
	constrain.GuardedBy(&global, &l.mu)  // want `needs the address of a field of a variable declared in this block`
	constrain.GuardedBy(&l.n, globalMu)  // want `needs the address of a field of a variable declared in this block`
	constrain.NoBlock()                  // want `may only declare variables`
}

func (l *Locked) Held() { // want Held:`holds=1`
	constrain.Holds(func() *sync.Mutex { return &l.mu })
	constrain.Holds(func() *sync.Mutex { return &l.p.mu }) // want `not a lock in the struct that l points to`
	constrain.Holds(func() *sync.Mutex { return nil })     // want `returns the address of a lock`
	constrain.GuardedBy(&l.n, &l.mu)                       // want `belongs in a func _\(\) block`
}

type Iface interface {
	M() // want M:`contract\(NoBlock`
}

func noop() {}

func _() {
	var i Iface
	var l Locked
	var w interface{ Write([]byte) (int, error) }
	constrain.Method(i.M, constrain.NoBlock, noop) // want `takes effects such as constrain.NoBlock`
	constrain.Method(l.Held, constrain.NoBlock)    // want `needs a method of a variable of interface type`
	constrain.Method(w.Write, constrain.NoBlock)   // want `needs a named interface type`
}

type Ender interface {
	End() // want End:`contract\(NoBlock`
}

func _() {
	var e Ender
	constrain.Method(e.End, constrain.NoBlock, constrain.Terminates) // want `constrain.Method can't promise Terminates, because a call through it could recurse`
	constrain.Method(e.End, constrain.NoOverflow)                    // want `constrain.Method can't promise NoOverflow, which describes only a function's own arithmetic`
}

func Funcs(f func(), n int) { // want Funcs:`func0=NoBlock`
	constrain.Func(f, constrain.NoBlock, constrain.Terminates) // want `constrain.Func can't promise Terminates`
	constrain.Func(n, constrain.NoBlock)                       // want `needs a parameter of func type, and n is int`
	constrain.Func(noop, constrain.NoBlock)                    // want `constrain.Func needs a parameter`
	constrain.Func(f, noop)                                    // want `takes effects such as constrain.NoBlock`
}

func (l *Locked) Wraps() { // want Wraps:`holds=1`
	constrain.Acquires(func() *sync.Mutex { return &l.mu })
	constrain.Releases(func() *sync.Mutex { return &l.mu }) // want `repeats a clause about l.mu`
	constrain.Releases(func() *sync.Mutex { return nil })   // want `constrain.Releases needs a function that returns the address of a lock`
}

func Bools(ok bool, t *T, xs []int) (found bool) { // want Bools:`requires=3`
	constrain.Requires(func() bool { return !ok || len(xs) > 0 })
	constrain.Requires(func() bool { return !(t == nil || t.n > len(xs)) })
	constrain.Requires(func() bool { return ok && !!ok })
	constrain.Requires(func() bool { return ok == true }) // want `ok is outside the provable fragment`
	constrain.Requires(func() bool { return !(1 < 2) })   // want `always false`
	constrain.Ensures(func(found bool) bool { return found || !ok })
	return ok
}

func ScopedForm(f func()) { // want ScopedForm:`func0=Scoped`
	constrain.Func(f, constrain.Scoped)
	constrain.Scoped() // want `constrain.Scoped is a promise about a func parameter`
}

type Sink interface {
	Put() // want Put:`contract\(NoBlock`
}

func _() {
	var s Sink
	constrain.Method(s.Put, constrain.NoBlock, constrain.Scoped) // want `constrain.Method can't promise Scoped`
}

type Color int

const (
	Red Color = iota
	Blue
)

// What stringer generates: not a contract block, so it's left alone.
func _() {
	var x [1]struct{}
	_ = x[Red-0]
	_ = x[Blue-1]
}

type Month int

type Level int // want Level:`where=0 <= l && l <= 10`

type Pair struct{ a, b int }

type Label string

func _() {
	constrain.Where(func(m Month) bool { return 1 <= m && m <= 12 }) // want `the zero value of Month doesn't meet 1 <= m && m <= 12`
	constrain.Where(func(l Level) bool { return l < 0 || l > 10 })   // want `needs bounds by constants on the value`
	constrain.Where(func(l Level) bool { return 0 <= l && l <= 10 }) // the one Where for Level
	constrain.Where(func(l Level) bool { return l <= 20 })           // want `Level already has a constrain.Where`
	constrain.Where(func(p Pair) bool { return p.a <= p.b })         // want `refines integer and string types, and Pair is struct`
	constrain.Where(func(n int) bool { return n >= 0 })              // want `needs a named type declared in this package`
	constrain.Where(func(s Label) bool { return s < "m" })           // want `outside the provable fragment`
}

func WhereInBody() { // want WhereInBody:`requires=0`
	constrain.Where(func(l Level) bool { return l <= 3 }) // want `constrain.Where belongs in a func _\(\) block`
}

func NeedsVariable(c constrain.Capability) { // want NeedsVariable:`needs=nothing`
	constrain.Needs(c) // want `constrain.Needs takes constant capabilities`
}

func NeedsSpread(cs []constrain.Capability) { // want NeedsSpread:`needs=nothing`
	constrain.Needs(cs...) // want `constrain.Needs takes constant capabilities`
}

func NeedsTwo() { // want NeedsTwo:`needs=Clock\|Fs`
	constrain.Needs(constrain.Clock | constrain.Fs)
}

func CancelableNotContext(n int) { // want CancelableNotContext:`requires=0\)`
	constrain.Cancelable(nil) // want `constrain.Cancelable needs a parameter of type context.Context`
}

type Handle struct{}

func (*Handle) Close() error { return nil }
func (*Handle) Free()        {}

func _() {
	var h *Handle
	var g *Handle
	constrain.MustRelease(h.Close, g.Free) // want `constrain.MustRelease needs methods of one variable declared in this block`
	var s strings.Builder
	constrain.MustRelease(s.Reset) // want `constrain.MustRelease needs a type declared in this package`
	constrain.MustRelease()        // want `constrain.MustRelease needs at least one method`
}

func Owns(b []byte, n int, m map[int]int, s string) []byte { // want Owns:`takes=\[0 2\]`
	constrain.Takes(b)
	constrain.Takes(m)
	constrain.Takes(b)      // want `constrain.Takes names b twice`
	constrain.Takes(n)      // want `needs a parameter of pointer, slice, map, channel or interface type, and n is int`
	constrain.Takes(global) // want `constrain.Takes needs a parameter or the receiver`
	constrain.Borrowed()    // want `constrain.Borrowed needs a method`
	return b
}

func (t *T) View() []int { // want View:`borrowed`
	constrain.Borrowed()
	return t.xs
}

func (t *T) Count() (int, string) { // want Count:`contract\( trusted=""`
	constrain.Borrowed() // want `needs a result of slice, pointer or map type`
	return 0, ""
}

var ErrGone = errors.New("gone")

type BadError struct{}

func (BadError) Error() string { return "bad" }

func Lookup(k string) (int, error) { // want Lookup:`fails=\[form.BadError form.ErrGone io.EOF \*fs.PathError\]`
	constrain.Fails(ErrGone, BadError{}, (*fs.PathError)(nil), io.EOF)
	return 0, nil
}

func Never() error { // want Never:`fails=\[\]`
	constrain.Fails()
	return nil
}

func FailsBad(err error) (int, error) { // want FailsBad:`fails=\[form.ErrGone\]`
	constrain.Fails(ErrGone, ErrGone) // want `constrain.Fails lists form.ErrGone twice`
	constrain.Fails(err)              // want `already has a constrain.Fails`
	return 0, nil
}

func FailsArg(err error) error { // want FailsArg:`fails=\[\]`
	constrain.Fails(err, errors.New("x")) // want `needs sentinel variables` `needs sentinel variables`
	return nil
}

func FailsNoError() int { // want FailsNoError:`contract\( trusted=""`
	constrain.Fails() // want `needs a function whose last result is an error`
	return 0
}
