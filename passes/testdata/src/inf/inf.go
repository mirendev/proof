// Package inf has no contracts except where a case needs one; effects.Infer
// infers what each body keeps.
package inf

import (
	"errors"
	"fmt"
	"slices"
	"sort"

	"b"
	"miren.dev/proof/constrain"
)

var (
	ch   chan int
	g    int
	keep func()
)

func Pure(n int) int { return n + 1 } // want Pure:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`

func Writes(n int) { g = n } // want Writes:`^inferred\(NoBlock\|NoPanic\|NoAlloc\)$`

// Callers come before their callees, so one pass in source order would get
// these wrong.
func CallsSender(n int) int { // want CallsSender:`^inferred\(NoAlloc\)$`
	send(n)
	return Pure(n)
}

func send(n int) { ch <- n } // want send:`^inferred\(NoAlloc\)$`

func CallsPure(n int) int { return Pure(n) + b.Id(n) } // want CallsPure:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`

func Allocates(xs []int) []int { return append(xs, 1) } // want Allocates:`^inferred\(NoBlock\|NoPanic\)$`

// A cycle keeps an effect only when nothing in it breaks the effect.
func even(n int) bool { // want even:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if n == 0 {
		return true
	}
	return odd(n - 1)
}

func odd(n int) bool { // want odd:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if n == 0 {
		return false
	}
	return even(n - 1)
}

func ping(n int) { // want ping:`^inferred\(NoAlloc\)$`
	if n > 0 {
		pong(n - 1)
	}
}

func pong(n int) { // want pong:`^inferred\(NoAlloc\)$`
	ch <- n
	ping(n)
}

func InClosure() { // want InClosure:`^inferred\(NoAlloc\)$`
	func() { ch <- 1 }()
}

type Shape interface{ Area() int }

// A call through an interface could reach anything, so nothing is inferred.
func Through(s Shape) int { return s.Area() }

type Box struct{ n int }

func (x Box) Get() int { return x.n } // want Get:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`

func First[T any](xs []T, d T) T { // want First:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if len(xs) == 0 {
		return d
	}
	return xs[0]
}

// A Trusted function's contract is what callers get.
func Trusted() int {
	constrain.Trusted("reviewed")
	return 1
}

// Scoped: a callback that is only called, or passed on to a Scoped
// parameter, is kept Scoped.
func Calls(f func()) { // want Calls:`^inferred\( func0=Scoped\)$`
	f()
	defer f()
}

func Sorts(xs []int, less func(i, j int) bool) { // want Sorts:`^inferred\( func1=Scoped\)$`
	sort.Slice(xs, less)
}

func Forwards(f func()) { // want Forwards:`^inferred\( func0=Scoped\)$`
	Calls(f)
}

func CallsIfSet(f func()) { // want CallsIfSet:`^inferred\( func0=Scoped\)$`
	if f != nil {
		f()
	}
}

// Passing f to a function, defined later, that keeps it loses Scoped.
func ForwardsToKeeper(f func()) { // want ForwardsToKeeper:`^inferred\(NoBlock\|NoPanic\|NoAlloc\)$`
	keeper(f)
}

func keeper(f func()) { keep = f } // want keeper:`^inferred\(NoBlock\|NoPanic\|NoAlloc\)$`

// Capturing f allocates a closure, which runs only when the caller calls
// it; the closure calls f through a captured variable, so its result gets
// nothing.
func Captures(f func()) func() { // want Captures:`^inferred\(NoBlock\|NoPanic\|NoWrite\)$`
	return func() { f() }
}

func Starts(f func()) { // want Starts:`^inferred\(NoBlock\|NoPanic\)$`
	go f()
}

// A function declared without a body is in assembly or linked from
// elsewhere, so nothing is inferred for it or for its callers.
func asm(n int) int

func CallsAsm(n int) int { return asm(n) }

// A closure that is only returned doesn't run in the function that makes
// it, so keysOf keeps everything but NoAlloc. Calling its result keeps
// everything apart from what yield does, since it calls yield only during
// the call.
func keysOf(m map[string]int) func(func(string) bool) { // want keysOf:`^inferred\(NoBlock\|NoPanic\|NoWrite res0=NoBlock\|NoPanic\|NoAlloc\|NoWrite\(func0=Scoped\)\)$`
	return func(yield func(string) bool) {
		for k := range m {
			if !yield(k) {
				return
			}
		}
	}
}

// Every return must give a closure whose call keeps the effect.
func either(b bool) func() { // want either:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite res0=NoAlloc\)$`
	if b {
		return func() { g++ }
	}
	return func() { ch <- 1 }
}

// A result that isn't always a closure of this function gets nothing.
func passThrough(f func()) func() { return f } // want passThrough:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`

// A closure that the function also calls runs in it.
func callsAndReturns() func() { // want callsAndReturns:`^inferred\(NoAlloc res0=NoAlloc\)$`
	f := func() { ch <- 1 }
	f()
	return f
}

// Ranging over a local iterator from this package uses its result fact.
func SumKeys(m map[string]int) int { // want SumKeys:`^inferred\(NoBlock\|NoWrite\)$`
	n := 0
	for k := range keysOf(m) {
		n += len(k)
	}
	return n
}

// What the loop body does counts: this one writes a global.
func WriteKeys(m map[string]int) { // want WriteKeys:`^inferred\(NoBlock\)$`
	for k := range keysOf(m) {
		g = len(k)
	}
}

// NoPanic also needs the prover: an index it can't bound loses NoPanic, and
// so do callers, even those that come first.
func CallsAt(xs []int) int { return at(xs, 0) } // want CallsAt:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func at(xs []int, i int) int { return xs[i] } // want at:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func AtOK(xs []int, i int) int { // want AtOK:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if i < 0 || i >= len(xs) {
		return 0
	}
	return xs[i]
}

// A Requires is assumed in the body and must be proved by each caller.
func atReq(xs []int, i int) int { // want atReq:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	return xs[i]
}

func CallsAtReq(xs []int) int { return atReq(xs, 0) } // want CallsAtReq:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func CallsAtReqOK(xs []int) int { // want CallsAtReqOK:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if len(xs) == 0 {
		return 0
	}
	return atReq(xs, 0)
}

// A closure that runs in the function is proved with it; one that is only
// returned is proved for its result.
func InlineAt(xs []int) int { // want InlineAt:`^inferred\(NoBlock\|NoWrite\)$`
	return func() int { return xs[0] }()
}

func indexer(xs []int) func(int) int { // want indexer:`^inferred\(NoBlock\|NoPanic\|NoWrite res0=NoBlock\|NoAlloc\|NoWrite\)$`
	return func(i int) int { return xs[i] }
}

// Comparing or hashing interfaces panics when the dynamic type isn't
// comparable, unless one side is nil or of a comparable type.
func Same(a, b any) bool { return a == b } // want Same:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func IsNil(err error) bool { return err == nil } // want IsNil:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`

func IsSeven(a any) bool { return a == 7 } // want IsSeven:`^inferred\(NoBlock\|NoPanic\|NoWrite\)$`

func Eq[T comparable](a, b T) bool { return a == b } // want Eq:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite comparable0\)$`

func Keyed(m map[any]int, k any) int { return m[k] } // want Keyed:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func GenericLookup[M ~map[K]V, K comparable, V any](m M, k K) V { return m[k] } // want GenericLookup:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite comparable1\)$`

func FindGeneric[S ~[]E, E comparable](s S, v E) int { // want FindGeneric:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite comparable1\)$`
	for i := range s {
		if s[i] == v {
			return i
		}
	}
	return -1
}

func CallsEqConcrete(a, b string) bool { return Eq(a, b) } // want CallsEqConcrete:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`

func CallsEqAny(a, b any) bool { return Eq(a, b) } // want CallsEqAny:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func CallsEqParam[U any, T comparable](_ U, a, b T) bool { return Eq(a, b) } // want CallsEqParam:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite comparable1\)$`

type Pair[A, B any] struct {
	a A
	b B
}

func CallsEqPair[A, B comparable](x, y Pair[A, B]) bool { return Eq(x, y) } // want CallsEqPair:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite comparable0 comparable1\)$`

func MixedAnyParam[T comparable](a, b struct { // want MixedAnyParam:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`
	x any
	y T
}) bool {
	return a == b
}

func CallsContainsParam[T comparable](xs []T, x T) bool { return slices.Contains(xs, x) } // want CallsContainsParam:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite comparable0\)$`

type BoxG[T comparable] struct{ v T }

func (b *BoxG[T]) Holds(x T) bool { return b.v == x } // want Holds:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0 comparable0\)$`

func CallsBoxGConcrete(b *BoxG[string], x string) bool { return b.Holds(x) } // want CallsBoxGConcrete:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0\)$`

func CallsBoxGAny(b *BoxG[any], x any) bool { return b.Holds(x) } // want CallsBoxGAny:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func GenericIsNil[T comparable](x T) bool { return any(x) == nil } // want GenericIsNil:`^inferred\(NoBlock\|NoPanic\|NoWrite\)$`

func GenericEqAny[T comparable](x T, y any) bool { return any(x) == y } // want GenericEqAny:`^inferred\(NoBlock\|NoPanic\|NoWrite comparable0\)$`

// A method that only dereferences its receiver keeps NoPanic when callers
// show the receiver isn't nil.
type Node struct {
	v    int
	next *Node
}

// Next comes first, so it is proved before Val needs anything, and must be
// proved again after.
func (n *Node) Next() int { return n.next.Val() } // want Next:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

func (n *Node) Val() int { return n.v } // want Val:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0\)$`

func (n *Node) SafeVal() int { // want SafeVal:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if n == nil {
		return 0
	}
	return n.v
}

func (n *Node) Chain() int { return n.Val() } // want Chain:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0\)$`

func (n *Node) Len() int { // want Len:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0 ensures\(0 <= r0\)\)$`
	if n.next == nil {
		return 1
	}
	return n.next.Len()
}

func UsesVal(n *Node) int { return n.Val() } // want UsesVal:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0\)$`

func UsesValOK(n *Node) int { // want UsesValOK:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if n == nil {
		return 0
	}
	return n.Val()
}

// The embedded pointer may be nil.
type Outer struct{ *Node }

func UsesPromoted(o Outer) int { return o.Val() } // want UsesPromoted:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

// Any pointer parameter can be assumed not nil, and only those the body
// needs are kept.
func OnlyFirst(a, b *Node) int { return a.v } // want OnlyFirst:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0\)$`

func Both(a, b *Node) int { return a.v + b.v } // want Both:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0 nonnil1\)$`

func Second(a, b *Node) int { // want Second:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil1\)$`
	if a == nil {
		return 0
	}
	return a.v + b.v
}

func (n *Node) Add(m *Node) int { return n.v + m.v } // want Add:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0 nonnil1\)$`

// Callers prove each argument the callee needs, by position.
func CallsSecond(a *Node) int { return Second(nil, a) } // want CallsSecond:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite nonnil0\)$`

func CallsBothNil(a *Node) int { return Both(a, nil) } // want CallsBothNil:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

// A precondition about a field can't be stated, so nothing is assumed.
func ViaField(o Outer) int { return o.Node.v } // want ViaField:`^inferred\(NoBlock\|NoAlloc\|NoWrite\)$`

// Ensures: each function keeps the candidate postconditions that every
// return meets. With an empty xs, clamp returns 0 or -1, so neither
// 0 <= r0 nor r0 < len(xs) holds.
func clamp(xs []int, i int) int { // want clamp:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite ensures\(r0 <= len\(xs\)\)\)$`
	if i < 0 {
		return 0
	}
	if i >= len(xs) {
		return len(xs) - 1
	}
	return i
}

func find(xs []int, v int) int { // want find:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite ensures\(r0 < len\(xs\); r0 == -1 \|\| 0 <= r0 && r0 < len\(xs\)\)\)$`
	for i, x := range xs {
		if x == v {
			return i
		}
	}
	return -1
}

// A caller proves its index from find's postcondition.
func UseFind(xs []int) int { // want UseFind:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if i := find(xs, 3); i >= 0 {
		return xs[i]
	}
	return 0
}

// A bool result guards what holds when it is true.
func lookup(xs []int, k int) (int, bool) { // want lookup:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite ensures\(r0 < len\(xs\); r0 == -1 \|\| 0 <= r0 && r0 < len\(xs\); !r1 \|\| 0 <= r0; !r1 \|\| r0 <= k\)\)$`
	if k < 0 || k >= len(xs) {
		return -1, false
	}
	return k, true
}

func UseLookup(xs []int, k int) int { // want UseLookup:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if i, ok := lookup(xs, k); ok {
		return xs[i]
	}
	return 0
}

// evenLen breaks 0 <= r0. Callees come first, so oddLen is checked first,
// assuming evenLen keeps it, and loses it when checked again.
func evenLen(n int) int { // want evenLen:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if n <= 0 {
		return -1
	}
	return oddLen(n - 1)
}

func oddLen(n int) int { // want oddLen:`^inferred\(NoBlock\|NoPanic\|NoAlloc\|NoWrite\)$`
	if n <= 0 {
		return 0
	}
	return evenLen(n - 1)
}

// A deferred call may change the results after the return.
func deferred() (n int) { // want deferred:`^inferred\(NoBlock\|NoPanic\|NoWrite\)$`
	defer func() { n = -1 }()
	return 0
}

// Results that are fresh allocations aren't nil, without the prover.
func fresh() *Node { return &Node{} } // want fresh:`^inferred\(NoBlock\|NoPanic\|NoWrite ensures\(r0 != nil\)\)$`

func checkErrNew(ok bool) (int, error) { // want checkErrNew:`^inferred\(NoBlock\|NoPanic\|NoWrite ensures\(r1 != nil \|\| 0 <= r0\)\)$`
	if !ok {
		return -1, errors.New("bad")
	}
	return 1, nil
}

func checkErrorf(ok bool) (int, error) { // want checkErrorf:`^inferred\( ensures\(r1 != nil \|\| 0 <= r0\)\)$`
	if !ok {
		return -1, fmt.Errorf("bad: %v", ok)
	}
	return 1, nil
}

func newErr(n int) error { return fmt.Errorf("bad: %d", n) } // want newErr:`^inferred\( ensures\(r0 != nil\)\)$`

// An error result that can be nil gets no ensures.
func maybeErr(ok bool) error { // want maybeErr:`^inferred\(NoBlock\|NoPanic\|NoWrite\)$`
	if ok {
		return nil
	}
	return errors.New("bad")
}
