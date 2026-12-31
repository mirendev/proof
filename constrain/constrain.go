// Package constrain declares contracts that the proofvet analyzers check.
//
// A function states its contract as calls to this package at the start of its
// body, before any other statement:
//
//	func (v *Vec) At(i int) int {
//		constrain.Requires(func() bool { return 0 <= i && i < len(v.xs) })
//		constrain.NoBlock()
//		return v.xs[i]
//	}
//
// Every function here has an empty body, so a contract never runs. Predicates
// are closures rather than plain bool arguments because Go evaluates an
// argument even when the callee ignores it: Requires(i < len(v.xs)) would
// dereference v at run time and could panic. A closure that is never called
// compiles to nothing at the call site.
//
// Built with the proofcheck tag, as in go test -tags proofcheck ./..., the
// clauses that hold on entry check themselves and panic when they don't:
// Requires and Assume call their predicate, and Holds, HoldsRead, Releases
// and ReleasesRead check that someone holds the lock. Tests then exercise the
// facts that proofs take without proof, such as each Assume and the Requires
// of Trusted functions. Ensures and Where can't be checked this way.
package constrain

import (
	"context"
	"sync"
)

// Ensures states a postcondition. F is a func whose parameters match the
// function's results and which returns bool, such as func(n int, err error) bool.
func Ensures[F any](F) {}

// NoBlock states that the function never blocks: no channel operation that can
// wait, no lock acquisition, no IO, and only calls to functions that are NoBlock.
func NoBlock() {}

// NoLock states that the function acquires no lock that has a LockLevel,
// itself or through what it calls, so a caller may call it while holding any
// leveled lock without breaking the lock order. Unlike NoBlock, it may block,
// as on IO. NoBlock implies it. Method and Func can promise it, as in
// constrain.Method(f.Sync, constrain.NoLock).
func NoLock() {}

// NoPanic states that the function never panics: no call to panic and only
// calls to functions that are NoPanic. Implicit panics, such as an index out of
// range, are discharged by the bounds pass.
func NoPanic() {}

// NoAlloc states that the function never allocates on the heap and only calls
// functions that are NoAlloc.
func NoAlloc() {}

// NoWrite states that the function never writes memory that existed before
// the call, never synchronizes with another goroutine, and only calls functions
// that are NoWrite. Callers keep what they know about fields across the call.
func NoWrite() {}

// Trusted states that the function meets its contract without the analyzers
// checking its body. The reason is printed with the other assumptions.
func Trusted(reason string) {}

// GuardedBy states that a field is only read or written while the lock is
// held, and only written while it is held exclusively. It goes in a func _()
// block in the type's package, which never runs:
//
//	func _() {
//		var c Counter
//		constrain.GuardedBy(&c.n, &c.mu)
//	}
//
// When the type holds a pointer to a lock that it shares with other values,
// pass that field instead of an address: constrain.GuardedBy(&s.n, s.mu).
// The field must not be reassigned while the guarded field is in use.
func GuardedBy[F any, L sync.Mutex | sync.RWMutex](field *F, mu *L) {}

// LockLevel gives a lock a level, in a func _() block. While holding a lock,
// code may only acquire locks with lower levels, which rules out deadlock
// among leveled locks.
func LockLevel[L sync.Mutex | sync.RWMutex](mu *L, level int) {}

// Method gives an interface method effects, in a func _() block:
//
//	func _() {
//		var r Reader
//		constrain.Method(r.Read, constrain.NoBlock, constrain.NoPanic)
//	}
//
// A call through the interface may then rely on them, and every conversion of
// a concrete type to the interface must have a method that promises as much.
//
// In the interface's own package, the rule holds everywhere. For an interface
// of another package, such as io.Writer, it holds only in the package that
// states it: that package's calls rely on it and its conversions are
// checked, but implementations that other packages convert to the interface
// are trusted, and proofreport lists the rule.
func Method[F any](method F, effects ...func()) {}

// Func states the effects that a func-valued parameter promises, in the
// function's leading block:
//
//	func Each(xs []int, f func(int)) {
//		constrain.Func(f, constrain.NoBlock)
//		constrain.NoBlock()
//		...
//	}
//
// Calls through f may rely on them, and every caller must pass a function or
// closure that keeps them, which also means it can't pass nil.
//
// Scoped is the one promise in the other direction: the function calls f only
// before it returns and never keeps it. A closure passed to a Scoped parameter
// is checked under the locks its creator holds at the call:
//
//	func (m *Store) find(id string) bool {
//		constrain.Holds(func() *sync.Mutex { return &m.mu })
//		return Search(func(k string) bool { return m.items[k] }) // m.mu is held
//	}
func Func[F any](f F, effects ...func()) {}

// Scoped is the promise, given to Func, that a func parameter is called only
// during the call and never kept: not stored, captured by a closure, run with
// go, or passed where it might be.
func Scoped() {}

// Acquires states that the function returns holding a lock exclusively that
// the caller didn't hold, as a Lock wrapper does:
//
//	func (c *Counter) Lock() {
//		constrain.Acquires(func() *sync.Mutex { return &c.mu })
//		c.mu.Lock()
//	}
func Acquires[L sync.Mutex | sync.RWMutex](func() *L) {}

// AcquiresRead states that the function returns holding a sync.RWMutex's
// read lock that the caller didn't hold.
func AcquiresRead(func() *sync.RWMutex) {}

// Terminates states that every call returns: every loop has an integer that
// each pass moves the same way by at least 1 without wrapping, there is no
// recursion, every callee terminates, and there are no calls through
// interfaces or func values, which could call back. It includes NoBlock, since a wait can last forever.
func Terminates() {}

// NoOverflow states that no integer +, -, *, <<, unary minus or signed
// division in the function or its closures wraps, and that no conversion
// between integer types loses a value. It covers only the function's own
// code, not what it calls, so a hash that wraps on purpose can sit beside it.
func NoOverflow() {}

// A Capability is a kind of authority over the world outside the program,
// which a function reaches for itself rather than being handed: the real
// clock, file system, network, environment, randomness or processes.
type Capability uint8

const (
	// Clock reads or waits on the real clock, as time.Now, time.Sleep and
	// timers do.
	Clock Capability = 1 << iota
	// Fs uses files, including os.Stdin, os.Stdout and os.Stderr.
	Fs
	// Net uses the network, including DNS.
	Net
	// Env reads or changes the environment or os.Args.
	Env
	// Random reads randomness that no seed controls, as math/rand's
	// top-level functions and crypto/rand do.
	Random
	// Proc starts, signals, inspects or exits processes.
	Proc
)

// Needs lists the capabilities that the function may reach, itself or
// through what it calls; Needs() with none means it reaches none:
//
//	func (s *Store) Expire(now time.Time) {
//		constrain.Needs()
//		...
//	}
//
// It bounds ambient authority: static calls, package variables such as
// os.Stdout, functions used as values, and values the function converts to
// interfaces, which carry their methods' needs. A call through an interface
// or func value counts for nothing, since its caller chose the value, and
// that is how a simulation hands code a fake clock or file system.
//
// In a func _() block, Needs sets the default for every non-test function
// of the package and its variable initializers. A function's own Needs
// replaces it, including in test files.
func Needs(caps ...Capability) {}

// Cancelable states that the function stops waiting once ctx ends: every
// channel operation, select, sync.WaitGroup or sync.Cond wait and
// time.Sleep in it, in what it calls, and in the goroutines it starts,
// either can't wait or waits on ctx.Done(), or on the Done of a context
// derived from ctx with context.WithCancel and the like:
//
//	func (w *Watcher) Run(ctx context.Context) error {
//		constrain.Cancelable(ctx)
//		for {
//			select {
//			case ev := <-w.events:
//				select {
//				case w.results <- ev:
//				case <-ctx.Done():
//					return ctx.Err()
//				}
//			case <-ctx.Done():
//				return ctx.Err()
//			}
//		}
//	}
//
// A select may instead wait on a timer, such as time.After, which ends by
// itself, and a send into a channel this function made with room for every
// send can't wait. Waiting for a mutex is allowed; lock levels handle deadlock among
// locks. Calls through interfaces and func values are taken not to wait.
func Cancelable(ctx context.Context) {}

// Takes states that the function takes ownership of param, a parameter or
// the receiver of reference type, such as a buffer handed back to a pool:
//
//	func (p *BufPool) Put(b []byte) {
//		constrain.Takes(b)
//		...
//	}
//
// After a call, the caller must not use the argument again, or anything it
// sliced, converted or took the address of a field from, on any path. A
// function that passes one of its own parameters to such a call must declare
// Takes for it too. sync.Pool's Put takes its argument.
func Takes[T any](param T) {}

// Borrowed states that the method's slice, pointer and map results borrow
// from its receiver, as bufio.Scanner's Bytes does: they are valid only until
// the next call or store that may change the receiver. A caller must not use
// one after that, nor keep it past it by storing, sending, capturing or
// returning it; it copies what it keeps, as with bytes.Clone. A function that
// returns one must declare Borrowed too. Calls that promise NoWrite, such as
// another Bytes, don't end it.
func Borrowed() {}

// Fails lists the errors the function may return, as sentinel variables
// and as values of error types; Fails() with none means it never returns a
// non-nil error:
//
//	func (s *Store) Get(k string) ([]byte, error) {
//		constrain.Fails(ErrNotFound, (*CorruptError)(nil))
//		...
//	}
//
// Every non-nil error the function returns must be one of them, or wrap
// only them with fmt.Errorf's %w or errors.Join. An error from a callee
// counts as the callee's own set, which proofvet infers for every function,
// so an error from a call through an interface or func value, or from a
// parameter, has to be wrapped in one it lists, as in
// fmt.Errorf("%w: %v", ErrIO, err). In packages that import constrain, a
// test such as errors.Is(err, ErrConflict), errors.As or err == ErrConflict
// that can never be true for the errors err may hold is reported.
func Fails(errs ...error) {}

// MustRelease states that code which gets a value of a type must release
// it, in a func _() block in the type's package:
//
//	func _() {
//		var tx *Tx
//		constrain.MustRelease(tx.Commit, tx.Rollback)
//	}
//
// A function that gets one, from a call that hands it over or by making
// it, must on every path that returns call one of the methods, defer the
// call, return the value, or hand it on: store it, send it, start a
// goroutine with it, or pass it to a function that releases it on every
// path. On a path where the call that made it returned a non-nil error,
// or where the value is nil, there is nothing to release. Files, database
// rows, statements, transactions and connections, and network connections
// and listeners, follow the same rule, and so does errgroup.Group with
// Wait: a Group the function declares once Go or TryGo starts a goroutine
// on it, and one from errgroup.WithContext from the start.
func MustRelease(releases ...any) {}

// Where refines a named integer or string type, in a func _() block in the
// type's package:
//
//	type Index int
//
//	func _() {
//		constrain.Where(func(i Index) bool { return 0 <= i && i < 4096 })
//	}
//
// The predicate bounds the value, or a string's length, by constants, joined
// with &&. Every value of the type carries it, including fields, slice
// elements and results, so code that takes an Index needs no Requires. In
// return, every conversion to the type, constant of the type and arithmetic
// result of the type must prove it. The zero value must meet it, because Go
// makes zero values without a conversion.
func Where[T any](func(T) bool) {}
