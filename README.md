<picture>
  <source media="(prefers-color-scheme: dark)" srcset="doc/logo-dark.png">
  <source media="(prefers-color-scheme: light)" srcset="doc/logo-light.png">
  <img alt="Proof — Pinky promises, enforced by math." src="doc/logo-light.png" width="480">
</picture>

**Latest release: [v1.2.0 "Long Division"](https://github.com/mirendev/proof/releases/tag/v1.2.0)**, which proves `NoPanic` for binary parsers with remainder contracts such as `len(b)%32 == 0` and length-checked `encoding/binary` calls, and accepts more correct fan-out, context and locking code.

Proof checks contracts in Go programs. You state contracts at the top of a function with calls to the `constrain` package: what callers must establish, what the function guarantees, which locks it needs, and effects it never has, such as panicking or blocking. Then `proofvet` checks them under `go vet`. In ordinary builds the contract functions have empty bodies. The analyzers read the calls from the source.

```go
func At(xs []int, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	constrain.NoPanic()
	return xs[i]
}

func Last(xs []int) int {
	constrain.NoPanic()
	if len(xs) == 0 {
		return 0
	}
	return At(xs, len(xs)-1) // proved: the branch shows 0 <= len(xs)-1 < len(xs)
}
```

`go vet` passes contracts and inferred facts between packages and caches them. Check all the packages you own: using a dependency's facts doesn't mean you've checked every caller or every build of that dependency.

**A clean run means `proofvet` found no violations of the enabled checks in the selected build.** It doesn't certify the program. A package can have no contracts, a proof can rely on a false assumption, and the checker can miss bugs. Review [what the proofs trust](#what-a-proof-rests-on) and the [limits](#limits).

## Install

Use Go 1.27.5 or newer. In your module, pin the tools and `constrain` together. To try this in an empty directory, run `go mod init example.com/first` first.

```sh
version=v1.2.0
go install miren.dev/proof/cmd/...@"$version"
go get miren.dev/proof/constrain@"$version"
bin=$(go env GOBIN)
bin=${bin:-$(go env GOPATH)/bin}
export PATH="$bin:$PATH"
```

## Check your first contract

In the new module, save this as `first.go`:

```go
package first

func First(xs []int) int { return xs[0] }
```

Run the checker. It exits 0 even though `First(nil)` would panic: nothing asks it to check this index yet.

```sh
go vet -vettool="$bin/proofvet" ./...
```

Replace `first.go` with this version:

```go
package first

import "miren.dev/proof/constrain"

func First(xs []int) int {
	constrain.NoPanic()
	return xs[0]
}
```

Run the same command again. It exits 1 with `NoPanic: cannot prove the index is in range`. Even now, `proofreport ./...` exits 0: it audits the trusted base and doesn't check the promise.

If an empty slice should give zero, insert this guard after `constrain.NoPanic()`:

```go
if len(xs) == 0 {
	return 0
}
```

Both commands now exit 0. Keep both in CI and review the report, including `Trusted` functions and `Assume` facts.

```sh
go vet -vettool="$bin/proofvet" ./...
proofreport ./...
```

The first `constrain` import enables lock balance, resource release, ownership and impossible error checks throughout the package, including same-package tests under `go vet`. Other packages can still have obligations without importing `constrain`: for example, a caller must meet `At`'s `Requires` above.

To run those checks on code that doesn't import `constrain` yet, such as an existing codebase you want to scan for leaks, name its packages with `-checked`. It takes comma-separated import path patterns, where `...` matches anything, so the module's own packages are checked and its dependencies aren't:

```sh
go vet -vettool="$bin/proofvet" -checked="$(go list -m)/..." ./...
```

Add `-release`, `-locks`, `-owner` or `-fails` to run only that check, as in `go vet -vettool="$bin/proofvet" -release -checked=example.com/first/... ./...`. Your module doesn't need to require Proof for this.

Some findings carry a fix. For example, `go fix` can insert `defer f.Close()` after a file's error check or copy a kept view with `bytes.Clone`. The release check can report a leak without suggesting a fix: `log.New` keeps its writer, so closing the file when the constructor returns would break the logger. Use `-diff` to preview the edits:

```sh
go fix -fixtool="$bin/proofvet" -release -owner -checked="$(go list -m)/..." -diff ./...
```

## Use Proof with a coding agent

Proof ships with an agent workflow guide in [`doc/agents.md`](doc/agents.md) that covers how to choose contracts, handle findings, avoid common prover pitfalls, and surface real bugs instead of suppressing them.

To have a coding agent add Proof to one package in your module, point it at the guide with a prompt like this:

```text
Read https://github.com/mirendev/proof/blob/main/doc/agents.md (and the README for contract forms), then add Proof contracts to ./path/to/pkg. Start from invariants already stated in comments or names, report any real bugs you find separately, and list every Assume or Trusted you add with its reason. Run proofvet, proofreport, go test ./..., and go test -tags proofcheck ./... before reporting done.
```

Once `miren.dev/proof` is in your `go.mod`, an agent can also read the guide directly from the local Go module cache without web access:

```sh
cat "$(go list -m -f '{{.Dir}}' miren.dev/proof)/doc/agents.md"
```

To keep contracts passing on future changes, add a short section to your repository's `AGENTS.md` (or `CLAUDE.md`):

```markdown
## Proof contracts

- Read Proof's agent guide (`$(go list -m -f '{{.Dir}}' miren.dev/proof)/doc/agents.md`) before adding or changing `constrain` contracts.
- Run `go vet -vettool="$(command -v proofvet)" ./...` and `go test ./...` after Go changes, using the pinned Proof version from `go.mod`.
- Run `proofreport ./...` when adding or changing contracts. Add `constrain.Assume` or `constrain.Trusted` only when a fact cannot be proved, explain why in the code, and call out every new entry for human review.
- Run `go test -tags proofcheck ./...` after adding `Assume`, `Trusted`, or lock contracts, and rerun `proofgen ./...` after changing `Ensures`, `Fails`, or `Trusted` `NoPanic` contracts.
```

When reviewing an agent's changes, read `proofreport ./...` alongside the diff. Every `Trusted` function and `Assume` is an unproved assumption you are accepting by hand, and a contract weakened just to silence a finding hides the invariant you wanted checked.

## Compatibility in v1

Starting with v1.0.0, v1 preserves the exported `miren.dev/proof/constrain` API, the documented contract forms and predicate meanings, and the `proofcheck` build tag. For example, the static checker interprets predicate arithmetic mathematically, while a predicate executed under `proofcheck` uses Go arithmetic. Removing a supported form or changing what it promises requires a new major version.

The supported commands take Go package patterns. `go vet -vettool=…` fails on findings or analysis errors. `proofreport` fails on loading, analysis or trusted-base errors; listing assumptions is a success. `proofgen` writes or refreshes fuzz tests, reports skips and fails on loading or generation errors. Diagnostic wording, report layout, inferred facts, generated source and the Go APIs under `passes/` are implementation details and may change.

Patch releases may correct missed violations, so a previously clean build can fail. Minor releases may also add checks or raise the minimum Go version. Release notes will explain new findings, changes to the Go requirement and how to migrate. CI tests Linux/amd64 with the Go version in [go.mod](go.mod), currently 1.27.5. Check other targets and build tags separately.

When upgrading, update the tools and dependency together, rerun both checks and compare the assumptions before accepting the new results. Changes to Go or your dependencies can also change what Proof infers. Keep ordinary `go vet` and tests in CI alongside Proof.

## Try the example

[`example/`](example) is a small module with two packages: `lib` declares contracts, and `app` relies on them. Every kind of contract appears at least once, and seven calls are wrong on purpose, each marked with a comment that says why.

```sh
cd example
go vet -vettool="$bin/proofvet" ./...
```

```text
app/app.go:45:15: reads r.items without holding r.mu
app/app.go:51:7: NoBlock: calls (*example/lib.Counter).Inc, which does not promise NoBlock
app/each.go:10:34: NoBlock: channel send may block and synchronizes
app/ring.go:19:19: cannot prove Peek's precondition 0 <= i && i < r.Len()
app/sink.go:25:7: NoBlock: converts example/app.Chan to example/lib.Sink, but (example/app.Chan).Record does not promise NoBlock
app/sum.go:20:19: cannot prove At's precondition 0 <= i && i < len(xs)
app/term.go:13:32: Terminates: calls example/lib.Count, which does not promise Terminates
```

[`example/tickets`](example/tickets) pairs Proof with a [Quint](https://quint.sh) spec that [goint](https://github.com/ymmt2005/goint) checks: the spec catches a race between two critical sections, which Proof can't see, and Proof catches a read without the lock, which the spec's tests can't.

## Writing contracts

A contract is the run of `constrain` calls at the start of a function body. The first statement that isn't one ends it, and a `constrain` call anywhere else is an error, apart from `Assume`.

| Call | Meaning |
| --- | --- |
| `Requires(func() bool { ... })` | A precondition. Every caller must prove it. |
| `Ensures(func(results...) bool { ... })` | A postcondition over the results. Every return must meet it, and callers may rely on it. |
| `NoPanic()` | No explicit panic, no implicit one (index, slice, nil dereference, division, shift, map write, failed type assertion), and only calls to functions that promise the same. |
| `NoBlock()` | No channel operation that can wait, no lock, no I/O. |
| `NoLock()` | No lock that has a `LockLevel`, itself or through its calls. It may block, as on I/O, so a lock holder may call it without breaking the lock order. `NoBlock` implies it. |
| `NoAlloc()` | No heap allocation. |
| `NoWrite()` | No writes to memory that existed before the call. Callers keep what they knew about fields across the call. |
| `Terminates()` | Every call returns: every loop has a counter that each pass moves by at least 1, and there is no recursion. |
| `NoOverflow()` | No integer `+`, `-`, `*`, `<<`, unary minus or signed division in the function or its closures wraps, and no integer conversion loses a value. Unlike the effects above, it covers only the function's own code, not its callees, and `Method` and `Func` can't promise it. |
| `Holds(func() *sync.Mutex { return &x.mu })`, `HoldsRead` | The caller holds this lock. |
| `Acquires`, `AcquiresRead`, `Releases`, `ReleasesRead` | The function returns holding, or having released, this lock. Use these for lock wrappers. |
| `Method(i.M, constrain.NoLock, ...)` | What every implementation of an interface method must promise. Each conversion to the interface is checked. For another package's interface, the rule holds only in your package and trusts implementations converted elsewhere. |
| `Func(f, constrain.NoBlock, ...)` | What a func-valued parameter must promise. Each caller's argument is checked. |
| `Func(f, constrain.Scoped)` | The function calls `f` only before it returns. A closure passed to it is checked under its creator's locks. |
| `Cancelable(ctx)` | The function stops waiting once `ctx` ends: every channel operation, `select`, `WaitGroup` or `Cond` wait and `time.Sleep` in it, its callees and the goroutines it starts waits on `ctx.Done()`, a derived context's, or a timer. Mutexes don't count. |
| `MustRelease(tx.Commit, tx.Rollback)` | In a `func _()` block: code that gets a value of the type must release it with one of these methods on every path. Files and `os.Root` directories, `database/sql` rows, statements, transactions and connections, and network connections and listeners follow the same rule, and so does an `errgroup.Group`, which must be waited for once `Go` starts a goroutine on it, or from the start when `errgroup.WithContext` made it. |
| `Takes(b)` | The function takes ownership of parameter `b`, as a pool's `Put` does. A caller must not use the argument, or anything it sliced or converted from it, after the call on any path, and a function that passes its own parameter on must declare `Takes` too. `sync.Pool`'s `Put` follows the same rule. |
| `Borrowed()` | The method's slice, pointer and map results are views into its receiver, valid until the next call or store that may change it. A caller must not use one after that, or keep one past it by storing, sending, capturing or returning it. `bufio.Scanner.Bytes`, `bytes.Buffer.Bytes` and `Next`, and `bufio.Reader`'s `Peek`, `ReadSlice` and `ReadLine` follow the same rule. |
| `Fails(ErrNotFound, (*CorruptError)(nil))` | Every non-nil error the function returns is one of these sentinels or types, or wraps only them with `%w` or `errors.Join`. `Fails()` means it never fails. |
| `Needs(constrain.Clock, ...)` | The function reaches only these capabilities: `Clock`, `Fs`, `Net`, `Env`, `Random` and `Proc`. `Needs()` means none. |
| `Assume(func() bool { ... })` | A fact taken without proof, anywhere in a body. |
| `Trusted("reason")` | The function's contract is taken without proof. |

Predicates are closures, not plain `bool` arguments, because Go evaluates arguments: `Requires(i < len(v.xs))` would dereference `v` at run time. A closure that is never called compiles to nothing at the call site.

A predicate compares integers, `len` and `cap` of parameters, results and their fields (`r.buf`), and constants, with `<`, `<=`, `==`, `!=` and the like, combined with `&&`, `||` and `!`. It can also test `x == nil`, `x != nil` and `bool` values, as in `!ok || i < len(xs)`, and state a remainder by a constant, as in `len(b)%32 == 8`. The checker knows that a non-empty `b` with `len(b)%32 == 0` holds at least 32 bytes, that `b[32:]` keeps the remainder, and that a loop stepping a variable of its own by 32 keeps it too; code gets the same facts from checking `len(b)%32 != 0` and from multiplying or shifting by a power of two. A loop may step the parameter that the predicate mentions, as in `for len(b) > 0 { ...; b = b[32:] }`, and gets the same loop facts as for any other variable. The checker reads predicates as mathematics, so `i+1 < len(xs)` can't wrap. A predicate may also call a method that returns an integer, as in `i < r.Len()` or `n <= m.Get(k)`, when the method promises `NoWrite`, `NoPanic` and `Terminates`. It takes up to four arguments, each a constant or a value such as a parameter or a field, plus or minus a constant for an integer, as in `m.Get(i+1)`. `i+1` in code and in a predicate are the same argument, and the predicate's `i+1` must fit the parameter's type. The checker reads the call like a field: two calls on the same receiver with the same arguments and no write between them give the same value, and the method's own `Requires` and `Ensures` hold wherever a predicate reads it. Proving a predicate that calls a method also proves the method's `Requires`. That lets an exported contract say `i < r.Len()` instead of naming an unexported field, so callers in other packages can prove it. Anything outside this fragment, such as multiplication, is reported rather than ignored.

Rules about types go in `func _()` blocks, which Go allows any number of and never runs:

```go
func _() {
	var c Counter
	constrain.GuardedBy(&c.n, &c.mu) // read or write c.n only while holding c.mu
	constrain.LockLevel(&c.mu, 1)    // take locks from higher levels to lower

	var s Sink
	constrain.Method(s.Record, constrain.NoBlock) // every Sink's Record must be NoBlock

	constrain.Where(func(i Index) bool { return 0 <= i && i < 4096 }) // every Index is in range

	constrain.Needs() // no function in this package reaches the clock, files, network, environment, randomness or processes
}
```

`Where` refines a named integer or string type with bounds by constants on the value, or on a string's `len`, joined with `&&`. Every value of the type carries the bounds, including fields, slice elements and map values, so a function that takes an `Index` needs no `Requires` to index a `[4096]T`. In return, every conversion to the type, constant of the type and arithmetic result of the type must prove them:

```go
func Parse(n int) (Index, bool) {
	if n < 0 || n >= 4096 {
		return 0, false
	}
	return Index(n), true // proved
}

func Next(i Index) Index {
	return i + 1 // flagged: cannot prove this Index meets its refinement 0 <= i && i < 4096
}
```

The zero value must meet the bounds, since Go makes zero values without a conversion, so `1 <= m && m <= 12` is refused. Generic code isn't checked against a `Where`, so instantiating a generic function, or a generic type with methods, with a refined type is flagged, except for standard library generics that only move values, such as `slices.Sort` and `slices.Contains`. A conversion between pointer types such as `(*Index)(&n)` is flagged too, since it would let code write an unchecked value that the other side reads.

`Needs` is for code that a deterministic simulation drives, such as a storage engine whose tests replace the clock, disk and network. It bounds the authority a function reaches for itself: its static calls, the package variables it uses (such as `os.Stdout`), the functions it uses as values, and the values it converts to interfaces, which carry their methods' needs. A call through an interface or func value counts for nothing, because the caller chose the value. Code that takes a clock as an interface keeps `Needs()`, and the code that builds the real clock is charged for it:

```go
type Clock interface{ Now() time.Time }

func (s *Store) Expire(c Clock) {
	constrain.Needs()
	cutoff := c.Now()      // fine: the caller chose c
	_ = time.Since(cutoff) // flagged: Needs: calls time.Since, which needs Clock
	fmt.Println(cutoff)    // flagged: Needs: calls fmt.Println, which needs Fs (through os.Stdout)
}
```

What a function reaches is inferred for every package, including the standard library and other modules, and `proofreport` lists each place a package reaches a capability through another. Package variables that hold only data, such as a `time.Time` read at startup, carry nothing. Map iteration order, `select` and goroutine scheduling are other sources of nondeterminism that `Needs` doesn't cover.

`Cancelable` catches the most common goroutine leak, a worker that sends its result to a caller that has already given up:

```go
func (w *Watcher) Run(ctx context.Context) error {
	constrain.Cancelable(ctx)
	for {
		select {
		case ev := <-w.events:
			w.results <- ev // flagged: Cancelable: channel send can wait after ctx ends
		case <-ctx.Done():
			return ctx.Err()
		}
	}
}
```

A send into a buffer that always has room can't wait, as in `errc := make(chan error, 1); go func() { errc <- work() }()`, which is how to fix that leak. The fan-out shape counts too: a buffer of `len(xs)` that each goroutine a `for range xs` loop starts sends on once never fills, and a later `for range xs` loop that receives once per pass waits only as long as those goroutines, when each sends on every path. A context derived from `ctx` with `context.WithCancel`, `WithTimeout`, `WithDeadline` or `WithValue`, or by a helper that returns one, counts as `ctx`, and so does a request made with `http.NewRequestWithContext(ctx, ...)` passed to `Client.Do`. A command from `exec.CommandContext(ctx, ...)` waits in `Run`, `Wait`, `Output` and `CombinedOutput` only until `ctx` ends when the function sets its `WaitDelay` to a positive constant before the call. Without one, `Wait` can wait forever for a grandchild process that holds the command's output open. Every function without a contract gets inferred as never waiting, waiting only until its context parameter ends, or able to wait forever, so a call to a helper that sends on a channel is flagged with the send it reaches. A table covers standard library calls that honor their context in ways the pass can't follow, such as `DialContext` and `database/sql`'s `QueryContext`. Calls through interfaces and func values are taken not to wait, so a blocking `Read` on a `net.Conn` isn't caught, and a closure a function only returns counts as waiting where it's called, not in that function.

A struct type with one `context.Context` field that is set only where a value of the type is made keeps that context: its methods wait until it ends, and a value made with a context derived from `ctx` counts as `ctx` where it's the receiver. A channel field of such a type that only its constructor makes, and that the goroutine the constructor always starts closes on every path, waits as long as that constructor does, as for `w.cancel(); <-w.done` in a worker's `Close`.

In packages that import `constrain`, a value to release that a function gets, from a call that hands one over or by making one, must on every path that returns be released, have its release deferred, be returned, or be handed on: stored, sent, captured by a goroutine or closure, or passed to a function that releases it on every path. A constructor that starts a goroutine on the value and returns it, as in `go s.run(); return s`, hands it to its caller, unless the goroutine may release it itself. A path where the call returned a non-nil error, or where the value is nil, has nothing to release:

```go
func (s *Store) Put(k, v []byte) error {
	tx, err := s.db.Begin()
	if err != nil {
		return err // fine: no tx when err != nil
	}
	if err := tx.Set(k, v); err != nil {
		return err // flagged: returns without releasing the *Tx from (*DB).Begin; call Commit or Rollback
	}
	return tx.Commit()
}
```

An `errgroup.Group` the function declares needs `Wait` only after `Go` or `TryGo` starts a goroutine on it, so returning before the first one is fine and returning from inside the loop that starts them isn't. A `defer g.Wait()` covers the goroutines started after it. A group from `errgroup.WithContext` needs `Wait` from the start, since `Wait` also cancels its context, and a group in a struct field belongs to whoever owns the struct.

Which functions hand over a value, such as a constructor around `os.Open`, and which take one, such as a helper that closes an `io.Closer`, is inferred in every package. Using a value after releasing it, and releasing it twice, aren't checked.

In packages that import `constrain`, a value passed to a function that `Takes` it, and a view a `Borrowed` method returns, are followed along every path:

```go
func Lines(r io.Reader) (out [][]byte) {
	sc := bufio.NewScanner(r)
	for sc.Scan() {
		out = append(out, sc.Bytes()) // flagged: stores a view from Bytes, which is valid only until its receiver changes
	}
	return out
}
```

A view of a buffer the function made itself stays valid until the function changes it again, so `return buf.Bytes()` at the end of an encoder is fine. That holds for a buffer inside a struct the function made, for what a value a call returned points to, as in `rec.Body.Bytes()`, and for a buffer whose address the function stores only in a local value that doesn't escape, as in `cmd.Stdout = &out`; a call on that value, such as `cmd.Wait()`, counts as changing the buffer. A buffer declared in a loop body is a new one on each pass. A loop that reads a fresh view into the same variable lets the old one go. A call counts as changing the lender unless it promises or is inferred `NoWrite`, and a call handed the struct that holds the lender counts too.

A function's `Fails` clause is checked against the errors its returns can hold. proofvet infers that set for every function in every package: a sentinel such as `io.EOF`, an error type such as `*fs.PathError`, what `%w` and `errors.Join` wrap, and a plain error from `errors.New` or `fmt.Errorf` without `%w`, which no test can match. An error from a call through an interface or func value, a parameter or a field is of unknown kind, so wrap it in one the function lists:

```go
func (s *Store) Get(k string) ([]byte, error) {
	constrain.Fails(ErrNotFound, (*CorruptError)(nil))
	if _, err := s.disk.ReadAt(buf, off); err != nil {
		return nil, err // flagged: returns an error from a call to the interface method ReadAt; wrap it in an error that Fails lists
	}
	...
}
```

`fmt.Errorf("%w: %v", ErrIO, err)` keeps the cause in the message and makes the error an `ErrIO`. In packages that import `constrain`, a test that can never be true for the errors it tests is reported too: `errors.Is(err, ErrConflict)` after a call that can't return `ErrConflict`, an `errors.As` for a type it can't hold, and `err == io.EOF` when `io.EOF` only arrives wrapped by `%w`. A test on an error of unknown kind, or one that may hold an error type with an `Is`, `As` or `Unwrap` method, is left alone.

The [`constrain` package documentation](constrain/constrain.go) describes each call in full. If you are a coding agent adding contracts to a project, follow [doc/agents.md](doc/agents.md).

## Code without contracts

You don't have to write contracts for your dependencies. For every function that isn't `Trusted`, proofvet infers what its body keeps:

- `NoBlock`, `NoAlloc`, `NoWrite` and `NoPanic`, by the same checks that prove declared contracts. A `NoPanic` can depend on some pointer parameters not being nil, which each caller then has to prove. In a generic function that compares or hashes values of a type parameter, it can also depend on that parameter's type argument holding no interface, which each call's type arguments show.
- Which func parameters are only called during the call, as if marked `Scoped`.
- Postconditions from a fixed set of templates, such as `0 <= n`, `n <= len(p)`, `len(r) == len(s)`, `r != nil`, `err != nil`, `i == -1 || 0 <= i && i < len(s)`, and the same guarded by `!ok ||` or `err != nil ||`. A candidate is kept when every return meets it.

So the off-by-one below is caught although `find` has no contract:

```go
func find(xs []int, v int) int { // inferred: r0 == -1 || 0 <= r0 && r0 < len(xs)
	for i, x := range xs {
		if x == v {
			return i
		}
	}
	return -1
}

func Get(xs []int) int {
	constrain.NoPanic()
	if i := find(xs, 3); i >= 0 {
		return xs[i] // proved
	}
	return xs[0] // flagged: cannot prove the index is in range, since xs may be empty
}
```

Inferred facts describe the version of a dependency that was built, not a promise about the next one. `proofreport` lists the calls that rely on inferred effects so that a reviewer can see them.

## Reading findings

Most findings mean one of three things. A precondition isn't established, as in `cannot prove At's precondition ...`: add the missing check before the call, or pass the requirement up with your own `Requires`. A callee promises less than you do, as in `calls X, which does not promise NoBlock`: add the effect to `X`'s contract, call something else, or weaken your own contract. Or the prover can't see a fact that is true. Then state it with `Assume`, or mark the function `Trusted` with a reason, and a reviewer will see both in `proofreport`.

## What a proof rests on

```sh
proofreport ./...
```

`proofreport` prints what the proofs in the named packages trust: `Trusted` functions and their reasons, `Assume` facts, the standard library table entries and inferred effects that calls rely on, the `NoPanic` functions that can call themselves, the refined types, and the assumptions every proof makes. It also checks that every function in `constrain` has an empty body. It doesn't check proofs, which is `proofvet`'s job, so run both.

## Checking contracts at run time

```sh
go test -tags proofcheck ./...
```

With the `proofcheck` build tag, the clauses that hold on entry check themselves. `Requires` and `Assume` call their predicate and panic when it is false, naming the contract and the caller that broke it. `Holds`, `HoldsRead`, `Releases` and `ReleasesRead` panic when nobody holds the lock. Tests and fuzzing then exercise what proofs take on trust: every `Assume`, the `Requires` of `Trusted` functions, and calls from code that proofvet doesn't check. `Ensures` and `Where` can't be checked this way, and the lock checks can't tell the caller from another goroutine that holds the lock. Builds without the tag keep the empty bodies, so `proofreport` checks those.

`Ensures` and `Fails` get their run-time checks from generated fuzz tests instead:

```sh
proofgen ./...
go test ./...                                   # runs the seeds
go test -run '^$' -fuzz FuzzProofPrefix ./lib   # explores one function further
```

For each function with an `Ensures` or `Fails`, and each `Trusted` function that promises `NoPanic`, `proofgen` adds a fuzz test to `proof_fuzz_test.go` in its package. The test skips inputs that break the function's `Requires` or the `Where` of its parameters' types, calls the function, and fails when a result breaks the `Ensures`, copied from the source, when a non-nil error breaks the `Fails` set, or when a `NoPanic` function panics. A `Fails` check matches sentinels as `errors.Is` does and types as `errors.As` does, stopping at a listed wrapper type such as `*fs.PathError` and requiring every branch of `errors.Join` or multi-`%w` wraps to be in the set; `Fails()` fails on any non-nil error. A panic in a function without `NoPanic` is allowed. The seed inputs are each integer constant in the contract with one less and one more, and the ends of each integer type, since `go test -fuzz` changes integers in small steps and seldom reaches them. Strings and slices get lengths from the same values. The checks are written inline, and the `Fails` check runs through a helper so `proofvet`'s own `fails` pass doesn't flag a listed error the body never returns, so the generated files add no findings.

It handles functions and methods whose parameters are integers, floats, strings, bools, `[]byte` or slices of integers, and it lists each function it skips. A receiver of a named integer, string or bool type comes straight from a fuzz input. Any other receiver comes from a constructor in the same package: a function whose parameters can be fuzzed and that returns the receiver's type, a pointer to it or the value it points to, optionally with an error. `NewT` is tried first, then `New`, then other `New` functions, then the rest, each by name. An input is skipped when it breaks the constructor's `Requires`, or when the constructor panics or returns an error or nil, so only the method can fail the test. A type with no such constructor, like the example's `Ring`, is skipped.

A receiver from a constructor then goes through a sequence of calls before the call under test, so a test reaches states that need several calls, such as a queue with one element. An extra `[]byte` input is a script of up to 64 calls to the type's pointer methods whose parameters can be fuzzed: each byte picks a method, and the bytes after it give its arguments. A call whose `Requires` or argument `Where` fails is left out, and a panic in one skips the input. The seeds add, for each method, a script that calls it once and one that calls it three times. `go test -fuzz` grows longer scripts from there: an `Ensures` broken only once 1000 has been added in `uint8` steps was found in under a second. A `NoPanic` function that panics fails its test with the panic and its stack, without stopping the package's other tests. Run it again after changing a contract; it rewrites the file, and removes it when nothing is left to test. The tests matter most for `Trusted` contracts, which proofvet takes on faith, and for postconditions the prover can't show: the example's `Unsafe` fails its first seed with an index of -1.

## Limits

The checkers prove properties of the program that go/types and go/ssa describe, which leaves real gaps:

- `unsafe`, `reflect`, cgo, assembly and `go:linkname` are outside the model. Calls into them count as unknown.
- Data races, stack overflow and running out of memory are out of scope. A stack overflow kills the process and `recover` can't catch it, so `proofreport` lists each `NoPanic` function that can call itself through static calls in its package. Check what bounds its depth, especially on input from outside the process. `NoPanic` doesn't cover a goroutine the function starts.
- A call through an interface keeps only what the interface's `Method` contract promises. A `Method` rule on another package's interface, such as `http.ResponseWriter`, holds only in the package that states it, and trusts the implementations other packages convert to the interface; `proofreport` lists each one. A func value is understood only as a parameter with a `Func` contract, or as an iterator from `maps`, `slices` or your own package.
- What is known about a field ends at any write that might reach it, since there is no alias analysis. Only a store to another field of the same struct, through the same pointer or variable, is known not to. Slice elements and map contents aren't tracked.
- Facts relate at most two values (`x - y <= c`), so some true bounds can't be stated.
- `NoAlloc` follows go/ssa, which doesn't run the compiler's escape analysis; cross-check with `-gcflags=-m`.
- Lock levels rule out deadlock only among leveled locks. In packages that import `constrain` or match `-checked`, every function must leave locks as its contract says, so locks passed around as `sync.Locker` are refused. A `TryLock` holds its lock only where it returned true. A deferred closure that unlocks, as in `defer func() { mu.Unlock() }()`, releases the lock like `defer mu.Unlock()`, and so does a closure or method value called directly, as in `abort := func() { mu.Unlock() }` or `unlock := mu.Unlock`. Each read of a package variable that the function doesn't assign, as in `store.mu.Lock()` with `var store = &Store{}`, names the same lock. A function may return holding a lock along with a func that releases it, such as `mu.Unlock` or a closure that unlocks it, but nothing checks that the caller calls that func. Such a closure is checked as starting with the lock held.
- A `Where` is checked where checked code makes a value. Values that `reflect`, `unsafe` or a decoder such as `encoding/json` builds skip the check, so `proofreport` lists every refined type.
- `Takes` and `Borrowed` follow values through SSA registers: a variable a closure captures, or a view stored in a field and read back, isn't followed. A view of a value a call returned, as from `bufio.NewScanner`, counts as the caller's own, so a getter that returns a shared buffer is missed.
- `Fails` sets follow errors through SSA registers and local variables. An error read from a field, a parameter, a captured variable or a call through an interface or func value is of unknown kind, and `Method` can't give an interface method a `Fails`. A sentinel counts as an alias of another only when its package initializer sets it to that one, as `os.ErrNotExist` is set to `fs.ErrNotExist`; a sentinel set anywhere else may be any error.
- The standard library tables in [`passes/contract/std.go`](passes/contract/std.go) are trusted, and so are the release tables in [`passes/release/release.go`](passes/release/release.go), the wait table in [`passes/cancel/cancel.go`](passes/cancel/cancel.go) and the capability table in [`passes/needs/table.go`](passes/needs/table.go), which says what `time`, `os`, `net`, `syscall`, `math/rand`, `crypto/rand` and similar packages reach instead of reading their bodies. Assembly outside those packages counts as reaching nothing, and a capability-carrying value stored into another package's variable is charged only to the code that stored it.

## Development

```sh
go vet ./... && go test ./...
```

The analyzers are in [`passes/`](passes): `contract` reads contracts, `effects` checks and infers effects, `obligations` proves preconditions, postconditions and implicit panics with the prover in `passes/internal/prove`, and `locks` checks locking. Test cases are under `passes/testdata/src`.

[`corpus/`](corpus) runs `proofvet` over the standard library and popular modules and compares the findings with a committed baseline. `go run .` checks that this corpus stays quiet. `go run . -probe NoPanic` gives every function `NoPanic`, so the findings count obligations the checker couldn't prove, not bugs. `go run . -probe NoOverflow` does the same for arithmetic.

After changing the prover, run `go run . -mutate 20` to look for missed violations. It tries up to 20 edits per module in functions with no `NoPanic` findings. Each edit increments an index or slice bound, changes a guard or lets a loop run once more.

An edit [survives](corpus/baseline/mutate-NoPanic.txt) if the edited function gets no finding. Review new survivors by hand. For example, `s[len(s):]` is legal, but a helper that reads the first byte of that empty slice can panic. The probe gives the helper its own `NoPanic` contract, so check for a finding there too. A missed panic under valid assumptions blocks release.

## License

proof is licensed under the [Apache License 2.0](LICENSE).
