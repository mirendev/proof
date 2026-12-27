# Adding proof to a Go project: a guide for agents

This guide is for a coding agent asked to add `constrain` contracts to a Go project and check them with `proofvet`. Read the [README](../README.md) first for the contract calls and the predicate language; this guide covers how to do the work and which decisions belong to the people you work for.

The goal is contracts that state what the code already relies on, checked by `proofvet`, with every finding either fixed or explained. A contract that only quiets a finding is worse than no contract, because it tells readers something false is proved.

## Set up

1. Install the tools and add the dependency: `go install miren.dev/proof/cmd/proofvet@latest`, `go install miren.dev/proof/cmd/proofreport@latest`, and `go get miren.dev/proof/constrain`. The module needs Go 1.27.5 or newer.
2. Run `go vet -vettool=$(which proofvet) ./...` before writing any contract. It should report nothing, because packages that don't import `constrain` get no findings. If it reports something, or fails to analyze a package, stop and tell the user; that is a proofvet bug, not a problem in their code.
3. Note how long the first run takes. go vet caches every package's facts, so later runs reanalyze only what changed.

## Choose where to start

Work on one package at a time, and start where the code already states its rules in comments or names. These turn into contracts directly and give the first proofs something real to check:

- A comment such as "guarded by mu" or "protected by mu" becomes `constrain.GuardedBy(&t.field, &t.mu)` in a `func _()` block.
- A helper named `...Locked`, or documented as "the caller must hold mu", gets `constrain.Holds(func() *sync.Mutex { return &t.mu })`, or `HoldsRead` when it only reads and its callers hold `RLock`.
- A documented lock order ("take a.mu before b.mu") becomes `constrain.LockLevel`, with the lock taken first at the higher level.
- A function that indexes or slices with a parameter, and whose callers are expected to pass a valid index, gets `constrain.Requires` for the bound and `constrain.NoPanic()`.
- A named integer type whose values have a documented range, such as a slot number, a shard index or a port, gets `constrain.Where` in a `func _()` block, as in `constrain.Where(func(s Slot) bool { return 0 <= s && s < numSlots })`. Then every function that takes one may index with it, and each conversion and arithmetic result has to prove the range. The zero value must be in the range.
- A helper whose result callers use as an index or length gets `constrain.Ensures`, such as `Ensures(func(i int) bool { return i == -1 || 0 <= i && i < len(xs) })`.
- Code on a hot path or under a lock that must never wait gets `constrain.NoBlock()`.
- A package whose tests run it under a deterministic simulation, with a fake clock, disk or network passed in as interfaces, gets `constrain.Needs()` in a `func _()` block. Then any direct `time.Now`, `os` file call, `net` call, environment read or unseeded randomness in it is flagged, and the few functions that build the real implementations get their own `constrain.Needs(constrain.Clock)` and the like.
- A type that callers must close, commit or roll back, such as a transaction, an iterator over a file or a lease, gets `constrain.MustRelease(t.Close)` in a `func _()` block, with a variable `t` of the type (or of a pointer to it) declared there. Then every path that leaks one is flagged, including error paths that a fault-injecting simulation provokes. Files, `database/sql` handles, network connections and `errgroup.Group` are covered without a rule.
- A function that hands a buffer or message back for reuse, such as a pool's `Put` or a free list, gets `constrain.Takes(b)`. A method that returns a view into its receiver's memory, documented as "valid until the next call", gets `constrain.Borrowed()`. Then a use after `Put`, or a view kept across the next read, is flagged; `sync.Pool`, `bufio` and `bytes.Buffer` are covered without a rule. Copy a view you keep, as with `bytes.Clone`.
- A function whose documentation lists the errors it returns, such as "returns ErrNotFound if the key is missing", gets `constrain.Fails(ErrNotFound)`, with every listed sentinel and error type. Each return of another kind is then flagged, and so is an `errors.Is` elsewhere in the package that tests for an error the call can't return. Wrap errors from interfaces and parameters into a listed kind, as in `fmt.Errorf("%w: %v", ErrIO, err)`.
- A goroutine's loop or a request handler that takes a `context.Context` and should stop when it ends gets `constrain.Cancelable(ctx)`. Each send, receive or `select` that can then wait forever is flagged; wrap it in a `select` with a `case <-ctx.Done():`.
- A decoder or size calculation that turns lengths and counts read from input into offsets and allocation sizes gets `constrain.NoOverflow()`. Then `n * size`, `len(b) - hdr` on unsigned values and `int32(x)` are flagged until a check bounds them, as in `if n > maxRecords { return errTooBig }`. It checks only the function's own arithmetic, so hashes and checksums that wrap on purpose can live beside it in their own functions.
- Code a lock holder calls that may wait, such as an fsync or a write-ahead log's `Append`, but never takes a leveled lock gets `constrain.NoLock()`, or `NoLock` in its interface's `Method` contract.

Don't write contracts for dependencies or for every function. proofvet infers effects, `Scoped` callbacks, nil-receiver preconditions and simple postconditions for functions without contracts, including those in other modules, and callers use them. Add a contract only where a caller needs a promise that inference doesn't give, or where the contract states an intent worth checking.

## Work in small steps

Add the contracts for one rule or one function at a time, then run `go vet -vettool=$(which proofvet) ./path/to/pkg`. Read every finding before adding more. A contract goes in the leading run of `constrain` calls, before any other statement; a later `constrain` call is an error, except `Assume`.

Each finding is one of three kinds, and each kind has its own response:

- **A real bug.** The code can do what the finding says: read a guarded field without the lock, index past the end, block under a lock. Tell the user what you found, with the file and line and the input that triggers it. Fix it only if the user asked you to fix bugs, and say what changed in behavior; a new bounds check or lock changes what the program does.
- **A wrong contract.** Your contract claims more than the code does, or the wrong thing. Typical cases are `Holds` where callers hold only a read lock (use `HoldsRead`), a `Requires` that callers don't meet and weren't meant to, or `NoBlock` on a function that legitimately waits. Fix the contract to match the code.
- **A true fact the prover can't see.** The code is correct but the proof needs a fact the checker doesn't have. First try to give it the fact: add `Requires` or `Ensures` to the helper involved, mark a getter `NoWrite` so field facts survive the call, or restructure slightly, such as checking `len` before a loop. Use `Assume` or `Trusted` only when that fails, and treat them as described below.

## Idioms that make proofs go through

These shapes come up in most real code, and each one turns a finding on correct code into a proof without `Assume`:

- **Bounds checks in the int domain.** A conversion such as `int(x)` from a `uint64` keeps no facts, because it can wrap. Convert first and check the result: `n := int(x); if n < 0 || n > len(b) { return errShort }`. After that check, `b[:n]` proves.
- **State exported contracts with getters.** A `Requires` on an exported method that names an unexported field, such as `i < len(r.buf)`, can't be proved by callers in other packages that only see `r.Len()`. Give the getter `NoWrite`, `NoPanic`, `Terminates` and `Ensures(func(n int) bool { return n == len(r.buf) })`, and write the contract as `i < r.Len()`. Callers then prove it by checking `r.Len()`, and the method's own body still sees the field through the getter's `Ensures`.
- **Fill guarded maps through locals.** A constructor that writes a guarded field before the value is shared is still flagged, since the checker has no notion of "not yet published". Build the map or slice in a local variable and assign it to the field once, under the lock, or take the uncontended lock in the constructor.
- **Copy a pointer field you lock through when the function also assigns it.** `f.d.mu.Lock()` and a later `f.d.mu.Unlock()` name one lock as long as nothing in the function assigns `f.d`. If the function does, write `d := f.d` and lock through `d`.
- **Test files are checked too.** go vet checks a package together with its `_test.go` files, so once a package imports `constrain`, its tests and test fakes get lock checking as well. Expect findings in test helpers that lock for their caller, and give them `Acquires` or `Releases`.

## Assume and Trusted need a human

`constrain.Assume(func() bool { ... })` states a fact without proof at one point, and `constrain.Trusted("reason")` takes a whole function's contract without proof. Both are holes in the proof that a reviewer has to check by hand, and `proofreport` lists them for that reason.

Add one only after the other responses have failed, write the reason in the code, either as the `Trusted` string or a comment above the `Assume`, and list every one you added in your summary so the user can review it. Never add one to make a finding you don't understand go away. If you can't tell whether a finding is a bug or a missing fact, report it as an open question instead of suppressing it.

Run the module's tests with `go test -tags proofcheck ./...` after adding one. That build checks every `Assume`, and the `Requires` of every `Trusted` function, at run time, and panics naming the contract and the caller. A test that panics there has found a fact that isn't true, which is a bug in the contract or the code.

For a `Trusted` function with an `Ensures`, `Fails` or `NoPanic`, also run `proofgen ./path/to/pkg` and `go test ./path/to/pkg`. The fuzz tests it writes check those promises on the boundary values of the contract's constants. Commit `proof_fuzz_test.go`, and rerun `proofgen` whenever a contract changes. A failing seed means the contract is false.

`NoPanic` doesn't cover stack overflow, which kills the process and can't be recovered. `proofreport` lists every `NoPanic` function that can call itself. For each one, find what bounds the recursion depth. If input from outside the process sets that depth, as with nested tags in a decoder, cap it in the code and report it as a bug, since a large input crashes the process.

## Check that a contract does something

A contract that produces no findings might be proving something, or might not be checked at all. For each new kind of rule, break it once on purpose and confirm proofvet reports it, then restore it. For example, weaken a helper's `Holds` to `HoldsRead` and check that its writes are reported, or call an `At` with `len(xs)` and check that the precondition fails. Do this in a scratch edit; don't commit the break.

## Reading findings

The messages say what failed; these are the common ones and what usually fixes them:

- `cannot prove this T meets its refinement P`: a conversion, arithmetic result or slice of a refined type T that the prover can't keep in range. Check the value before converting, as in `if n < 0 || n >= numSlots { return 0, false }`, or make the arithmetic visibly stay in range.
- `constant C doesn't meet T's refinement P` and `F is generic, and nothing checks that it keeps T's refinement P`: a literal out of range, or a refined value passed through generic code. Use a plain integer in the generic code and convert the result with a check.
- `cannot prove F's precondition P`: the caller doesn't establish F's `Requires` at this call. Add the check, or pass the requirement up with the caller's own `Requires`.
- `cannot prove postcondition P on this return`: this return doesn't meet the function's `Ensures`. Either the contract is too strong or a return path is wrong.
- `NoPanic: cannot prove the index is in range`, `... the slice bounds are in range`, `... X is not nil`: an implicit panic the prover can't rule out. Look for the fact that would rule it out and state it as a `Requires` or a callee's `Ensures`.
- `NoPanic: cannot prove p != nil, which F needs to keep NoPanic`: F was inferred `NoPanic` only for a non-nil argument. Check the pointer before the call, or require it.
- `X: calls F, which does not promise X`: the callee doesn't keep the effect. Add it to F's contract if F keeps it, or reconsider the caller's contract.
- `X: dynamic call through T; its effects are unknown`: a call through a func value. Give the parameter a `constrain.Func` contract, or call something static.
- `X: calls I.M through an interface, which does not promise X` and `converts T to I, but T.M does not promise X`: give the interface method a `constrain.Method` contract in a `func _()` block, and make every implementation keep it.
- `reads f without holding mu`, `writes f without holding mu`, `writes f holding only a read lock on mu`: a guarded field accessed without its lock. Either a bug or a missing `Holds` on the function.
- `calls F without holding mu`: F's `Holds` isn't met at this call.
- `locks a (level 2) while holding b (level 1); take locks from the highest level to the lowest`, and `calls F, which may acquire a lock of level N, while holding ...`: locks taken out of order. This is usually a real deadlock risk; report it, unless the levels you assigned are wrong.
- `calls through an unknown target while holding mu (level N), which may acquire any lock`: an interface or func-value call under a leveled lock. Give the target a `Method` or `Func` contract with `NoLock`, which lets it block but not take a leveled lock (`NoBlock` also works when it never waits), or move the call outside the lock.
- `may return holding mu` and `unlocks mu, which it doesn't hold`: lock balance. Lock wrappers need `Acquires` or `Releases`.

## Known limits that cause findings on correct code

These are limits of the checker, not of the code. When a finding comes from one of them, say so in your report instead of restructuring code at length:

- Anything about a field is forgotten at a write that might reach it, including calls to functions that aren't `NoWrite`.
- Calls through interfaces and func values keep only what a `Method` or `Func` contract promises. `Method` works only for interfaces declared in the same package, so `io.Writer` can't have one; define a local interface when you need one.
- A range loop over a func iterator never keeps `NoPanic`, and `err == io.EOF` style comparisons lose `NoPanic`, because comparing interfaces can panic.
- Values of type parameters aren't modeled, so indexing or dividing by one fails `NoPanic`.
- A function with `Ensures` can't use `defer`.
- A loop counter of a refined type is checked after its last increment too, so `for i := Slot(0); i < numSlots; i++` is flagged when `numSlots` is just past the range. Count in `int` and convert inside the loop, as in `for i := range numSlots { use(Slot(i)) }`, where the bound proves the conversion.
- `TryLock`, locks passed as `sync.Locker`, and `defer func() { mu.Unlock() }()` are refused in packages that import `constrain`.
- `unsafe`, `reflect`, cgo, assembly and `go:linkname` are outside the model.
- `Cancelable` takes calls through interfaces and func values not to wait, and follows a context only through local values, so a context kept in a struct field doesn't count as the parameter even when it is the same one. Pass it as a parameter instead.
- A value to release that is stored anywhere, captured by a closure that isn't a deferred one, or passed through a func value or interface method counts as handed on, so nothing checks it after that.
- `Borrowed` counts any call handed the lender, or the struct holding it, as a change unless it promises or is inferred `NoWrite`, so a view used after a bookkeeping call can be flagged on correct code. Copy the view, or give the call `NoWrite` when it keeps the view valid.
- `Fails` counts an error from a field, a parameter, a captured variable, a named result that a deferred closure sets, or a call through an interface or func value as unknown, which no `Fails` allows. Wrap it with `%w` around a listed sentinel and `%v` for the cause.
- `Needs` charges a conversion to an interface with every method of the concrete type, so converting `*os.File` to `io.Writer` needs `Fs` even if only `Write` is called. It also charges `fmt.Println` and `log.Printf` with `Fs`, since they write to the process's standard streams.

## Finish

Before you report the work as done:

1. Run `go vet -vettool=$(which proofvet) ./...` over the whole module, and `go build ./... && go test ./...`, since contracts are code and must compile.
2. Run `proofreport ./...` and read it. Every `Trusted` function and `Assume` in it should be one you can explain.
3. In your summary, list the packages you covered, the real bugs you found, every `Assume` and `Trusted` you added with its reason, the findings you left open and why, and the limits above that you ran into.
4. Suggest a CI step that runs proofvet at a pinned version, such as `go install miren.dev/proof/cmd/proofvet@vX.Y.Z` followed by the vet command. Rebuilding proofvet invalidates go vet's cache, so an unpinned install makes CI slow and its results drift.
