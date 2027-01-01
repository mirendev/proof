# Checking a design and its code together

A shop sells the last seat of a show. A buyer chooses while a seat is left, and pays later, so the payment must check again: another buyer may have paid in between. Three tools check three things, and each misses what the others catch.

| Tool | Checks | File |
| --- | --- | --- |
| [goint](https://github.com/ymmt2005/goint) `check` | Every order of the buyers' steps keeps `sold <= SEATS`, and the mutant, a payment that doesn't look for a seat, breaks it | `tickets.qnt` |
| `go test` with goint's `mbt` | The shop does what the spec does, step by step, in runs that goint chooses to cover every pair of facts | `tickets_test.go` |
| `proofvet` | `sold` and `pages` are read only under the lock, and `Pay`'s `sold++` can't wrap | `tickets.go` |

```sh
goint check .
go test ./...
go vet -vettool="$(command -v proofvet)" ./...
```

Try breaking the shop. If `Pay` sells without checking for a seat, the test fails at the state where Bob pays after Ann, and `proofvet` can't prove `sold++` stays in range. If `Choose` reads `sold` before taking the lock, the test still passes, since it replays one step at a time, and `proofvet` reports the read. If the spec's `pay` forgets the seat, `goint check` shows the oversell. Proof alone would pass that design: each field access holds the lock, and the bug is in the order of two critical sections.

This module needs goint, so it has a `go.mod` of its own. The spec is goint's manual example, under goint's Apache-2.0 license.
