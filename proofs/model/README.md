# Perry module semantics

[The module theorem](optimal.rs) chooses one lowering for every legal
history of a typed module. At each finite prefix the target preserves the
event, scheduler status, pending request IDs and published function IDs.
It can take the next run, host completion or export call permitted by the
[protocol](jobs.rs). Completion can be deferred indefinitely.

A [connector](optimal.rs) supplies a target [system](simulation.rs),
a rank per region and an eligible fallback. Any alternative that lowers
one rank without raising another fails on some legal history. A
[simulation](histories.rs) can relate different source and target heaps.

The [storage connector](physical.rs) can omit a region that stays
unwritten. Its cells read as `undefined`. A write needs storage, and its
continuation receives the decoded slot value. Arithmetic uses
[source operations](language.rs).

This [R1 model](../README.md#verification-boundary) stops at a modeled
pliron handoff. See [syntax coverage](COVERAGE.md) and
[production obligations](LAWS.md).

## Acceptance criteria

[The acceptance proof](examples.rs) calls the module theorem and the
[replay](examples/replayed.rs) and [structural](examples/values.rs) witnesses.
Add a reachable example with an independent expected result for each new
rule. Change one transition in a scratch copy and check that the witness
fails.

Keep [structural specialization](structure.rs) independent of evaluation
strategy. [Lazy demand](demand.rs) reuses the same projections. JavaScript
[frame allocation](allocation.rs) and [function identity](functions.rs)
belong to the effectful layer.

## Verification

Run `scripts/check.sh proofs` for the inventory and both Verus roots.
For the model alone, run the following from the repository root.

```sh
nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/model/verify.rs
```
