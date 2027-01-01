# Perry module semantics

This [R1 model](../README.md#verification-boundary) defines the reference
semantics, [structural specialization](structure.rs) and the
[`Connector<C, T>` contract](optimal.rs). The [block language](language.rs)
uses explicit continuations (CPS). HIR and Pliron connectors must account
for direct-style calls and prove SSA dominance.

For each typed module the theorem selects one target for all legal histories.
Every prefix preserves events, scheduler status, pending requests and
published handles. [Refinement](histories.rs) gives each connector progress
and the result of comparing two published functions.

- [Simulation](simulation.rs) is lockstep. Each `Run` counts, even when
  silent. Splitting or fusing steps needs a divergence-preserving
  stuttering simulation.
- Internal state may differ. Public function IDs and cell aliases use
  source indices. Renumbering them requires a relation on boundary values.

Each connector fixes its rank dimensions and supplies an eligible fallback.
Any alternative that improves one rank without worsening another fails on
some legal history. The in-model [storage connector](physical.rs) ranks
regions and shares source primitive actions. It can omit unwritten regions.
Write continuations receive the decoded slot value.

See [syntax coverage](COVERAGE.md) and [production obligations](LAWS.md).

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
