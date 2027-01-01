# Perry module semantics

[`optimal::module`](optimal.rs) proves that a single well-formed translation
of a typed module preserves every legal history of calls and host
completions. After each step, the source and target agree on the event,
scheduler status and set of pending request IDs.

This [R1 proof](../README.md#verification-boundary) ends at a model of the
pliron handoff. The Rust frontend, pliron passes and Wasm execution are
outside its scope. The [Verus root](verify.rs) depends only on the model
and Verus libraries.

## Verification

Run from the repository root.

```sh
nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/model/verify.rs
```

## Lowering

[Pure terms](structure.rs) select fields by label. Specialization replaces
each lookup with the first matching slot in the input shape. Only pure
terms can be [polymorphic](schemes.rs).

A [block](language.rs) evaluates a pure operand and performs one action.
`typed_block` checks the operand against the block signature. For every
valid job and heap, each continuation must accept its input and each
write must fit its destination, including writes through aliases.
[`effects::origin`](effects.rs) traces every occupied cell to a block
whose write summary covers it.

## Legal histories

The [scheduler](jobs.rs) starts with the initializer ready and an empty
heap. Each input advances the module by one step.

| Input | Rule |
| --- | --- |
| `Run` | Execute the first ready block. Put its immediate continuation at the front of the queue. Append scheduled work, including `await` continuations for settled promises. |
| `Call` | When no jobs or requests remain, enter an export with an argument of the declared shape. The heap persists across calls. |
| `Complete` | When the queue is empty, consume any pending request once and enqueue its reactions in registration order. |

The host may defer a completion indefinitely. [History preservation](histories.rs)
compares every finite prefix, even when execution never returns.

## Storage

All aliases in a region share one [representation](physical.rs). The cost
order is `i32 < f32 < i64 < f64 < general`. The general representation
preserves every value.

The theorem gives a Pareto minimum. Any layout that lowers one region's
rank without raising another's fails on some legal history. The result
establishes existence under this ranking. Layout search and measured
runtime are outside the theorem.

## Extending the model

1. Define the source rule and its typing conditions. Prove that lowering
   preserves the rule and leaves a valid state for the next step.
2. Add a reachable example that distinguishes the rule from a plausible
   mistake. In [examples.rs](examples.rs), `cheap_when_masked` permits
   32-bit storage for low-byte reads. `lost_high_word` shows how a full
   read exposes the same truncation.
3. Update the [coverage map](COVERAGE.md) and check the inventory.
