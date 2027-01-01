# Perry module semantics

[`optimal::module`](optimal.rs) proves that a single well-formed translation
of a typed module preserves every legal history of calls and host
completions. After each step the source and target agree on the event,
scheduler status, pending request IDs, store typing and callable handles.
Every prefix retains the bindings and handles established earlier.

This [R1 proof](../README.md#verification-boundary) ends at a model of the
pliron handoff. Its [Verus root](verify.rs) imports only the model and
Verus libraries. The [law map](LAWS.md) tracks the separate production
guarantees. The [syntax map](COVERAGE.md) lists the HIR and MIR cases.

## Foundations

| Theory | Contract |
| --- | --- |
| [Logical types](logical.rs) | A shape locates fields. A type is a set of values. Union gives the least upper bound under inclusion. Refinement keeps exactly the values satisfying a predicate. [Specialization](structure.rs) preserves membership when replacing labels with slots. |
| [Allocation](allocation.rs) | A cell identifies one location. The store assigns its logical domain and region. Allocation extends the store without changing earlier bindings. [Block typing](language.rs) checks every possible write, including writes through aliases. |
| [Analysis](analysis.rs) | Facts true at entry and preserved by each legal step hold at every reachable state. BigInt intervals justify joins, addition, branch refinement and unsigned 32-bit storage. |
| [Simulation](simulation.rs) | A relation connects initial states, preserves legal inputs and observations, and relates successors. [History preservation](histories.rs) composes structural lowering to logical MIR with physical lowering. |
| [Numeric demand](observation.rs) | Exact reads distinguish signed zeros. Low-bit reads compare residues after truncation. Integer addition preserves agreement at any bit width. |

The source and MIR share primitive action semantics. The physical model
[encodes initializers and later writes](physical.rs) and dispatches jobs
separately. Compiler inference, concrete frame layout, reclamation and
pliron execution remain outside the theorem.

## Legal histories

The [scheduler](jobs.rs) starts with the initializer ready and an empty
heap. The host interface specifies argument types per export, result types
for fulfillment and rejection, and which live cells the host may reference.

| Input | Rule |
| --- | --- |
| `Run` | Execute the first ready block. Its immediate continuation goes first. Scheduled work, including a ready `await`, joins the back of the queue. |
| `Call` | When no jobs or requests remain, enter an export with an admitted argument. The heap persists across calls. |
| `Invoke` | When idle, call a previously published closure with no arguments. |
| `Complete` | When the queue is empty, consume a pending request once and enqueue its reactions in registration order. |

The host may defer a completion indefinitely. The proof compares every
finite prefix, even when execution never returns.

## Dynamic frames

[`Enter`](language.rs) creates one fresh binding during replay, initializes
its cell and transfers control to the frame body. `Publish` returns a
callable handle that captures the cell. The handle remains valid across
later allocations, including calls to the same site.

```ts
function makeCounter() {
    let x = 0
    return () => ++x
}

const a = makeCounter()
const b = makeCounter()
const results = [a(), b(), a()] // [1, 1, 2]
```

The [counter proof](examples/make_counter.rs) indexes handles by creation
order. For every finite interleaving of creation and invocation, a call
returns its own invocation count up to 2⁵³. Further increments round back
to 2⁵³ under binary64 addition. All activations share one storage region.

## Storage

Each region has one carrier. The cost order is
`i32 < f32 < i64 < f64 < general`. The general carrier preserves every
value. The theorem establishes a Pareto minimum under this ranking.
Any layout that lowers one region's rank without raising another's fails
on some legal history. Layout search and measured runtime are separate
questions.

## Acceptance criteria

Each witness exercises a general law and distinguishes a specific error.

| Witness | Required result |
| --- | --- |
| [`presence`, `classes`](examples/values.rs) | An optional field admits omission and present `undefined` but rejects `null` of the same shape. A predicate separates Boolean and BigInt members of a union. |
| [`suffix`](examples/values.rs) | At every rest length, the required suffix follows the actual arguments. Dropping it fails membership. |
| [`arbitrary_activations`, `make_counter`](examples/make_counter.rs) | After any number of factory calls, every returned handle is distinct and callable. Each invocation changes only its own counter. |
| [`shared_captures`](examples/captures.rs) | Incrementing the first counter, reading the second and reading the first again returns `1, 0, 1` through compiled exports. |
| [`static_rejection`](examples/captures.rs) | A write through a byte alias is typable exactly for safe integers in 0…255. |
| [`guarded_increment`](examples/interference.rs) | For positive values below 256 on a reachable branch, adding one round-trips through an unsigned 32-bit carrier. |
| [`interference`](examples/interference.rs) | A queued write of 2³² invalidates the narrow fact before resumption. The compiled read returns 2³². |
| [`cheap_when_masked`, `lost_high_word`](examples/storage.rs) | Low-byte reads permit 32-bit storage across all histories. A full read distinguishes 2³² from zero. [Rounding and division](observation.rs) expose unsafe floating-point rewrites. |
| [`history`](histories.rs) | The two pass proofs imply preservation for arbitrary histories through one generic induction. [`masked_history`](examples/storage.rs) reuses it with unequal heaps. |
| [`host_boundary`](examples/values.rs) | Reject wrong argument types, ungranted aliases and guest functions supplied by the host. |

## Verification

Run the model alone from the repository root.

```sh
nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/model/verify.rs
```

For a new rule, prove its typing and lowering obligations, add a reachable
witness and update the affected coverage rows.
