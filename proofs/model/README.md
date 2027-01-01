# Perry module semantics

[`optimal::module`](optimal.rs) proves that a single well-formed translation
of a typed module preserves every legal history of calls and host
completions. After each step the source and target agree on the event,
scheduler status, pending request IDs, store typing, function objects and
published handles. Every prefix retains earlier bindings and identities.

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
| `Invoke` | When idle, resolve a published function ID and call its entry with no arguments. |
| `Same` | When idle, compare two published IDs for strict equality. The state stays unchanged. |
| `Complete` | When the queue is empty, consume a pending request once and enqueue its reactions in registration order. |

The host may defer a completion indefinitely. The proof compares every
finite prefix, even when execution never returns.

## Frames and function identity

[`Enter`](allocation.rs) initializes one fresh cell per declaration.
[JavaScript function creation](functions.rs) is a separate K2 operation.
`Create` appends a code address and selected cells to the function table.
The new index is the function ID. `Publish` returns existing IDs and may
repeat one. The [pure calculus](structure.rs) has no object table or
function equality rule.

```ts
let x = 0
const make = () => () => ++x
const a = make(), b = make(), c = a
const equal = [a === b, a === c] // [false, true]
const counts = [a(), b(), c()]   // [1, 2, 3]
```

The [counter proof](examples/make_counter.rs) checks arbitrary call
histories against a count per binding. A module binding persists across
creations. A local binding in `makeCounter` starts fresh each time. Both
use binary64 addition, so 2⁵³ + 1 rounds back to 2⁵³.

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
| [`activation`, `sharing`](allocation.rs) | Each fresh cell gets its own initializer. Older cells retain their values. A write reaches every alias of the selected cell and leaves all other cells unchanged. |
| [`object_identity`, `same_environment`](examples/make_counter.rs) | Any two creations over the same cell compare unequal. A copy compares equal to its original. All three calls advance the same counter. |
| [`make_counter`, `shared_captures`](examples/make_counter.rs) | Local frames stay disjoint. With captures `[x,y]`, `[y,z]`, `[z,x]`, incrementing the first capture and reading the second in call order `a,b,a,c` yields `0,0,1,2`. |
| [`static_rejection`](examples/values.rs) | A write through a byte alias is typable exactly for safe integers in 0…255. |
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
