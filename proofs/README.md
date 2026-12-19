# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Tests and measurements give separate evidence.

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Join laws](order.rs) | R1 | Least joins are idempotent, commutative, associative and monotone. Strict growth increases rank. | Each domain supplies its order and rank. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | An update extends the least summary. An input already covered leaves it unchanged. | The initial summary is least. Instances include [absence](absence.rs), [execution phase](execution.rs), [regex shape](lattice.rs) and [demand](demand.rs). |
| [Integer carriers](numeric.rs) | R2 | Exact join finds the least fixed range covering both operands when one exists. The wrapping join uses U64 as its top element. | The two orders differ for signed values. Layout and emitted conversions require separate checks. |
| [Field selection](../crates/perry-frontend/src/engine/types/records.rs) | R2 | A matching hint wins. Otherwise the first matching name wins. A miss means the name is absent. | [The interner](../crates/perry-frontend/src/engine/types/mod.rs) supplies name IDs. |
| [Record fields](records.rs) | R3 | Pairing aligns names, optionality and mutability. The resulting fields and record cover both inputs. | The [table](lattice.rs) supplies canonical types, compatibility, recursive joins and interning. |
| [Field storage](../crates/perry-frontend/src/engine/types/fields.rs) | R2 | The carrier includes initial values, stores and required absences. | The table implements union and join. The model groups arrays together. |
| [Forward ranges](../crates/perry-mir/src/facts/value.rs) | R0 | Widening covers both inputs and preserves every viable fixed carrier independently of backward demand. | [MIR tests](../crates/perry-mir/src/tests/facts.rs) and [Wasm tests](../tests/integration/optimization_test/boundaries.rs) exercise this path. |

### Property observations

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| Source read | R0 | Specialization preserves receiver and key evaluation order, effects, reference identity and the returned value or exception. | Effect discovery, candidate completeness, cache equivalence across updates and lowering remain open. |
| [Implicit calls](protocol.rs) | R3 | A known iterator probe imports open, step, value and close in order. Exact sites precede owner fallback. Opaque probes record reentry. | Resolution, call import and execution phases come from solver adapters. |
| [Property identity](property.rs) | R2 | Substitution preserves known keys. Overlap accounts for descriptor parts, deletions, symbols and [decimal indices](decimal.rs). | Callers supply names, argument values and spread positions. |
| [Direct reads](../crates/perry-frontend/src/engine/solve/property.rs) | R2 | The fast path succeeds exactly when the candidate list has an exact data entry and no conflicting write, deletion, prototype or integrity blocker. | The slot index enumerates every relevant candidate. |
| [Fact addresses](events.rs) | R2 | Distinct facts select distinct rows. The kind fits the table and the row index leaves room for growth. | [Address calculation](../crates/perry-frontend/src/engine/solve/events.rs) assumes a 64-bit host. |
| [Subscriptions](subscriptions.rs) | R3 | Even a first read registers its callback or body. Projected reads mark the evaluation. Other dependencies survive. | Reader lists insert uniquely. |
| [Invalidation](../crates/perry-frontend/src/engine/solve/subscriptions.rs) | R3 | A change offers every reader, retains the active reader and clears a watched projection before returning. Covered phases preserve the cache and queue. | Callers report relevant changes. Evaluation identities, cache and notification adapters satisfy their contracts. |
| [Key conversion](lookup.rs) | R2 | A nullish base faults before object-key conversion. | Lowering invokes the check after evaluating the operands. |
| [Runtime lookup](../runtime/std/src/json/properties/read.rs) | R3 | The nearest present slot wins. Own `undefined` shadows inherited slots. A getter receives the original receiver. The own-data shortcut agrees with lookup. | The heap supplies tags, keys, builtins, storage and a descending prototype chain. Getter execution lies outside dispatch. |

[Command fixtures](../tests/fixtures/observations) exercise boxed results. The [numeric harness](../tests/support/node_oracle.rs) checks for an `f64` after the Wasm call. The [raw probes](../tests/integration/object_test.rs) explicitly convert numeric values that would otherwise return as boxed `i32` handles.

### Scheduling

A row keeps local (descriptor part, property) pairs. Its export Q replaces argument properties with `Any` and keeps the first occurrence of each pair. A source, exported pair and consumer identify a delivery.

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Projection](projection.rs) | R1 | Q distributes over ordered union. Forwarding through Q preserves overlap and the result of later extensions. | The consumer observes forwarded keys. |
| [Admission](../crates/perry-mir/src/worklist/queue.rs) | R2 | Transfers forward jobs only on strict growth. Local changes remain observable. Marked queues start empty and release each job before service. | Transfers establish their step and rank. [Hash sets](schedule.rs) require lawful equality, keys and hashers. |
| [Descriptor drain](drain.rs) | R3 | Each new local pair marks the inventory. A late consumer receives earlier exports in order. Forwarding reaches the least closure of prior facts and the submission, including cycles. | [Registration](../crates/perry-frontend/src/engine/solve/origins/inventory/graph.rs) supplies stable IDs and quiescent rows. Subscriptions require a 64-bit host. Keys preserve insertion order and hash consistently. |
| [Return demand](../crates/perry-mir/src/facts/requirements.rs) | R2 | Declared widths stay fixed. Other requests take the least join. | MIR supplies the signature and current demand. |
| [Return delivery](sites.rs) | R2 | A pass delivers the demand captured before the first callback to every site in order. A missing row delivers nothing. | MIR builds fixed rows. The sink reports the current demand and records each application. |
| [Demand histories](demand.rs) | R1 | Pending jobs coalesce stronger requests. Growth during service can start a new pass. At quiescence the last delivery equals the least effective demand. | MIR dispatch and callbacks must realize the modeled steps. Eventual service requires fair polling and returning callbacks. |

## Time complexity

**A** counts external submissions including duplicates. In the least closure, row i has Kᵢ local pairs, Qᵢ exports and Dᵢ consumers. **R** = Σᵢ(Qᵢ + Dᵢ) counts exports and edges. **P** = Σᵢ QᵢDᵢ counts deliveries. Δ denotes growth over an extension at stable IDs.

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [Queue](schedule.rs) | R2 | The increase in starts plus pending is at most the increase in rank. Unit changes on the stack give equality. | Count marked jobs per key and stack jobs in total. Direct insertions count separately. |
| [Descriptor delivery](ratchet.rs) | R3 | Exactly ΔP internal offers, A + ΔP total submissions, ΔR starts and A terminal misses. Late consumers scan exports in order. Indexed probes total at most ΔP + Σᵢ ΔDᵢ. | Each drain starts quiescent. [The driver](../crates/perry-frontend/src/engine/solve/origins/inventory/transfer.rs) processes one external submission at a time. |
| [Return scheduling](demand.rs) | R1 | From bottom, starts plus pending per result never exceed its demand rank. A service of T distinct sites accounts for T applications. | The history follows the admission and polling rules. Each incoming request costs an additional check. |
| [Return sites](../crates/perry-mir/src/facts/requirements/sites.rs) | R2 | Each pass selects one row, including a miss. A present row yields one forward iterator. | The proof counts selections through the private accessor. Linear traversal relies on the standard vector iterator. Dispatch, individual loads and callback work lie outside this bound. |

From empty rows the drain takes O(A + Σᵢ Kᵢ + ΔR + ΔP) work with expected constant-time lookups, linear iteration and snapshots, and amortized vector growth. Linearity in submissions, facts and edges requires ΔP to be linear in those inputs. Reader fan-out, cross-context imports, specialization and reactivation have separate costs.

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Rows](projection.rs) | R2 | Each row holds Kᵢ local entries, Dᵢ consumers and at most Qᵢ extra export entries. | Key stores implement the specified sequence. |
| [Drain](drain.rs) | R3 | At most ΔR pending jobs. Broadcasts buffer at most Dᵢ consumer IDs. Late consumers read exports directly. The queue and buffer finish empty. | Counts exclude capacity, interned history and process memory. Verus erases event and position traces. |
| [Marked queue](schedule.rs) | R2 | At most one pending entry per job. | Marks match pending jobs exactly. [Cancelable reader waves](../crates/perry-frontend/src/engine/solve/scheduling.rs) can retain stale entries and have only execution coverage. |

## Verification

Run the [Verus crate](verify.rs) from the repository root. [CI](../.github/workflows/ci.yml) supplies the [pinned tools](verus.nix) through `nix shell .#verus -c`. Cargo builds the same executable bodies without Verus. Append `--compile --emit=dep-info=perry.d` to list the source files included in verification.

```sh
rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
```
