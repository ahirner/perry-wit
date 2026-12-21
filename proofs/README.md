# Compiler guarantees

**R0** states a specification. Verus proves **R1** for a model, **R2** for an executable operation and **R3** for connected producers and consumers. **R4** covers the entire path to the observable result. Tests and measurements give separate evidence.

## Correctness

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Join laws](order.rs) | R1 | Least joins are idempotent, commutative, associative and monotone. Strict growth increases rank. | Each domain supplies its order; ranked domains also supply a rank. |
| [Monotone updates](../runtime/abi/src/join.rs) | R2 | An update extends the least summary. An input already covered leaves it unchanged. | The initial summary is least. Instances include [ranges](ranges.rs), [absence](absence.rs), [execution phase](execution.rs), [regex shape](lattice.rs) and [demand](demand.rs). |
| [Consensus](../runtime/abi/src/join.rs) | R2 | A nonempty sequence yields a value exactly when every answer agrees, including agreement on `None`. Empty and mixed inputs have distinct results. A known fold requires agreement on a present answer. | The iterator obeys its contract. Callers select reachable alternatives and project their answers. |
| [Variant payloads](carrier.rs) | R3 | Among surviving tags, [selection and admission](../crates/perry-mir/src/optional/carrier.rs) agree on the least carrier. Present payloads must agree on their type. Every absence survives the join, and empty cases contribute `undefined`. | The frontend supplies the tags. The set and iterator obey their contracts. Type decomposition, construction, the void fallback and emitted dispatch remain outside the proof. |
| [Source observations](numbers.rs) | R3 | For each classified form, the chosen [direct representation](../crates/perry-frontend/src/engine/types/idx/form.rs) when available and the [boxed tags](../runtime/abi/src/json/tags.rs) agree on the source `typeof` name and which truth tests need a payload. Functions use callable storage and cannot enter scalar equality. | Covers classification and tag comparisons. Constructing MIR types, preserving effects and emitting Wasm require separate checks. |
| [Absence tests](../crates/perry-mir/src/attrs/absence.rs) | R2 | Each test selects exactly the matching states and lists every admitted sentinel once. [Native decoding](../runtime/abi/src/layout/native.rs) recognizes exactly the encoding of each marker. Plain integers have none. An omitted slot reads as `undefined`. Intersecting [presence facts](../crates/perry-mir/src/facts/value.rs) keeps exactly the states both permit. | MIR supplies the states. Memory reads and the emitted tests require separate checks. |
| [RegExp flags](flags.rs) | R2 | The [parser](../runtime/regex/src/flags.rs) accepts exactly the duplicate-free sequences of `g`, `i`, `s` and `u`. Each option and its ordered entry agree with membership in the input. | Matcher compilation, string formatting and observable property reads are separate. |
| [Scalar equality](numbers.rs) | R2 | Both operands must be Boolean, Number, String or BigInt. Matching kinds compare directly. Different kinds require numeric comparison for loose equality and are unequal for strict equality. | Callers classify values after absence checks. Conversions, object hooks and execution are outside the proof. |
| [Interval comparison](numeric.rs) | R2 | A comparison of nonempty integer intervals folds to a Boolean exactly when every pair yields that Boolean. | MIR supplies intervals and the results for less, equal and greater. |
| [Integer carriers](numeric.rs) | R2 | Exact join finds the least fixed range covering both operands when one exists. The wrapping join uses U64 as its top element. All fourteen numeric tag codes decode to the designated case. Other codes are rejected. | The two orders differ for signed values. Layout and emitted conversions require separate checks. |
| [Integer coverage](../runtime/abi/src/layout/numeric.rs) | R2 | Coverage returns the narrowest fitting width, preferring unsigned for nonnegative values, and the largest interval that fits every viable carrier. | Carriers are signed and unsigned integers of 8, 16, 32 or 64 bits. With no fit the interval spans all of i128. |
| [Widening](values.rs) | R2 | The first expansion takes the exact hull. Later expansions extend only moving endpoints to the limits of shared coverage. Storage widens on the first expansion. | The caller supplies the input range and selects storage or value semantics. |
| [Domain selection](values.rs) | R2 | A selected integer covers both operands. With at least one typed integer, selection takes a minimum width whenever a common integer exists. | A typed integer contributes its full domain. A literal contributes its observed range. Storage can keep the original representation when every fit is 64-bit. |
| [Storage joins](values.rs) | R2 | A merged domain requires lossless 64-bit storage exactly when either input is tagged numeric or a 64-bit integer. Mixing signed and unsigned 32-bit domains alone never creates that requirement. | The caller supplies the domains. Alias discovery, layout selection and emitted storage remain outside this operation. |
| [Value joins](values.rs) | R2 | A join takes the least presence and regex summaries and the union of possible promise outcomes. | Callers supply the operand facts. The proof covers the update of one value. |
| [Forward ranges](../crates/perry-mir/src/facts/value.rs) | R3 | The updated range fits exactly the integer carriers that fit both inputs. A backward request leaves stored facts intact. Updates report changes to the observed facts. | The proof connects coverage, widening, demand and observation within one value. The transfer supplies the inputs. Layout selection and emitted storage have separate obligations. |
| [Field selection](../crates/perry-frontend/src/engine/types/records.rs) | R2 | A matching hint wins. Otherwise the first matching name wins. A miss means the name is absent. | [The interner](../crates/perry-frontend/src/engine/types/mod.rs) supplies name IDs. |
| [Record fields](records.rs) | R3 | Pairing aligns names, optionality and mutability. The resulting fields and record cover both inputs. | The [table](lattice.rs) supplies canonical types, compatibility, recursive joins and interning. |
| [Field storage](../crates/perry-frontend/src/engine/types/fields.rs) | R2 | The carrier includes initial values, stores and required absences. | The table implements union and join. The model groups arrays together. |

### Property observations

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| Source read | R0 | Specialization preserves receiver and key evaluation order, effects, reference identity and the returned value or exception. | Effect discovery, candidate completeness, cache equivalence across updates and lowering remain open. |
| [Implicit calls](protocol.rs) | R3 | A known iterator probe imports open, step, value and close in order. Exact sites precede owner fallback. Opaque probes record reentry. | Resolution, call import and execution phases come from solver adapters. |
| [Property identity](property.rs) | R2 | Substitution preserves known keys. Overlap accounts for descriptor parts, deletions, symbols and [decimal indices](decimal.rs). | Callers supply names, argument values and spread positions. |
| [Direct reads](../crates/perry-frontend/src/engine/solve/property.rs) | R2 | The fast path succeeds exactly when the candidate list has an exact data entry and no conflicting write, deletion, prototype or integrity blocker. | The slot index enumerates every relevant candidate. |
| [Property calls](../crates/perry-frontend/src/engine/solve/sites.rs) | R2 | Each resolved call selects the key read by `Reflect.get`, the key written by `Reflect.set`, or every `Object.assign` source after the target. An obscuring spread gives an unknown key. Once [a possible conversion write](events.rs) is recorded, direct conversion stays disabled except for Temporal. | The frontend resolves builtin identities, supplies arguments and Temporal status, and publishes keys from source inventories. Invalidation, dispatch and hook execution remain outside the proof. |
| [Call effects](effects.rs) | R2 | A callee contributes suspension, reentry, host work, task state, allocation, repetition, unknown helper bounds and invalidation for each observed kind of heap state by disjunction. Failure and atomic construction remain local. Collection is possible on yield or non-atomic allocation. | [MIR](../crates/perry-mir/src/effects.rs) supplies direct effects and handlers. Retention, graph traversal and emitted checks have execution coverage. |
| [Fact addresses](events.rs) | R2 | Distinct facts select distinct rows. The kind fits the table and the row index leaves room for growth. | [Address calculation](../crates/perry-frontend/src/engine/solve/events.rs) assumes a 64-bit host. |
| [Subscriptions](subscriptions.rs) | R3 | Even a first read registers its callback or body. The reader list stays sorted and unique. A projected read watches the current evaluation. | The caller supplies the active site and fact. Reader lookup checks its saved position before using it. |
| [Invalidation](../crates/perry-frontend/src/engine/solve/subscriptions.rs) | R3 | A change offers every reader once, retains the active reader and clears exactly the watched cache. A covered phase preserves the cache and queue. | Callers report relevant changes. Evaluation IDs can wrap and cause extra invalidations. The sink records each offer. |
| [Key conversion](lookup.rs) | R2 | A nullish base faults before object-key conversion. | Lowering invokes the check after evaluating the operands. |
| [Runtime lookup](../runtime/std/src/json/properties/read.rs) | R3 | The nearest present slot wins. Own `undefined` shadows inherited slots. A getter receives the original receiver. The own-data shortcut agrees with lookup. | The heap supplies tags, keys, builtins, storage and a descending prototype chain. Getter execution lies outside dispatch. |

[Command fixtures](../tests/fixtures/observations) exercise boxed results. The [numeric harness](../tests/support/node_oracle.rs) checks for an `f64` after the Wasm call. The [raw probes](../tests/integration/object_test.rs) explicitly convert numeric values that would otherwise return as boxed `i32` handles.

### Scheduling

A row keeps local (descriptor part, property) pairs. Its export Q replaces argument properties with `Any` and keeps the first occurrence of each pair. A source, exported pair and consumer identify a delivery.

| Scope | Level | Guarantee | Boundary |
| --- | --- | --- | --- |
| [Projection](projection.rs) | R1 | Q distributes over ordered union. Forwarding through Q preserves overlap and the result of later extensions. | The consumer observes forwarded keys. |
| [Admission](../crates/perry-mir/src/worklist/queue.rs) | R2 | Transfers forward jobs only on strict growth. Local changes remain observable. Marked queues start empty and release each job before service. | Transfers establish their step and rank. [Hash sets](schedule.rs) require lawful equality, keys and hashers. |
| [Descriptor drain](drain.rs) | R3 | Each new local pair marks the inventory. Late consumers receive earlier exports in order. Forwarding reaches the least closure of the submission and prior facts, including cycles. | [Registration](../crates/perry-frontend/src/engine/solve/origins/inventory/graph.rs) supplies stable IDs and quiescent rows. Subscriptions require a 64-bit host. Keys and hashers obey the collection laws. |
| [Return demand](../crates/perry-mir/src/facts/requirements.rs) | R2 | Declared widths stay fixed. Other requests take the least join. | MIR supplies the signature and current demand. |
| [Call dependencies](demand.rs) | R2 | Each [update](../crates/perry-mir/src/facts/requirements.rs) offers a call argument exactly when the parameter-visible facts change. The local domain and widening flag stay private. Operation revisits depend separately on the port, demand, specialization and first-pass position. | [MIR](../crates/perry-mir/src/facts.rs) builds the dependencies and supplies the before and after states. |
| [Return delivery](sites.rs) | R2 | A pass delivers the demand captured before the first callback to every site in order. A missing row delivers nothing. | MIR builds fixed rows. The sink reports the current demand and records each application. |
| [Demand histories](demand.rs) | R1 | Pending jobs coalesce stronger requests. Growth during service can start a new pass. At quiescence the last delivery equals the least effective demand. | MIR dispatch and callbacks must realize the modeled steps. Eventual service requires fair polling and returning callbacks. |

## Time complexity

**A** counts external submissions including duplicates. In the least closure, row i has Kᵢ local pairs, Qᵢ exports and Dᵢ consumers. **R** = Σᵢ(Qᵢ + Dᵢ) counts exports and edges. **P** = Σᵢ QᵢDᵢ counts deliveries. Δ denotes growth over an extension at stable IDs.

| Scope | Level | Bound | Boundary |
| --- | --- | --- | --- |
| [MIR cleanup](../crates/perry-mir/src/pipeline.rs) | R0 | At most F + U local visits for F initial functions and U distinct (function, round) pairs changed by cleanup, inlining or intervening rewrites. Pending edits coalesce. | [Pass counts](../crates/perry-mir/src/tests/optimization.rs) exercise inlining. Passes must report changes and identify the edited function. The inliner still scans the module. |
| [Wasm cleanup](../crates/perry-codegen/src/lib.rs) | R0 | Each function gets one final visit plus one visit per round that changes its body. | Control flow simplification and dead code elimination must report changes and preserve other functions. The bound excludes the work inside each pass. |
| [Known folds](../crates/perry-frontend/src/engine/types/idx/keys.rs) | R2 | A mapped slice of alternative IDs projects through the first missing or differing answer, or to the end on agreement. Each result satisfies its projection contract. The unconsumed suffix stays intact. | [Literal comparisons](../crates/perry-frontend/src/engine/types/literals.rs) use a fold at each level. The bound counts projections in the supplied iterator. It excludes argument preparation, separate traversals and work inside each callback. |
| [Queue](schedule.rs) | R2 | The increase in starts plus pending is at most the increase in rank. Unit changes on the stack give equality. | Count marked jobs per key and stack jobs in total. Direct insertions count separately. |
| [Descriptor delivery](drain.rs) | R3 | Exactly ΔP internal offers and indexed reads, A + ΔP submissions, ΔR service starts and A terminal misses. Each inspection attempts one registration. | Each [drain](../crates/perry-frontend/src/engine/solve/origins/inventory/transfer.rs) processes one external submission from quiescence. Probes count accesses through the checked interface. |
| [Widening](values.rs) | R2 | Each widening reaches a new [endpoint](numeric.rs). With B distinct carrier limits including the two extremes, one accumulator widens at most B times and changes range at most B + 3 times. The three other steps are leaving bottom, one exact expansion and reaching unknown. | Applies to value, return and storage joins. Ordinary exact interval joins can advance inside one carrier. |
| [Forward scheduling](values.rs) | R1 | Per dependency and job, starts plus pending grow by at most the range rank increase plus updates to other visible facts at a fixed range. | [Dispatch](../crates/perry-mir/src/facts.rs) routes each visible update once. Seeds, repeated edges and independent requests count separately. |
| [Return scheduling](demand.rs) | R1 | From bottom, starts plus pending per result never exceed its demand rank. A service of T distinct sites accounts for T applications. | The history follows the admission and polling rules. Each incoming request costs an additional check. |
| [Return sites](../crates/perry-mir/src/facts/requirements/sites.rs) | R2 | Each pass makes one selection, including a miss. A hit returns the exact row. Delivery visits all T elements of a row of length T in order and terminates. | The row exposes only a forward iterator. Its contract covers visits. Dispatch, individual loads and callback work lie outside this bound. |
| [Reachability](../crates/pliron-control/src/lib.rs) | R0 | Each distinct reachable node expands once per traversal. [Escape analysis](../crates/perry-mir/src/facts.rs) follows references from retained values. [Layout planning](../crates/perry-mir/src/facts/heap/specialize.rs) works backwards from numeric cells. | Insertion preserves indices. Successor discovery and repeated edge offers cost extra. |
| [Sequence ownership](../crates/perry-mir/src/append.rs) | R0 | After indexing, one component pass solves the function and value dependencies. Recursive calls require independent evidence of freshness. | The linear bound covers nodes and edges. Discovering aliases, checking uses and liveness have separate costs. |

From empty rows the drain takes O(A + Σᵢ Kᵢ + ΔR + ΔP) work with expected constant-time lookups and amortized vector growth. Linearity in submissions, facts and edges requires ΔP to be linear in those inputs. Reader fan-out, cross-context imports, specialization and reactivation have separate costs.

## Space complexity

| Scope | Level | Live logical records | Boundary |
| --- | --- | --- | --- |
| [Rows](projection.rs) | R2 | A row keeps Kᵢ local entries and Dᵢ consumers. Exports share the local prefix until the first changed key. The extra suffix has at most Qᵢ entries. | The count covers logical entries. The membership index also marks each distinct wildcard part. |
| [Drain](drain.rs) | R3 | At most ΔR pending jobs. Each service indexes its source directly and drains to an empty queue. | Verus erases event and position traces. The bound excludes capacity, interned history and process memory. |
| [Marked queue](schedule.rs) | R2 | At most one pending entry per job. | Marks match pending jobs exactly. [Cancelable reader waves](../crates/perry-frontend/src/engine/solve/scheduling.rs) can retain stale entries and have only execution coverage. |

## Verification

Run the [Verus crate](verify.rs) from the repository root. [CI](../.github/workflows/ci.yml) supplies the [pinned tools](verus.nix) through `nix shell .#verus -c`. Cargo builds the same executable bodies without Verus. Append `--compile --emit=dep-info=perry.d` to list the source files included in verification.

```sh
rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
```
