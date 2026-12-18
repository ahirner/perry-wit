# Compiler guarantees

## Refinement

| Level | Evidence for one claim |
| --- | --- |
| R0 Specification | A stated relation between inputs and observations |
| R1 Model | Verus proves the mathematical claim |
| R2 Primitive | Verus checks the executable Rust operation against that claim |
| R3 Composition | Verified producers establish the preconditions of verified consumers within the named boundary |
| R4 End-to-end | The entire path from the stated input to the observable result refines the specification |

Each row names the point where verification ends. Tests, measurements and mutation controls supply separate evidence. [Semantic ownership](ownership.md) maps decisions to callers.

## Correctness

### Precision

| Scope | Guarantee | Level | Boundary |
| --- | --- | --- | --- |
| [Precision order](laws.rs) | A least upper bound is idempotent, commutative, associative and monotone. Strict growth increases rank. | R1 | Each domain supplies a partial order and rank. |
| [Shared update](../runtime/abi/src/join.rs) | A join extends the least summary of earlier offers. An offer advances it exactly when the previous summary excludes the input. | R2 | The trait requires a least join. Its checked instances cover [absence](absence.rs), [delivery](execution.rs), [regex shape](lattice.rs) and their option lifts. |
| [Record join](records.rs) | Aligned fields agree on name, optionality and mutability. Each joined field covers both inputs. The rebuilt record admits every input observation. | R3 | [Pairing and reconstruction](../crates/perry-frontend/src/engine/types/records.rs) use a canonical type table. Field access, compatibility, the recursive join of the supplied pair and interning are adapters. Completeness requires distinct target names. |
| [Storage](../crates/perry-frontend/src/engine/types/fields.rs) | The chosen type includes both the initial and stored values, including added absences. | R2 | [Denotations](lattice.rs) treat arrays as a common carrier. The table supplies sound coverage checks, unions and joins. Element layouts, physical readers and conversions have execution coverage. |
| [Numerical widening](../crates/perry-mir/src/facts/carriers.rs) | A widened interval covers both inputs and retains every viable fixed carrier. Backward demand leaves the forward interval unchanged. | R0 | [MIR tests](../crates/perry-mir/src/tests/facts.rs) check these distinct obligations. [Guarded casts](../tests/integration/optimization_test/boundaries.rs) check the emitted instruction and wrapping outside the guard. |

### Property observations

A specialized read must preserve the completion, returned value or exception, object identity and ordered effects of ordinary lookup at the point of use. This source-level law is R0. It includes evaluation of the receiver and key.

| Scope | Guarantee | Level | Boundary |
| --- | --- | --- | --- |
| [Iterator registration](protocol.rs) | Successful planning records open, step, value and close in order at the active expression or the owner fallback. Exact sites take priority. | R2 | The registry starts valid. Runtime resolution supplies a target on success. Discovery and failure paths use execution tests. |
| [Implicit call](../crates/perry-frontend/src/engine/solve/protocol.rs) | A known probe imports those four calls using the opened state. An opaque probe records reentry. A missing route produces no import. | R3 | The checked path constructs sites and arguments. [Solver adapters](../crates/perry-frontend/src/engine/solve/runtime.rs) supply probes and import concrete writes, aliases and throws. |
| [Key identity](property.rs) | Substitution preserves a known literal or parameter and widens an unresolved argument. Overlap respects descriptor parts, deletions, symbols and [decimal indices](decimal.rs). | R2 | Callers provide arguments, spread position, names and numeric-name classification. |
| [Direct slot](../crates/perry-frontend/src/engine/solve/property.rs) | An exact data candidate wins iff the supplied chain contains one and contains no overlapping alternative, deletion, prototype or integrity blocker. | R2 | [Candidate indexing](../crates/perry-frontend/src/engine/solve/origins/slots.rs), sparse guards and eligibility are execution-only. The cursor supplies each candidate once. |
| [Registration](subscriptions.rs) | A read adds the current callback or body to the fact, even on first materialization. A projected read marks the current evaluation. Other rows survive. | R3 | [Fact addressing](events.rs) and [row initialization](../crates/perry-frontend/src/engine/types/idx/dense.rs) compose on a 64-bit host. The reader list implements unique insertion. |
| [Invalidation](../crates/perry-frontend/src/engine/solve/subscriptions.rs) | A change offers every reader, retains the active reader and clears its projected cache before returning. An unwatched fact leaves the cache intact. | R3 | The caller publishes every relevant change. Queue insertion and the concrete stores implement their contracts. Reusing an evaluation number can trigger an extra clear. |
| [Effect timing](execution.rs) | An increased delivery threshold triggers notification. Reoffering a covered phase leaves the subscription and pending work unchanged. | R3 | The importer supplies the execution phase and affected fact. |
| [Key coercion](lookup.rs) | An object key on a nullish base records the key error before conversion. | R2 | The check receives evaluated operands. Lowering orders evaluation and calls the check. |
| [Runtime lookup](../runtime/std/src/json/properties/read.rs) | The nearest present slot wins. Undefined shadows inherited entries, a tombstone permits fallback, and an indexed barrier ends traversal. | R3 | Heap adapters provide tags, storage, builtins, keys and a descending prototype chain. |
| [Dispatch](lookup.rs) | A successful own-data shortcut agrees with ordinary lookup. General lookup selects a value, a nullish fault or the getter paired with the original receiver. | R3 | The heap keeps private pairs out of values. Getter invocation, exception propagation and emitted Wasm use execution tests. |

### Descriptor propagation

An inventory exports an ordered image **Q** of local (descriptor part, key) pairs. Q replaces symbolic argument keys by `Any` and keeps the first occurrence of each resulting pair.

| Scope | Guarantee | Level | Boundary |
| --- | --- | --- | --- |
| [Substitution](boundary.rs) | Q(K ∪ Δ) = Q(K) ∪ Q(Δ) for ordered union. Forwarding through Q preserves selector overlap, including after future extensions. | R1 | The consumer observes forwarded keys. Local alias, value and order information remains separate. |
| [Admission](../crates/perry-frontend/src/engine/solve/origins/inventory/transfer.rs) | Each fresh local descriptor requests notification. Only a new export or consumer appends a forwarding job. | R3 | A valid row, stable insertion order, key-store operations and hashing laws are required. The graph acts on the notification result. |
| [Service](ratchet.rs) | Publishing a key reaches each consumer once. A late consumer receives each existing export once in order. | R3 | The service receives the scheduled input, a valid row and an empty batch. The [graph](../crates/perry-frontend/src/engine/solve/origins/inventory/graph.rs) chooses the row and drains the batch. |

## Scalability

For one persistent inventory row, **A** counts submissions after registration, including duplicates. **K** counts distinct local pairs, **Q** the size of their image, **Q₀** the initial image size and **D** distinct consumers. An initially populated row has zero consumers. Each obligation is identified by its source row, exported pair and consumer. Cache replacement creates no obligation.

### Time complexity

| Scope | Structural bound | Level | Boundary |
| --- | --- | --- | --- |
| [Admission](boundary.rs) | A submissions add A primary offers. Copying an existing prefix and later image offers together cost at most K entries from an empty store. | R2 | The adapter implements one lookup per offered key and a linear snapshot. Hash collisions and resizing are separate. |
| [Accesses](scan.rs) | A late scan probes each export in order and the terminal miss. A broadcast visits the consumer set and performs zero key probes. | R2 | [Position tokens](../crates/perry-frontend/src/engine/solve/origins/inventory/scan.rs) count calls at the key-store boundary. The hash iterator supplies its elements. |
| [History](ratchet.rs) | The row appends Q − Q₀ + D jobs. It delivers precisely the Q × D distinct obligations, with at most Q × D + D indexed probes. | R1 | Each queued job receives one service. Consumers stay fixed while a published key waits and exports stay fixed for a waiting inspection. The theorem composes the checked admission and service contracts under these scheduling premises. |
| [Source growth](../crates/perry-frontend/src/engine/solve/origins/tests.rs) | On a fixed edge, extending a source set visits only newly attached origins. An equivalent singleton resubmission leaves descriptor deliveries unchanged. | R0 | Execution tests distinguish origin visits from tree comparisons and word reads. A new edge can visit established origins. |
| [Worklist](../crates/perry-mir/src/worklist.rs) | Pending work contains at most one live entry for each reader. Cancellation followed by reactivation moves the reader to the tail. | R0 | [Execution](../crates/perry-frontend/src/engine/solve/mod.rs) checks order and retained slots. Each submission can still probe the marks table. |
| [Specialization](../crates/perry-mir/src/facts/binding.rs) | A current binding waits for relevant evidence before reselection. | R0 | [Execution](../crates/perry-mir/src/tests/facts.rs) distinguishes activation, argument changes and return demand. Arity, candidate count and context growth remain separate inputs. |

Row work is output-sensitive. With constant expected lookup and insertion, linear iteration and amortized vector growth, it is O(A + K + D + QD). It is linear in K + D when submissions and distinct deliveries are linear in those inputs. Whole-compiler cost also includes context creation, repeated imports and reactivation. Separate measurements count body visits, imports, projection scans and live subscriptions.

### Space complexity

| Scope | Live logical bound | Level | Boundary |
| --- | --- | --- | --- |
| [Inventory](ratchet.rs) | The row owns one header, K local entries, D consumers and at most Q additional image entries. | R2 | Accounting covers the declared row fields and logical membership. The service history is erased. |
| [Batch](ratchet.rs) | A service emits D entries for a key or Q entries for an inspection. The history bounds outstanding jobs by total admissions to the queue. | R1 | The graph must consume each job once. Vector capacity, interned history outside the row, bytes and RSS require measurement. |

## Verification

The [Verus crate](verify.rs) includes the Rust bodies that Cargo builds. [Nix](verus.nix) pins the verifier, its matching host Rust toolchain and Z3 independently of the compiler toolchain. The [driver](check.py) requires whole-crate verification, `--no-cheating` and explicit target coverage. The 64-bit subscription proof leaves the wasm32 compiler build under execution coverage.

```sh
nix develop -c python3 -B proofs/check.py
nix develop -c python3 -B proofs/mutate.py
```

[Mutation controls](mutate.py) rebuild a control and isolated production defects. Each target must change its executable verifier representation and fail the named obligation. Work defects preserve observations and pass the semantic checks. The retention defect also preserves work.

[Observation fixtures](../tests/fixtures/observations) exercise the source-level law. The [raw Wasm harness](../tests/integration/object_test.rs) expects an f64 result. A boxed dynamic result fails that admission check. The numeric probe converts explicitly, and the command harness exercises the uncoerced result.
