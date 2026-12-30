# Verification boundary

The [model](relations.md) defines observation, equivalence and congruence. Each row below names the strongest claim currently checked for that part of the compiler. R0 is a specification. R1 verifies a mathematical model. R2 verifies a production Rust operation. R3 connects a producer to a consumer for the stated observation. R4 would cover the entire observable execution. No row claims R4.

## Observation

| Path | Level | What is established | Where it stops |
| --- | --- | --- | --- |
| [Member projection](projection.rs) | R3 | `Summary::project` consumes a normalized reference and appends the specified operations. It preserves the previous prefix, base, receiver, key, read and write channels, deletion and update operands. | The parser, construction of the reference, evaluation of its operands and coverage of HIR variants are outside the claim. |
| [Values](notation.rs), [order](order.rs) and [numeric bounds](envelope.rs) | R2 | Domain inclusion, least joins for the checked orders, numeric envelopes and the distinction between absent and present observations. `TypeTable::authorization` chooses pending, direct, guarded or validated access from the supplied arms. | The caller supplies the arms. Recursive type construction, specialization after widening and the physical choice of carrier remain open. |
| [Unions](unions.rs) and [field alignment](fields.rs) | R2 | Ordered insertion preserves union membership. Field positions identify the required entries in the supplied record descriptions. | Recursive record joining and representation of an entire merged record are outside these contracts. |
| [Member binding](member.rs) and [key overlap](property.rs) | R3 | A symbolic access is bound to the selected frame with the same base, receiver, selector and direction. The interaction rules use the overlap relation. The length observation depends on the exact bytes of the name. | The name table, numeric spelling and array index classification are inputs. This does not certify every loop that uses a length bound. |

## Equivalence

| Path | Level | What is established | Where it stops |
| --- | --- | --- | --- |
| [Call interfaces](packet.rs) | R3 | For a well-formed interface, equal normalized descriptions give the same effects under any admissible actual binding. The same substitution supplies references in both the payload and the destination. Distinct formal names may alias. | Finding all aliases in source code and selecting a callable remain open. |
| [Recursive layouts](instances.rs) | R2 | `Candidates::partition` produces the coarsest stable partition for a well-formed graph. Each changing step decreases the number of possible new representatives. | Computing the graph, moving plans into emitted bodies and mapping calls to their final bodies remain open. A progress bound does not bound the cost of each scan. |
| [Specialization](kernel.rs) | R3 | Resolved requests reuse the indexed frame or launch a new one. For each template, non-root instances are bounded by one root group plus the admitted normalized requests under the table invariant. | This is conditional on the supplied grouping and admissible inputs. There is no linear bound on the number of distinct requests for arbitrary programs. |

## Congruence

| Path | Level | What is established | Where it stops |
| --- | --- | --- | --- |
| [Instantiation](agenda.rs) and [call inputs](call_input.rs) | R3 | The ordered batch for a summary uses the selected activation. Call positions, receiver, rest operations and exits follow the supplied call and signature. | This starts after projection of the call and selection of the signature. |
| [Reply delivery](packet.rs) and [activation](kernel.rs) | R3 | A resolved step preserves unrelated edges and supplies the directed reply under one binding. Activation reaches exactly the live call graph from the supplied roots and checks whether every live call has a target. | The outer scheduler, callback resolution, root selection and consistency of its initial tables are open. |
| [Capture generations](generations.rs) | R2 | `Branch::carry` specifies the fields transferred to a fresh generation, preserves initialization and value, and separates later writes from earlier generations. | The capture mode, lifetime, eligibility for snapshots and allocation of fresh locations are inputs. |
| [Captured values](instances.rs) | R3 | For any finite descending rank on the active argument chain, `Frames::payload` returns the object reached along that chain. The first nonformal identity is terminal, including returned allocations. Every successful lookup preserves the type. Nonobjects pass through unchanged. | The proof consumes registered edges and active ingress. Choosing the capture home, storing the result there and locating the environment allocation are outside it. |
| [Movement](transport.rs) and [wire ports](root.rs) | R3 | For a supplied frame plan and layouts, `FramePlan::transmit` chooses the direction, contract and transfer for parameter, argument, reply and result. The movement preserves the observable scalar or allocation identity under the writer contract. | Pliron construction, instructions emitted outside this interface and the correspondence of layouts to memory remain open. |
| [Recursive conversion](conversion.rs) | R3 | Given a shaped source and a faithful cursor, conversion succeeds exactly on values admitted by `valid` and reads back the specified payload in declaration order. | The cursor decodes descriptors, locates children, allocates and writes physical storage. Its implementation and correspondence to the declared WIT type are outside Verus. Numeric range checks for integer outputs are still open. |

## Closure and work

| Path | Level | What is established | Where it stops |
| --- | --- | --- | --- |
| [Interactions](fact.rs), [indexed replay](index.rs) and [saturation](transfer.rs) | R3 | Starting with a closed store, `Transfer::poll` computes the least extension containing the batch. It returns the first pending reader and keeps the remaining order, or reports completion exactly when none remain. Pending readers are the prior queue plus subscribers to newly observed owners. | The driver must submit each batch and process each returned reader. |
| [Work accounting](index.rs) | R3 | The executable traversal reads each fresh premise and the earlier candidates in posting order. Offers count seed attempts and productive pairs, including duplicates. A repeated offer adds no new premise. | This counts logical operations on indexed storage. Hash collisions, allocator costs and elapsed time are outside the model. |
| [Permission closure](relations.md#closure-and-cost) | R0 | Reverse reachability characterizes lost permissions and finite conflict witnesses for unary requirements. | `Dependencies::greatest` and the completeness of its input dependencies still require a connected proof. |

### Open composition

`Kernel::close` runs projection, saturation, call scheduling, activation and placement. `Transfer::plan` constructs the layout graph and packs the result. The local contracts above do not establish that these drivers preserve the hypotheses from one phase to the next. A caller can still discard a returned reader or pack a different register layout. The full HIR-to-pliron refinement theorem remains open.

### Trust and counterexamples

[The harness](verify.rs) includes production sources. Modules marked `focus` check only their annotated operations. [Adapters](adapters.rs) describe ordered set insertion and reads, hash membership, interned types and names, numeric keys, index identifiers and slice creation. The model also uses the pinned standard library specifications and a 64-bit target. WIT declaration resolution, HIR normalization, pliron, WebAssembly and host behavior are external boundaries.

Changing the spelling test from `length` to `foo` violates the name contract. Redirecting a write to another invocation, losing a directed copy through a wrapper or skipping a late notification violates the corresponding delivery or saturation law. Returning `None` unconditionally previously escaped success-only contracts on call entry, observation, reply and delivery. The current contracts constrain those exits too.

The [Verus version](verus.nix) and [CI invocation](../.github/workflows/ci.yml) define the reproducible check.

```sh
nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 --crate-type lib proofs/verify.rs
```
