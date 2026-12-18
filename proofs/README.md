# Compiler guarantees

## Refinement

| Level | Evidence for one claim |
| --- | --- |
| R0 Specification | A stated relation between inputs and observable results |
| R1 Model | Verus proves a theorem about the model |
| R2 Primitive | Verus checks the executable Rust operation against its contract |
| R3 Composition | Verified producers establish the preconditions of verified consumers within the named boundary |
| R4 End-to-end | The entire path from the stated input to the observable result refines the specification |

The last column names the assumptions or adapter at the proof boundary. Tests, timings and mutation controls supply separate evidence.

## Correctness

### Precision

Each domain defines its precision order. A least join includes both inputs and lies below every legal common upper bound. [Semantic ownership](ownership.md) identifies the production owners and their consumers.

| Scope | Invariant | Level | Boundary |
| --- | --- | --- | --- |
| [Order](laws.rs) | A least join is idempotent, commutative, associative and monotone. A change strictly raises the rank. | R1 | Each domain establishes its order, legal elements and rank. |
| [Monotone updates](../runtime/abi/src/join.rs) | Advancement occurs exactly when the incoming fact adds information. Reoffering a summarized input preserves the summary. | R2 | The implementation supplies a least join in its order. |
| [Immediate type joins](lattice.rs) | A successful join is least in the solver order. A pending slot lies below `NEVER`, and `DYNAMIC` lies below `OPEN`. Numbers compare by value inclusion, as do booleans. | R2 | The table supplies canonical forms and denotations. Distinct concrete types outside those families require structural comparison. |
| [Contextual acceptance](admission.rs) | An accepted direct check implies value inclusion. Result checks accept every inclusion within the numeric or boolean family. | R2 | Inference and storage can impose stricter requirements. The caller chooses the context. |
| [Literal widening](numbers.rs) | Widening maps a string, number or boolean literal to its primitive type and preserves other types. | R2 | [Form::widened](../crates/perry-frontend/src/engine/types/idx/form.rs) takes the form and its type handle. Storage also has rules for integer domains. |
| [Union reduction](unions.rs) | Flattening preserves values. Grouping preserves both booleans and chooses the least admissible numeric and regex summaries. A promise conflict permits widening to the full value set. | R3 | [Union construction](../crates/perry-frontend/src/engine/types/unions.rs) assumes canonical type forms, valid flattened alternatives and value-preserving interning. |
| [Bounded type joins](../crates/perry-frontend/src/engine/types/algebra.rs) | Both inputs survive. A depth or nesting cutoff can yield `OPEN`. | R2 | Structural adapters preserve prior observations. `OPEN` and `DYNAMIC` have equal value sets and distinct uses. |
| [Record fields](records.rs) | A successful eligible join pairs fields by name. Each merged field admits the values of both corresponding inputs. | R3 | The record adapter supplies distinct names, recursive child merges and interning. |
| [Storage summaries](storage.rs) | The field scan records possible references, functions, null and undefined. | R2 | Pliron layout selection and emitted readers consume the summary. |
| [Integer carriers](numeric.rs) | A successful selection has minimum width among fixed carriers containing the interval. | R2 | The caller supplies integer endpoints. |
| [Consecutive doubles](carriers.rs) | A known interval passes the exact-number check iff both endpoints lie in [−2⁵³, 2⁵³]. Bottom passes. Unknown fails. | R2 | The check concerns the whole band of consecutive integers. Scalar classification supplies the endpoints. |
| [Numeric fallback](../crates/perry-mir/src/facts/carriers.rs) | A tagged numeric fact requires tagged storage. A fixed integer requires it when its domain exceeds the consecutive band and the caller lacks an exact alternative. | R2 | The argument adapter checks optionality. Arithmetic and layout callers supply their evidence for an alternative. |
| [Mixed values](value.rs) | A storage or specialized merge preserves the need for a lossless carrier if either input requires one. | R3 | The proof composes fact and value merges. The original-representation path can retain its declared carrier. Layout selection and the emitted operation have execution coverage. |
| [Value coverage](value.rs) | A forward merge admits both ranges. Each step that skips widening computes the least range. | R3 | Inputs carry valid MIR facts. Conversion at a return boundary has its own contract. |
| [Carrier preservation](carriers.rs) | Widening keeps every eligible integer carrier containing both inputs. | R3 | Storage and specialized literals retain all choices. Fixed widths require their whole domain. The backend chooses the representation. |

### Propagation

| Scope | Invariant | Level | Boundary |
| --- | --- | --- | --- |
| [Incremental closure](fixed_point.rs) | An offer adds exactly the newly enabled obligations. Service discharges a disjoint batch. At quiescence the facts form the least solution. | R1 | Monotone premises, exact scheduling, covered discharges and facts justified in every solution. |
| [Queue order](worklist.rs) | Pending jobs keep the order of their last activation. Repeated offers coalesce. Reactivation after cancellation appends. | R2 | The membership adapter preserves job identity. |
| [Return requests](requirements.rs) | A declared result keeps its width. Otherwise strict demand growth schedules the result. A traversal sends its snapshot to every return site in order. | R2 | The caller associates the slot, demand and fixed sites. Callback effects belong to the next update. |
| [Return histories](requirements.rs) | Each stronger publication covers the previously unsent thresholds. At rest, published demand equals the least summary of effective requests. | R1 | Histories compose request, successful dequeue and delivery contracts for one result. MIR supplies distinct sites and services pending jobs. |

### Descriptor propagation

An inventory records ordered local pairs of descriptor part and property key. The exported image Q changes a symbolic argument key to `Any`, preserves the part and keeps first occurrences. A delivery is identified by the source address, exported pair and consumer address. Each address includes the origin and inspection kind.

| Scope | Invariant | Level | Boundary |
| --- | --- | --- | --- |
| [Projection](boundary.rs) | Q of an extension equals ordered union of the two images. A receiver observes the same forwarded keys from either input. | R1 | Consumers observe the projected inventory. Local reads, aliases, values, effects and ordering retain their own channels. |
| [Caller demand](seeds.rs) | The first inspection of an input or a local allocation reachable by a caller schedules its subscribers. Queued and immediate deliveries both qualify. | R3 | The caller supplies origin identity and delivery timing. Value projection uses the same eligibility test. Its handling of deferred calls is execution-tested. |
| [Publication](notifications.rs) | A fresh local key invalidates subscribed readers. Only a new export schedules forwarding to existing targets. | R3 | The key store supplies ordered membership and snapshots. |
| [Drain](drain.rs) | Starting from supplied seeds and inspections, propagation reaches the least closed set of local keys, including cycles. | R3 | The directory and graph start established. Each propagation drains its queue. |
| [Discharge](discharge.rs) | A late inspection receives prior exports once. Each enabled identity is issued exactly once across extensions. | R3 | Stable addresses, append-only facts and edges. A new inspection starts at quiescence. |
| [Source difference](changes.rs) | A step yields the least remaining member of the current set absent from the prior set. A miss means the difference is empty. | R3 | [Word membership](words.rs) and [ordered traversal](walk.rs) compose over canonical sets supplied by the catalog. |
| [Connection](connections.rs) | A new source reaches the target once per added membership. Existing dependencies survive subsequent offers. | R3 | The catalog supplies the source set and the mapping to inventory rows. |

### Property observations

| Scope | Invariant | Level | Boundary |
| --- | --- | --- | --- |
| [Generated calls](protocol.rs) | An implicit iterator step selects the registered target and applies the call effects for the caller, including a site lacking a lexical expression. | R3 | HIR traversal, concrete callee resolution and summary construction supply the plan. |
| [Property identity](property.rs) | Substitution preserves a known key and descriptor part. An unresolved argument falls back to an unknown key. | R2 | Bindings and alias sets come from the caller. |
| [Slot selection](slots.rs) | The cursor yields overlapping writes and deletions newest first. Even a miss subscribes to later insertion. A projected value also watches its slot in the active evaluation. | R3 | Tables supply complete records. [Projection](../crates/perry-frontend/src/engine/solve/origins/projections.rs) groups results by part and key. |
| [Field layout](slots.rs) | The same cursor feeds layout. The result covers the initial type and every matching slot. Subscriptions preserve all projection stamps. | R3 | Type extensions preserve spelling and numeric names. The storage adapter supplies valid field types. Emitted layout is outside this claim. |
| [Write ownership](../crates/perry-frontend/src/engine/solve/events.rs) | Expression points select the body. Invocation points select their callback. | R2 | [Write recording](../crates/perry-frontend/src/engine/solve/writes.rs) supplies the point and publishes the selected reader's guard change. |
| [Invalidation](subscriptions.rs) | A relevant change invalidates the active cached observation before reuse and schedules its registered readers. | R3 | The caller reports the affected fact at the execution point. Membership and memo stores implement their contracts. |
| [Inspection histories](inspection.rs) | Valid cached answers equal uncached lookup after admissible registrations, publications, connections, alias updates and clears. | R1 | A changed prototype path marks a dependency of the old path. The catalog supplies valid growing source sets. |
| [Computed keys](lookup.rs) | A nullish receiver fails before object key coercion. | R2 | Lowering evaluates the receiver and key expression. The runtime adapter supplies tags and errors. |
| [Lookup](lookup.rs) | The nearest live entry wins. Present undefined shadows inherited entries. Integer-indexed barriers stop traversal. | R3 | The heap supplies own entries, built-ins and a valid prototype chain. |
| [Dispatch](../runtime/std/src/json/properties/read.rs) | Data reads return the selected value. Accessors receive the original receiver. | R3 | The host performs the call and transports its completion. |
| [Source evaluation](../tests/fixtures/observations) | A saved result retains identity. A later read sees intervening alias writes. The receiver runs once. Optional access can skip the key. Computed access evaluates the key expression once before a null-base error. | R0 | Execution covers HIR construction, exceptional exits, lowering, Wasm storage and actual getter effects. |

### Specialization

| Scope | Invariant | Level | Boundary |
| --- | --- | --- | --- |
| [Constraints](value.rs) | Value information grows forward. Demand grows backward. A requirement for the original representation restricts specialization. | R2 | Callers select alias, effect and representation facts. |
| [Call selection](selecting.rs) | A complete signature resolves to an exact context or the family summary. An unchanged current selection stays current. | R2 | Port changes, family extensions and the summary adapter supply the admissible history. |
| [Local placement](sharing.rs) | Among compatible groups, choose minimum resulting width, then minimum growth, then earliest position. Prior clients remain covered. | R2 | Candidates belong to the supplied family. Global context formation and emitted code remain outside this choice. |

## Scalability

### Input measures

| Boundary | Measures |
| --- | --- |
| Scan | N entries. For a named member, M counts the matching slot and any applicable deletion. Cₖ counts computed members, computed deletions and own-key selectors in the same column. |
| Source connection | B submissions, including repeats. From an empty set, P additions and D removals give Δ = P + D. H is the radix height, b the branching factor and L the maximum leaf width in words. |
| Descriptor graph | A external offers, including initial row offers and repeats. S distinct seeds, R rows, E inspection edges, I directory extent and C connection identifiers. W counts reader memberships at the start of a wave. |
| Least solution | Row i has Fᵢ local keys, Xᵢ exported keys and Eᵢ targets. F and X denote the sums over rows. J = Σ XᵢEᵢ counts distinct enabled deliveries. |
| Return slot | U requests including repeats, T distinct fixed return sites. Δr is the current demand rank less the initial rank. |
| Call site | V visits, Pₛ relevant signature changes, N input positions, Hₛ input plus result arity, K precise context limit. |

### Time complexity

| Scope | Structural guarantee | Level | Boundary |
| --- | --- | --- | --- |
| [Finite growth](fixed_point.rs) | Service starts plus pending jobs stay within rank growth plus initial pending jobs. Every service decreases the remaining height plus pending count. | R1 | A new job requires strict growth. Termination requires finite height, finite steps and eventual service while work remains. |
| [Ordered scan](scan.rs) | Each position occurs once in order. A traversal issues N probes plus one for a requested terminal miss. | R2 | A [position](../crates/perry-mir/src/scan.rs) records an access through the scan supplied by its caller. The adapter implements that access. |
| [Queue operations](worklist.rs) | Each offer tests membership and pushes only on admission. A FIFO pop probes once and clears a mark on a hit. A wave visits each resident entry once and requeues each live job once. | R2 | The marks adapter preserves identity. Each cancellation probes its mark. Compaction also scans the residents and restores the survivors. |
| [Wave histories](worklist.rs) | Restores plus remaining stale entries ≤ successful cancellations. Pops plus resident entries equal fresh activations plus restores. Pushes equal fresh activations plus restores plus emitted jobs. | R1 | From an empty queue, each mark access belongs to an offer, cancellation, pop or restore. Live, canceled and emitted jobs partition fresh activations. |
| [Cache retention](subscriptions.rs) | A guard-write notification preserves the entire read cache. Other notifications preserve it unless the active reader watches the changed fact. | R2 | Callers distinguish guard changes from storage and shape changes. Evaluation boundaries clear the cache. Reused evaluation numbers can conservatively mark older projections as watched. |
| [Column traversal](slots.rs) | Layout, exclusivity and projection read at most the head plus the rows of the target column. Each cursor step removes one row. The bound spans all yields. | R2 | The table supplies the rows and index. The iterator retains the verified cursor. |
| [Named slots](slots.rs) | After the head probe, a named read examines at most M + Cₖ rows. The index can probe the exact key and its deletion, including misses. | R2 | Exclusivity can also query prototype, integrity, getter and setter guards in order. |
| [Absent named slot](slots.rs) | If the name has neither a data slot nor a deletion, exclusivity probes only the head row when present and skips all guards. | R2 | The exact-key index supplies the two absence facts. Full lookup still considers overlapping writes. |
| [Symbol queries](slots.rs) | After the head probe, a symbol query examines at most Cₖ rows. Named members and their deletions contribute zero. | R2 | Symbols and unknown keys share the computed chain. |
| [Singleton comparison](partition.rs) | Comparing an inline origin with a stored set reads one pool word if the set spans one word, zero otherwise. The result is exact set equality. | R2 | The catalog supplies the node and word slice. |
| [Source partition](link_cost.rs) | A submission visits the root and at most bH more regions per changed membership. Only the root can compare a singleton. Each addition issues one inspection. | R3 | The catalog supplies canonical sets and the row mapping. Word positions can require a [tree descent](radix.rs). Each inspection can propagate changes. |
| [Source history](source_updates.rs) | Regions ≤ B + bHΔ. Comparison reads ≤ B. Traversal probes including misses are ≤ LΔ + P + Δ on the current set and ≤ LΔ + D + Δ on the prior set. Requests equal P. | R1 | Histories compose the connection contract for one context. A growing set has Δ equal to its current size. |
| [Admission](complexity.rs) | Destination probes equal A + J, including duplicates. F ≤ S + J. | R3 | Starts empty. Registration, publication and propagation count external offers separately from internal deliveries. |
| [Termination](drain.rs) | Each service reduces the sum of pending jobs and exports still missing from X. Each intermediate set of local and exported keys lies within the least solution. | R3 | The supplied rows and edges stay fixed during service. The finite upper solution contains every seed and its image. |
| [Graph service](discharge.rs) | A drain pops at most the increase in X + E jobs, plus one empty probe. A newly exported key visits its targets. A new edge scans the prior image once, including a terminal miss. | R3 | J counts projected deliveries. The hash-set iterator supplies the targets. |
| [Image construction](boundary.rs) | Each row copies at most one prefix. Copied entries plus later image offers ≤ Fᵢ. | R2 | The key store supplies ordered snapshots and insertion. |
| [Reader notifications](notifications.rs) | Alerts plus remaining memberships ≤ W plus new local keys. Each alert submits a job, even when it coalesces. | R3 | A wave has fixed rows. Subscriptions outside the wave contribute to its initial W. |
| [Uncached inspection](inspection.rs) | Each source issues one inventory request. Each row contributes one probe per entry plus a terminal miss. Every entry and any unknown key get an insertion attempt. | R3 | The catalog supplies source identities and inherited keys. Repeated uncached inspections pay for their own inputs. |
| [Demand history](requirements.rs) | Each of U offers can enqueue only on strict growth. Starts plus pending ≤ Δr ≤ the height from no demand to the original representation. | R1 | The history composes one slot’s requests and successful dequeues. |
| [Return traversal](../crates/perry-mir/src/facts/requirements.rs) | Each service probes T sites in order and submits the captured demand once at each site. | R2 | The return adapter supplies fixed sites. Callback work belongs to the consumer. |
| [Selection history](selecting.rs) | Readiness probes ≤ V + N. Attempts ≤ 1 + Pₛ. With d cached distances and g admitted family entries, position reads ≤ (d + g)Hₛ, compared fields ≤ dHₛ, corrections ≤ PₛK and candidate reads ≤ (Pₛ + attempts)K. | R1 | Fixed arity and cap, append-only family. A summary counts once in g. The history composes the checked [selection](choices.rs) and [revision](signals.rs) steps. |
| [Family admission](family.rs) | Each family admits at most K precise contexts and one summary. Creating the summary visits at most K candidates and K times the summary arity in fields. | R2 | The solver supplies the cap and creates families. |
| [Local placement](sharing.rs) | Placing a signature visits every supplied group once and compares at most its arity in fields per group. | R2 | The caller forms the candidate family. |

The graph bound is output-sensitive. One export per row gives J ≤ E. Fan-out bounded by a constant c gives J ≤ cF. Either condition yields linear propagation in submissions, live facts and edges, plus initial waiters. Fixed radix parameters give linear traversal in B + Δ. A fixed candidate cap gives linear selection in visits, changes and arity.

These bounds count operations within one boundary. Indexed access assumes constant time, hash operations expected constant time and container growth amortized cost. Whole-program work also depends on family count, context growth, cross-boundary imports and repeated submissions.

### Space complexity

| Scope | Live logical records | Level | Boundary |
| --- | --- | --- | --- |
| [Queue](worklist.rs) | Stale entries ≤ live jobs at operation boundaries. An empty queue retains zero entries. | R2 | Marks and backing capacity have separate costs. |
| [Row storage](ratchet.rs) | Each row holds its identity, Fᵢ local entries, Eᵢ targets and at most Xᵢ projected entries. | R2 | Field accounting covers owned row records. The key store implements membership. |
| [Descriptor graph](drain.rs) | The directory spans I positions. Pending jobs ≤ X + E. Each scratch batch holds at most max(X, E) entries. | R3 | The least solution bounds both intermediate and final rows. Discharge history is erased. Connection storage depends on C. |
| [Selection cache](selecting.rs) | A site retains d ≤ K distances, one per inspected candidate. | R1 | Signature storage and the solver’s family index have separate owners. |

Logical records count elements. Capacity, obsolete interned sets outside the graph, bytes and process RSS require separate measurement.

## Verification

[The Verus crate](verify.rs) includes the Rust bodies compiled by Cargo. The [driver](check.py) runs the pinned verifier with `--no-cheating` and checks coverage. Ordinary builds erase proof state.

```sh
nix develop -c python3 -B proofs/check.py
nix develop -c python3 -B proofs/mutate.py
```

[Mutation controls](mutate.py) rebuild a control and each production defect. The verifier must reject the intended obligation in the changed executable body. Work controls preserve observations and pass semantic verification. A space control must also preserve the work proof. The driver uses executable IR only to compare bodies after verification.

[Observation tests](../tests/integration/object_test.rs) use a numeric probe for the raw Wasm export. The numeric harness expects an f64 result. A dynamic result can be a boxed pointer and fails that admission check. The command harness exercises the uncoerced result.
