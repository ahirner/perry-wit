# Observable semantics

This is the specification for the relational compiler. The [inventory](README.md) records how far the executable proofs reach.

## Observation

An observation is a question at a particular use. Write `observe(state, question)` for the required answer. A representation is adequate if reading its encoding answers every permitted question correctly. Two states can share an encoding only when all those answers agree. The questions include what a read returns, whether a property exists, whether two references denote the same allocation and how a call completes. The compiler can compute these answers on demand. An execution exposes ordered effects, its normal result or exception, and the state accessible to future operations. A WIT port also observes whether its declared contract accepts the result.

The abstract state separates three domains.

| Domain | Information it retains |
| --- | --- |
| Values | Possible present values, numeric bounds, refinements, null, explicit undefined and absent fields. Bottom has no witnesses. A missing input cannot authorize a specialization. |
| Identity | An allocation or dynamic binding and the paths through which it can be observed. Two references to the same allocation remain aliases through casts. A new activation and a new per-iteration binding may require fresh identities. |
| Representation | A carrier, a way to access it and any check required before the use. Register width, boxing and storage location are implementation choices. |

A member operation observes its base, receiver, evaluated key and direction. An accessor can observe a different receiver from the object supplying its descriptor. An absent field and one containing undefined can agree on a read and disagree on membership. A wire option can identify values that a guest membership test distinguishes.

## Equivalence

Write `x ≡[O] y` when every observation in O gives the same answer on x and y. If `A ⊆ B`, then `≡[B] ⊆ ≡[A]`. A consumer that asks fewer questions admits at least as much sharing.

The observation set depends on the consumer. Layout equality includes the template, the observed register and result layouts, and the corresponding callees along every finite call path. This definition also applies to recursive functions. Start with one class, then distinguish members by their local observations and the current classes of their callees. Every proper split adds a representative. A fixed partition must be stable, and every other stable partition must refine it. Sharing an emitted body does not identify the allocations it creates.

For an analysis quotient q and closure C, exact reuse requires `q(C(S)) = Cq(q(S))`. Rule preservation gives the forward inclusion. For the reverse inclusion, the image of the original closed state must itself satisfy all quotient rules. Combining premises from two callers can violate that condition. A conservative approximation may only justify an optimization after a guard. A module binding has a single logical location. A call need only depend on the observations it reads there.

## Congruence

For every permitted operation, equivalent inputs must lead to corresponding outcomes and equivalent successor states under the next observation set. The condition quantifies over continuations, including operations through aliases. Equal field contents today cannot justify merging two independently writable records.

### Calls

A summary gives effects relative to formal inputs and outside state. A binding b maps each formal identity to an actual identity, and each local to its activation. Instantiate the entire effect under the same b. Fresh results have their own names. Repeated occurrences of an input map to the same actual even when several formals alias it.

| Source operation | From | To |
| --- | --- | --- |
| `x = y` | b(y) | b(x) |
| `x = y[k]` | slot(b(y), b(k)) | b(x) |
| `x[k] = y` | b(y) | slot(b(x), b(k)) |
| `return x` | b(x) | result of this invocation |
| `throw x` | b(x) | exception channel of this invocation |
| Expose x | b(x) | escape channel of this invocation |

Composing a wrapper with a callee substitutes the wrapper's actuals in all the callee's observations and effects, including writes through returned references. Its observable consequences must equal direct abstract evaluation with that binding. A callback argument contributes the effects of the callable selected at the call site. A callee writing its second input into its first cannot add a reverse edge or affect a disjoint invocation. Reusing an identity function cannot send the second caller's argument to the first caller's result.

Allocate at most one frame per member of a recursive group per admitted input context. Repeated sibling calls with the same normalized request reuse it. Recursion within the group reuses its member frames. A bound on these frames still needs a bound on the number of observable requests to imply a program-wide size bound.

### Storage and transfer

Let `H ∼ M` mean that each live binding and reachable object in source state H has a corresponding value, initialization state, identity and lifetime in machine state M. If an operation takes H to H′, the implementation must take M to some M′ with `H′ ∼ M′`, producing corresponding values or exceptions. Moving a binding must preserve visibility through all aliases and the separation of distinct live bindings.

A captured object is observed in the caller's state. Follow a formal parameter to the actual argument at the same position in its active incoming call. Stop at the first nonformal identity. Walking back through a return to the allocating function loses later writes in the caller. A strictly decreasing nonnegative rank along the bindings witnesses a finite chain.

A write through a captured reference differs from rebinding the variable. A stable initialized binding may be copied. Mutable observers need one shared location. A frame slot suffices only while all observers are local. A persistent environment can supply that location to escaping observers. A branch may defer allocation until exposure only if every alias follows the transition and no earlier exposure is possible. Capture metadata alone cannot establish those facts.

A value observation survives a carrier change when reading back the target yields the source payload or the same allocation. A guard evaluates the original operands once and reuses them on either path. A cast alone cannot justify a change in identity or a loss of precision. A WIT conversion must succeed exactly on the values admitted by the declared contract and preserve each observable payload in wire order. An invalid result must be rejected before the host can read it.

## Closure and cost

Congruence constrains individual steps. Least closure also establishes that every consequence is justified and none is missed. For seed facts S, let C(S) be the smallest set containing S and closed under all interactions. It is extensive, monotone and idempotent. A change Δ can be processed from the previous result because `C(C(S) ∪ Δ) = C(S ∪ Δ)`. A suspended reader subscribes to what it observed, including a provisional absence. A new relevant fact invalidates that answer. Subscribing late must also observe existing facts.

For a unary requirement `x R y` and local conflicts B, the greatest safe set is the complement of the least closure of B under reversed requirements. A rejected candidate has a finite path to a conflict. For example, an envelope requiring an inner layout loses permission when a write through another alias contradicts the inner layout. An unrelated component and a cycle with no reachable conflict remain eligible. Multi-premise rules require their joint antecedents. A single reverse edge cannot model them.

For disjoint old and new facts F and Δ, the new ordered pairs are `F × Δ`, `Δ × F` and `Δ × Δ`. Give each interacting pair to its later insertion. The current interaction is symmetric in the two premises and excludes self-pairs. The conclusion preserves direction. Duplicate offers do not insert facts. Charge each fresh fact one read of itself plus each earlier indexed candidate, then one offer per productive pair even if the conclusion was already present. Wildcards may meet many keys. Counting probes separately from consequences makes that cost visible.

Joins must cover every incoming observation and be least within their domain. Widening can add possibilities and must withdraw decisions whose premises no longer hold. An uncertain value needs a general carrier or a checked operation. A missing proof of safety cannot justify a specialized path.
