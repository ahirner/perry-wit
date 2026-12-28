# Call semantics

A statement contributes a directed relation. For example, a copy from `src[i]` to `dst[j]` contributes an edge from the source element to the destination element. Both endpoints belong to one invocation. A shared implementation of `reverse` can therefore serve any number of disjoint arrays.

## Domains

A **name** denotes a formal argument, receiver, capture, allocation or local temporary. A **place** names the value itself, one of its slots, or a call's return, throw or escape channel. An array element slot summarizes all indices in its index class. Distinct slots may have the same physical format.

An **observation** carries a possible value, its object identity when it has one, and any evidence needed to use it. A missing property is an observation. A slot awaiting its first observation has the empty set. For each place the abstract value is a set of observations ordered by inclusion. A join is union. Projection onto identities forgets the values. Sharing a machine layout creates no edge.

The representation of a place must admit every value that reaches it. A direct reference additionally requires compatible storage, the same object and a valid lifetime. If a fact can change after the decision, specialize only behind a guard or use dynamic access. An unsuccessful guard performs the ordinary operation on the same operands. The host adapter must enforce the WIT type in every case.

## Direct evaluation

Let `b` map the names of one invocation to caller places. It assigns a fresh name to each distinct live allocation in the exact fragment. Aliases may have the same image. Resolving a slot uses its owner's image and the key from the same binding. Let `V(p)` be the set at place `p`. A row in the table requires the destination to contain every observation of the source.

| HIR operation | Source | Destination |
| --- | --- | --- |
| Assign `x = y` | `b(y)` | `b(x)` |
| Read `x = y[k]` | `slot(b(y), b(k))` | `b(x)` |
| Write `x[k] = y` | `b(y)` | `slot(b(x), b(k))` |
| Return `x` | `b(x)` | return channel of this call |
| Throw `x` | `b(x)` | exception channel of this call |
| Expose `x` | `b(x)` | escape channel of this call |

This is a collecting semantics for reachable effects. It retains flow direction and may forget overwrite order. It cannot justify a last-write optimization. Accessors, holes, conversions, suspension and implicit calls contribute their own effects.

## Summaries

A summary records the two symbolic endpoints of each requirement. For a binding `b`, instantiate a row `(s,t)` as `(b(s),b(t))`. The two projections of a union of bindings cannot be multiplied together. In particular two calls with images `(a,a)` and `(b,b)` permit exactly those pairs. A call that copies from `a` into `b` contributes `(a,b)` even if both already contain equal values.

The required equality is extensional. For every binding, input and pair of places, the instantiated summary contains the pair if and only if a direct operation requires it. A wrapper with binding `c` preserves this equality since instantiating each endpoint twice gives `(c ∘ b)(s)` and `(c ∘ b)(t)`. A missing binding cannot silently remove an operation.

## Closure

Let `S` contain the observations produced without following an edge and `E` the union of the bound relations. With pairs ordered as place and observation, define

```text
step(X) = S ∪ { (t,v) | (s,t) ∈ E and (s,v) ∈ X }
answer  = ⋃ n ≥ 0 . stepⁿ(∅)
```

Every answer has a finite derivation from a seed. Equivalently, the answer contains the seeds, respects every edge and lies inside every other relation with these two properties. The last condition rules out invented flows, including facts supplied only by a cycle. Recursive identity returns exactly the incoming observations.

A new seed traverses all previously registered edges. A new edge replays old source observations, then carries subsequent additions. When a growing fact invalidates a provisional absence, its reader becomes pending before the solver may finalize a result. A negative decision remains provisional until closure. For a finite set of places and observations each pair can be inserted only once.

## Precision and handoff

For an exact binding the consumer must see exactly the direct answer, including through a wrapper, an alias and a recursive call. An incremental summary `Q` is sufficient for a consumer `C` only if `C = C′ ∘ Q` and `Q(x ∪ y) = Q(x) ⊔ Q(y)` for every subsequent contribution `y`.

An unknown receiver, reentry or exhausted naming bound may require widening. Widening must contain the concrete alternatives and revoke any decision that relies on the lost distinction. In particular, a missing proof of a type cannot justify an unchecked conversion.

The external contracts are the normalization of Perry HIR operations and call targets, stable identities for interned names, and the semantics of pliron operations and host adapters. The proof inventory identifies the connected Rust operations for each claim. This semantics stops at the typed MIR and WIT decisions.

## Array copies

The exact case starts with a stored value whose origins all read the same element slot. The read and the destination must name inputs of the same body. A fixed parameter or receiver resolves to a single actual object. Two aliases share a row. A copy to a distinct object adds a directed edge between rows. A spread leaves earlier argument positions intact.

The graph carries types of present elements. The storage solver tracks null and undefined separately. A unique observation can refine a copy. Mixed observations or an unbound name leave it to the general solver. At a list export, the returned object must own the observed row, its single element type must match and its layout must agree with the WIT result. Otherwise a tracked list needs an adapter.

The proof assumes the name lookup covers the recorded HIR loads, row numbers identify the supplied objects, and the solver publishes each relevant write. It proves closure and notifications once a seed or edge enters the graph. The general solver handles ambiguous targets, captured receivers and exposed objects. Its fallback and the emission of adapter code remain outside this proof.
