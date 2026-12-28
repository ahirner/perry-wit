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

For any earlier seed set that explains the closed state, adding a complete batch gives the same least fixed point as starting over with both seed sets and all edges. This makes the result independent of insertion order. A set of places keeps exactly its old observations if all its old inputs lie inside the set, no new seed lands there, and every new edge into it is an identity. This covers a recursive self-copy and separates calls with disjoint inputs.

A new seed traverses all previously registered edges. A new edge replays old source observations, then carries subsequent additions. When a growing fact invalidates a provisional absence, its reader becomes pending before the solver may finalize a result. A negative decision remains provisional until closure. For a finite set of places and observations each pair can be inserted only once.

## Precision and handoff

For an exact binding the consumer must see exactly the direct answer, including through a wrapper, an alias and a recursive call. An incremental summary `Q` is sufficient for a consumer `C` only if `C = C′ ∘ Q` and `Q(x ∪ y) = Q(x) ⊔ Q(y)` for every subsequent contribution `y`.

An unknown receiver, reentry or exhausted naming bound may require widening. Widening must contain the concrete alternatives and revoke any decision that relies on the lost distinction. In particular, a missing proof of a type cannot justify an unchecked conversion.

The external contracts are the normalization of Perry HIR operations and call targets, stable identities for interned names, and the semantics of pliron operations and host adapters. The proof inventory identifies the connected Rust operations for each claim. This semantics stops at the typed MIR and WIT decisions.

## Array copies

The exact case starts with a stored value whose origins all read the same element slot. The read and the destination must name inputs of the same body. A fixed parameter or receiver resolves to a single actual object. Two aliases share a row. A copy to a distinct object adds a directed edge between rows. A spread leaves earlier argument positions intact.

Each distinct observation must remain in the graph, including null, undefined and absence. An empty row is pending. A mixed row has no single-element witness. At a list export, the returned object must own the observed row, its single element type must match and its layout must agree with the WIT result. Otherwise a tracked list needs an adapter.

The element operation assumes a complete set of loads and a consistent map from objects to rows. The list operation assumes the identity and required layout. Neither has a producer yet. Mixed observations need a covering representation. Ambiguous targets, captured receivers and exposed objects need explicit effects or conservative widening. These cases and adapter execution are open.

## From HIR to edges

A register holds observations. A member instruction also identifies its lookup base, receiver, key and operand. A call maps every register, including the register of a computed key, through one frame. It has separate normal and exceptional exits. Repeated argument positions can map to one register. A callee's writable parameter is a local copy.

A data read looks up an object at the base. An ordinary data write stores on the receiver. A setter is looked up on the base and called with the receiver. The distinction matters for inherited properties. A fixed key is its own observation. A computed key comes from the bound key register. Both the object and key are dependencies, even when one has no observations yet.

For every writer and reader, add a flow from the written value to the read result exactly when a common object and overlapping keys witness that pair. Match within the same descriptor part. A reader installed later sees earlier writes, and a writer installed later reaches earlier readers. An alias contributes another way to witness the same edge. Direct calls instantiate the callee's operations in the caller's frame. Recursion closes a cycle on an existing frame.

## Types and representation

A type denotes a set of possible values. Inclusion orders these sets. Joining observations takes their union. An absent field contributes an absence observation only for shapes that lack the field. A missing observation during iteration contributes nothing. Object names remain independent of this order.

A machine representation covers a set when every member has a valid encoding in that representation. An unguarded operation requires the same interpretation for all covered inputs. Widening may enlarge a set, and must preserve every previous observation. A representation decision on the enlarged set must cover the enlargement. If there is no such common specialized operation, use the general representation or guard the operation. A source declaration describes a requested view. It supplies no observation of a guest computation.


### Disjunction and storage

A row denotes a finite set of alternatives. Each alternative retains its origin and an immutable type ID. A type join takes set union and removes duplicate IDs. It never needs to unfold a recursive type. The common bound used for storage can be less precise than that set. It keeps a class, a refinement that agrees across all present values, null and undefined flags, and a separate missing-property flag. Changing the object reached by a reference does not change this order.

For example, the alternatives for `{x: 1}` and `{x: null, y: true}` retain the correlation between the two fields. A shared record layout needs space for both values of `x` and an optional `y`. Reading the missing `y` yields undefined. A membership test can still distinguish a missing property from an explicit undefined.

A field projection collects every child ID stored under its key. It is optional if any shape lacks a required occurrence and read-only if any occurrence requires that restriction. For any finite suffix of keys, each reachable leaf has a witness in one of those child sets. The converse holds for each witness. Induction uses the number of keys left and places no depth limit on the records. The projection describes the original graph, so merging layouts cannot create a new alias.

An integer literal and a general number share a number carrier. Two different integer literals that fit signed 32-bit registers share an integer carrier. Negative zero, fractional values, infinities and NaNs require the number carrier. A common carrier alone cannot justify doing an intermediate multiplication as an integer.
