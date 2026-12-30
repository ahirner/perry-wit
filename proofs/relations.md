# Observable semantics

Correctness is relative to an observer. The source of a call supplies a binding and an ordered program. Analysis asks what may flow to each place. Execution asks which effects, values and exceptions occur in order. A caller can distinguish identity by writing through a second reference and reading back. A WIT client can observe the declared payload or a rejection, including when both sides use the same machine type.

## Wire sequences

A WIT list observes the source length and the value at each own index in order. A tuple also constrains the length. A list of bytes may arrive as native bytes or as a numeric sequence. Every element of the latter must be present and numeric before the byte writer applies the same narrowing as for a WIT byte. A missing or incompatible element rejects the entire result, including when nested in a variant. A list never takes its length from a field count in the target layout.

## Preservation at a use

For every closed set of possible values, a use must see all of its admitted observations. These include either nullish value, absence of an own property, a thrown exception and the object reached by a successful read. A guard may refine these observations on its success edge. Its failure edge must retain the original operands for the ordinary operation or a contract rejection. A storage conversion alone cannot impose a new precondition.

The dynamic carrier already encodes both nullish values. Reading a value in this carrier at a dynamic operation must expose the same payload and identity without demanding a proof of presence. This holds for nested reads and for results widened by another caller. A specialized payload without a nullish encoding needs a separate presence check whenever its set includes absence. WIT validation still observes the declared contract.

## Refinement criterion

Let `read(s, h)` observe the state reached by a finite history of allowed operations `h`, including the empty history. Two states agree if their answers agree for every such history. An answer includes the outcome and any change visible in a continuation. The allowed histories must include writes through aliases, tests for property presence, and calls that throw or suspend. They are closed under prefixes. Agreement passes to any restriction of the histories. After an operation `a` the remaining histories are precisely the suffixes `h` for which `a·h` was allowed. This gives congruence, including in recursive bodies, by induction over finite histories.

For the collecting semantics, a query asks whether a consequence holds in every closed extension of the input. Its answer must coincide with membership in the completed analysis. Every derived fact needs a finite justification under the same call binding. Closing a prefix and then adding inputs must agree with closing all inputs together. A quotient can share a result exactly when it preserves derivations and its image is already closed. A layout permission must survive all the observations of each place that depends on it. Widening admits additional observations and can only remove permissions.

For the execution semantics, a source step and its typed implementation must have the same visible result or exception and leave related states. The empty prefix preserves the initial state. If each step preserves the relation, replacing any traversed prefix preserves every allowed continuation. This includes a jump back to an earlier instruction. The statement concerns every finite prefix, so it requires no bound on recursion or the number of loop visits. A silent implementation step can change temporary values only while preserving the relation. Progress must be justified separately to rule out unbounded silent execution.

## Reachable calls

Observe each root after any finite sequence of call positions. An observation can reach a body, encounter a missing target at an actual call, or ask for a position that does not exist. Only the second prevents emission. The live bodies are the intersection of all sets containing the roots and closed under existing call edges. Thus an unresolved call in a discarded application cannot reject the program. A new copy of an edge cannot change the intersection.

A placement covers this intersection when it represents the roots and maps every outgoing call to a placement of the corresponding target. This statement also applies to a recursive component. It does not depend on the order in which the graph is visited. Each visited application supplies one complete argument binding, with no mixing between two incoming edges.

## Calls and suspension

Observe a call by its target, payload layout, normal or exceptional outcome and the point at which the caller can see it. An ordinary call exposes a synchronous result immediately and an async result as a promise. An explicit await resumes in a reaction job, even for an already fulfilled value. A synchronous exception while evaluating its operand precedes suspension. Forwarding at an async export passes the settled outcome to the host without an extra job. In every case the object carried by a successful outcome keeps its identity. The surrounding handler receives a rejection at the await, never at the creation of a pending promise.

A call produces a value. A synchronous function can return someone else's promise. Await and async return therefore observe the value at their input, including a promise passed through an alias or an ordinary helper. Each promise owns separate fulfillment and rejection channels. A reader sees the corresponding payload in every closed extension of the facts. The request names the promise layout. The producer selects storage for its payload from the fulfillment slot projected through the caller’s aliases. A write through an awaited reference can therefore affect the original allocation even when an intermediate function returns a container holding the promise.

## Calls across the world boundary

The same contract describes both directions. An exported parameter and an imported reply arrive from the wire. An imported argument and an exported reply leave for the wire. Reversing the direction at a port swaps the two representations, preserving the operand and declared contract. The inbound operation snapshots a value that the guest can mutate. The outbound operation rejects invalid observations. In particular a host call cannot observe a partly converted argument vector.

A host call is a leaf summary. Its parameters are actual inputs. The host supplies one new witness tree at the result, with fresh identities for independent invocations. The same witness expansion describes each input to an exported function. A successful asynchronous import resolves only after its transfer completes. The host implementation and the canonical ABI remain outside the guest proof.

## Own properties

An observation of a data object is its ordered sequence of own enumerable entries, with a value or a reference identity at each key. Spreading copies the entries to a fresh receiver in order. A later definition at a key replaces its value and keeps its position. A later rebind of the original field cannot change the copy. A write through an object shared by the two fields must remain observable from both. Computed keys undergo conversion before evaluating the corresponding initializer. Missing keys make no contribution.

Choosing a method requires the receiver, not just its spelling. Two accesses can share a native implementation only when their receivers admit that implementation. A user field of the same name must still resolve to the user's callable. Enumeration, property ordering, the native host operations and their exceptional behavior depend on the runtime. Dispatch uses the receiver fact from the call, including after a late change.

## Abrupt completion

An observation of a computation includes its completed writes and one completion. Returning and throwing the same value are distinguishable. Composing with an ordinary continuation passes it the normal value only. Composing with a handler passes it the exceptional value only. Either composition preserves writes made before the transfer, in order. A handler cannot handle its own failure. A suspended result belongs to its promise until resumed.

Under a call binding, normal, exceptional and escaping values are distinct outputs. A synchronous exception goes to the nearest enclosing handler in the caller, or crosses the caller’s exceptional port if none exists. The callee cannot name the caller's handler. An explicit throw in the protected region uses the same destination as a throw received from a callee. Potential runtime faults add an unknown value to a handler without removing any known object identity. A call outside the region cannot reach its catch binding by that route.

## Indexed callbacks

A callback observes the element, original index and original receiver in that order. A reduction also receives the current accumulator first. The traversal captures the upper bound after evaluating the arguments. Earlier callbacks can change the value or presence at a future index. No append can extend that bound. Mapping preserves holes, filtering compacts successful values, and the first decisive result of a search prevents every later call. A search by predicate observes an absent element as `undefined`. Other callbacks skip absent elements. A throw stops the traversal with the same exception and retains earlier effects.

## Operations on unknown values

A routine observes its arguments in source order, exactly once. Its successful result must belong to the result domain for every possible input. A throw leaves no normal result. A type argument on a parser cannot establish any fact about the parsed object. A text encoder can return a string or `undefined`. Reading any member of an unknown object may observe a value from the environment, including absence, even when no local write has yet been seen. The ordinary write relation still carries known aliases to later reads. A checked output must reject every incompatible observation.

A named function denotes the same callable wherever it is referenced. A reference supplies no new binding for `this` or for module cells. Direct and indirect invocations with the same arguments and environment must have identical finite observations, including effects and thrown values. The implicit operand of a call through a closure carries its environment. It never occupies the first user argument.

## Iteration

For an ordinary array, let `j` be the number of successful advances. The first visit has `j = 0`. A live traversal observes the current length of the acquired receiver at each visit. A spread obtains an iterator, even when the value has a length property. A missing iterator throws. A call finishes collecting all arguments before applying the operation, so a push cannot observe its own appends during argument evaluation. Rest parameters read from that completed list. A visit ends when `j ≥ length`. Otherwise the next observation is a read of property `j` on that receiver. An absent position without an inherited value yields `undefined`. A failed guard performs no read. A normal continuation and a `continue` each advance once. A break, throw or return does not advance. This specification fixes no instruction count, temporary register or control-flow layout.

For arbitrary initial prefix `p` and source `x`, after `j` successful appends the visible destination is `p` followed by the first `j` iterated values of `x`. Each appended position is present. If an element is a reference, future observations of its referent agree with those through the original element. No reverse assignment follows from the copy. This specialization requires ordinary indexed access and the built-in iterator. A custom iterator has observable acquisition and step calls and needs its own path.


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

A summary stores directed copies, observations, allocations and member effects. A copy records its source register and destination place. Calls extend this relation with edges between different frames. For a binding `b`, instantiate a row `(s,t)` as `(b(s),b(t))`. The two projections of a union of bindings cannot be multiplied together. In particular two calls with images `(a,a)` and `(b,b)` permit exactly those pairs. A call that copies from `a` into `b` contributes `(a,b)` even if both already contain equal values.

The required equality is extensional. For every binding, input and pair of places, the instantiated summary contains the pair if and only if a direct operation requires it. A wrapper with binding `c` preserves this equality since instantiating each endpoint twice gives `(c ∘ b)(s)` and `(c ∘ b)(t)`. A missing binding cannot silently remove an operation.

## Boundary arguments

An export adapter validates each input before the call and the result before its return. A check names the original operand and its declared type. Guest uses of a validated record still check each field against its own type. The adapter calls the guest once with its declared parameters in order. The roots of the input forest occupy consecutive registers. Each child has its own register, even when two fields have the same type. A union collects its alternatives by directed copies. Records, lists and tuples own separate allocations. Each child writes to its parent at the guest field name, the list element or the tuple position. An absent WIT option becomes `undefined` for an optional guest field or a declaration that allows only `undefined` as its absent state. Other absent options become `null`. The choice belongs to the parameter. Two parameters can receive the same WIT record with different guest declarations.

A breadth-first walk appends children to the end of one type vector. The processed prefix determines both the pending suffix and the complete effect sequence. Each step consumes one register. A successful expansion ends with an empty suffix and a copy from the call result to the export result. The original world declaration retains integer widths and ownership for ABI validation.

## Specialization

For a family of observations O, x ≡ₒ y means o(x) = o(y) for every o in O. Restricting O preserves agreement. For a step f, agreement survives when every observation of the successor pulls back along f to an allowed observation of the input. [Restriction and composition](law.rs) let each domain choose what a consumer can see. A wire option can discard distinctions that a later property membership test requires. Two objects with the same fields can still differ after a write through an alias.

The input index visits each reachable template once. Each call binds its arguments and three exits in one operation. For a call between components, [the request](packet.rs) gives each input object a relative name on first encounter. An alias uses the same name. Applications reuse a stored answer for the same template and request. The answer gives the changes to input objects and the values at each exit. Applying it restores each input identity and names fresh objects at the caller and site. Every object in the request must have a finite path of field references from an argument. An unconnected cycle cannot enter the key.

The call edge owns its target, actual names and field bindings. The summary owns a disjoint range of formal names. At the fixed point, [selection](kernel.rs) binds that range to the entire input vector of one live edge. Each later live edge to the same application replaces the whole vector. For a closure receiver with multiple observations, resolve every published alias to its original producer and discard retired frames. Only a nonempty set with one distinct live producer selects a layout. Agreement on that layout does not merge the objects or their captured state. This selection affects storage after propagation. Each answer has already delivered its effects through its own edge.

A fresh result belongs to one caller, site and output position. Its name stays fixed when the answer changes. The name points to the current producer, which may itself forward a result. Each extra step that discovers a producer resolves at least one more name. After at most one step per name the answer is stable. A cycle without a producer yields no receiver. [Receiver lookup](issue.rs) follows the chain before selecting a body.

An entry request consists of the target template, its argument object count and an ordered sequence of port observations. A relative object reference and a literal are disjoint alternatives. The [index](kernel.rs) admits an entry once per request. A recursive call uses the group's existing request and the target template. For an upper bound R(t) on the set of requests reaching template t and a nonnegative cost w(t) per installation, non-root installations cost at most Σₜ w(t) · |R(t)|. This includes intermediate requests replaced by later facts. It excludes lookup, replay and the cost of discovering R.

Inside a recursive component each application has one member per reached template. A recursive edge sends the inputs to that member and connects its exits back to this site. Members share the least closure of the resulting facts. This can join values across activations. Exactness against an unfolding requires the [context condition](#sharing-a-context).

A reader subscribes to the slots and objects it examines, including empty inputs. A new fact can change an answer or the target of an indirect call. When the queue drains, an indirect call needs a unique target. [Admission](requests.rs) preserves the decision and the issued template and argument observations under extensions by supported requests that leave the original requirements unchanged. This assumes the same required observations. It does not by itself prove that any given source edit leaves them unchanged.

[Placement](contexts.rs) starts at the roots and follows the current targets. Every live application has a placement. Each placement maps back to one application and preserves its call targets. If an actual and its fixed parameter each identify a single record or list, their storage handles must agree. The same condition applies to a synchronous result and its receiving register. A placement reuses a previous application when all these requirements agree. It projects them directly from the caller’s typed registers. The first request supplies the field bindings. A repeated reference uses the same slot, including through a wrapper.

Access depends on the set of observed types and the current requirement. Equal sets have the same least upper bound. Rechecking an existing storage decision against a new requirement preserves its carrier and addressing. A widened guest use still needs its guard. A WIT use always requests validation.

A [body observation](instances.rs) follows any finite sequence of call positions and reads the template, call count, result handle and ordered handles of all registers. Invalid paths yield no label. The [same simulation law](law.rs) applies to field histories and packed code. Related states have equal observations and each operation takes them to related states. In the call graph, a state is an original or packed frame. Two states are related when they belong to the same stable class. Every original frame must agree with the body actually selected for it, even when their raw target indices differ. Distinct emitted bodies of one template must be distinguishable along some finite path. This law concerns layouts. It does not authorize combining object identities or sharing effects between callers.

[Planning](transfer.rs) charges each template at most once per distinct observation. For source costs w(t) and sets of admitted layouts L(t), the total cost of the issued bodies is at most Σₜ w(t) · |L(t)|. This is linear in helper depth for bounded template size and a bounded number of layouts per template. It bounds body copies. The size of an encoded component and the cost of discovering distinct requests need separate accounting.

## Instantiation

A local place is the pair of its frame and register. Four distinct positions name the receiver and exits. Boundary inputs occupy a separate column. An allocation takes the frame and the ordinal of its effect. Reusing the frame preserves identity. Distinct frames cannot share a local or allocation by accident.

A body contributes effects for constants, allocations, assignments, arithmetic and member operations. A call contributes the edges of its binding. For a closed store H, pending inputs Q, body effects B and call edges E, [dispatch](agenda.rs) and [closure](transfer.rs) give the least closed extension of H ∪ Q ∪ B ∪ E. This assumes valid root inputs and resolved summaries. Only a complete plan supplies specialized instructions.

The same [law](law.rs) characterizes a batch, a row of interactions and a record projection. An upper bound contains the output exactly when it contains the initial set and every result required by the relation. This accounts for both missing and spurious effects. Closure preserves any sets of place and object identities covering the inputs.

## Meaning of a batch

For a fixed type table let M(S) be the set of all worlds that contain the batch S and respect every propagation rule. The observer asks whether a world is still possible. Entailment of a fact is membership in every possible world. Combining batches intersects these sets of worlds. Therefore replacing a batch by any batch with the same meaning preserves every future answer. A recursive group imposes all its equations at once. Its observable consequences are the intersection of its possible worlds.

A finite derivation starts with an input. An interaction joins two finite derivations, which may have unequal heights. Each conclusion is forced in every possible world. Conversely the set of finitely justified facts is itself a possible world. This rules out self-supporting cycles for all effects, including returns, computed keys and descriptors. For a publication reached through copies, following the proof backwards reaches a seed or a computation. A proposed new observation in a region untouched by an update would require a shorter new derivation in that same region.

The work queue has one obligation. At every boundary its processed facts and outstanding obligations taken together describe exactly the initial worlds. Each processed pair has its conclusion in the processed or pending set. On exhaustion the processed set is itself a possible world, so membership, entailment and finite justification coincide. A summary is adequate when it restricts a caller's worlds exactly as the direct interpretation of the body under its binding does.

## Closure

The [direct model](fact.rs) has four kinds of facts. A register publishes a value or descriptor. A consumer copies a register, selects a member, waits for a key or applies an operation. A declaration gives the original descriptor. An access records a read or write at one object and key.

For a scalar operation, project each possible input onto the domains that affect its result. For example, a string operand makes addition concatenate. Numeric updates preserve the distinction between `bigint` and `number`. A binary operation subscribes to the right register once per distinct left domain. Arrival order cannot change the image of the operand pairs. An unproved domain or an incompatible numeric pair requires dynamic handling. The operation must still perform observable conversions or throw.

For a named read, a declared record field guarantees initial presence only if it is required. An optional or missing field contributes `undefined` independently of writes to the same receiver. For `const p = {x: 1}`, a later `p.y = 2` cannot erase the earlier miss. One field directory records both membership and initial presence. The layout pass takes ownership after propagation.

A counter initialized at `n` and advanced only by unit increments reads `n + j` after `j` updates. When `0 ≤ n` and `n + j < limit ≤ 2³² − 1`, the body reads an array index and the next increment is still exact. Subscribe the guarded read to the upper bound. Each eligible bound contributes an indexed key. Every incompatible bound adds a general key, even if it arrives after the indexed access. The numeric register still reads the counter.

A declaration projects its key. A publication and consumer at the same register produce their delivery. Matching data accesses on one identified object produce a directed copy. An unknown receiver has no identity with which to justify a copy. Reading it yields an open value. A write through it exposes its operand. Concrete alternatives still carry their reads and writes through aliases. An operation that returns a fresh object, such as a successful parse of a JSON record, supplies the allocation at its own frame and effect position even when its shape is dynamic.

Assign any region labels to slots and allocations. A fact belongs to a region if that region contains all its operands, result and named objects. If each input fact belongs to a single region, each derivable fact does too. The labels can partition the heap arbitrarily and leave unreachable names unassigned. This excludes introducing a path between unrelated inputs by matching their unknown receivers.

Redefining a property can replace a data slot with a getter. Reads of that key through any alias then require a runtime lookup. An unknown key can overlap any field. Write `R(x,y,f)` when such an interaction derives `f`. A projection uses `x = y`. For initial facts `S`,

```text
step(X) = S ∪ { f | x,y ∈ X and R(x,y,f) }
answer  = ⋃ n ≥ 0 . stepⁿ(∅)
```

The answer contains the seeds and is closed under all interactions. It lies inside every other closed set containing those seeds. This excludes facts supported only by a cycle. Extending an earlier answer gives the same least fixed point as starting over with all seeds. An unaffected region has no new seed, and every derivation of a new fact there would already need another new fact in the region. Induction excludes all such changes.

`Transfer::finish` keeps admitted facts and a queue. Each fact has one position in insertion order. Register lookups use the opposite side of the same register. A named access merges the matching and wildcard positions on its object in order. A wildcard uses all opposite positions.

For a new fact a, processed partners V and initial queue Q, an upper bound Z contains the updated queue exactly when it contains Q and every result R(a, b, f) with b in V or b = a. This equality for every Z fixes the queue contents. Each step reads the next matching position once. A duplicate probes the log once and leaves the queue unchanged.

Only a fresh fact visits its earlier counterparts. A new copy replays old observations and receives future ones. Every possible new interaction is either admitted or queued. Each removal decreases the number of unoccupied entries or leaves that count fixed and shortens the queue. A registered reader becomes pending when its evidence changes. Absence decisions remain provisional until closure.

For an old history F and fresh entries Δ, the new ordered pairs are F × Δ, Δ × F and Δ × Δ. The [arrival law](law.rs) charges the pair to its greater insertion index. A self-pair costs no lookup. Only a declaration produces its own projection. Reading a candidate and producing a consequence are separate events. The write and read ports determine the direction of a copy in either arrival order.

## Sharing a context

Let q rename registers and leave heap identities fixed. Every interaction survives renaming. For the least closure C, this gives q(C(S)) ⊆ C(q(S)). Equality holds exactly when q(C(S)) is closed. New matches at a merged register can violate that condition.

The [per-slot guarantee](quotient.rs) holds if each destination has a matching producer for each incoming fact. A tail call can have a different predecessor from the first activation. For a missing copy at an original destination, it suffices to find a source in the corresponding input class whose observations already arrive there. A value arrives unchanged. A descriptor arrives as a declaration. Each lifted interaction then holds at every original destination. Merging `id(a)` and `id(b)` fails this test when the inputs have distinct identities.

Each dispatch round solves the simultaneous equations of its bodies and calls. In the least solution, a value reaches a slot exactly when a finite path of directed copies leads there from a seed or a computation producing that value. This accounts for mutual recursion, changed arguments and return paths of arbitrary length. A cycle of copies alone contributes nothing. The guarantee applies to the chosen abstract graph. Exactness against a separate unfolding requires the per-slot condition above.

## Permissions and conflict paths

Write x R y when keeping x requires keeping y. The greatest permitted set is the complement of the least set containing the local conflicts and closed under reverse edges. A [finite path](law.rs) to a conflict excludes its starting point. Conversely, the nodes without such a path form a consistent choice. This also covers cycles. Rules with two premises still require the [interaction closure](fact.rs).

A template requires every callee. Allocation excludes that template from reuse. A slot requires its published objects. Each object requires the source of every write to it. An incompatible write excludes the object. For example, a returned envelope requires its allocation, the slot that writes its inner field and that slot’s object. A conflicting write on this last object rules out the envelope’s fixed storage. An unrelated envelope survives. Witness paths exist in the proof and need no runtime storage.

A callback can have several implementations. For two distinct function identifiers, a differing bit partitions the full set of possible targets into two disjoint nonempty subsets. Each subset is smaller. A branch observes that bit on the same function value and retains its environment. Recursion over this partition can test each identifier bit at most once along a path. This argument bounds discrimination depth. It does not bound the number of layouts a function can have.

During closure the only provisional decisions are indirect call targets. Each one subscribes to the slot that justifies it. A later observation schedules that reader again. Every target must still agree with the final evidence.

Storage and lifetime decisions use the entire closed log. A write to an exposed object can extend a closure’s lifetime without publishing a new value in its slot. Deriving these decisions after the last update includes such writes. Sealing consumes the graph and returns the dispatch and its plans together.

## Captures and lifetime

A binding is identified by its declaring activation, its lexical slot and the generation of its scope. Each entry into a loop body and each per-iteration `let` creates a new generation. A captured reference preserves the identity of its object. Assigning a field changes the heap. Assigning the binding changes the value all its observers read. A binding can be uninitialized, distinct from an initialized `undefined`.

Classic `for` heads share a lexical block with their loop. The original declaration metadata identifies each `let` in the head even when HIR has no initializer on the loop. Copy the initialized values into a fresh environment before the first test. Normal completion and `continue` copy the current values before the update. A standalone counter increment changes only the new generation. An inner loop updating that same variable changes the outer generation. A `break` creates no generation.

Creating a closure needs its captured locations. A read or assignment also needs initialization. If an observer can precede the declaration, reserve a location at scope entry. Keep the uninitialized state separate from a stored `undefined`. An assignment evaluates its right-hand side before checking the binding.

A declaration can write an existing binding. A hoisted `var` starts as `undefined`. Its initializer can run after a closure has observed the binding or on repeated entries to a loop. A snapshot taken before that write would give the closure a stale value.

A closure contains the bindings it observes. On the closed facts, a published object is contained in its slot and a written value is contained in its receiver. Outside observers, returns, throws and retaining operations expose their contents. A value written into an object belonging to another activation may outlive the writer, even if neither frame returns the receiver. An observer can outlive its frame if a path leads to it from an exposure. Reverse the layout requirements and apply the same greatest-permission law to find observers proved local. Incomplete information cannot justify a local lifetime. Retaining calls and suspension must expose the values they may retain.

For a single group of observers created once, ask the same lifetime question with result roots removed. If an observer is still exposed, a retaining write, exception or outside use can publish it independently of the return. Otherwise a shared location can move on the returning branch that first exposes an observer. The caller holding an object written by the function counts as an outside observer even when the function returns a scalar.

An initialized binding with no possible rebinding can be copied into an observer. Other observers need one writable location per dynamic binding. Frame storage requires all observers to be local. Storage inside one escaping owner requires a unique observer instance. Otherwise observers share an environment, with one field per binding. Perry widens `mutable_captures` across siblings. The bodies distinguish `LocalGet` from `LocalSet` and `Update`. A property write reads the object reference and changes the object. Only a rebinding changes the captured variable.

Normalization moves lexical initializers before a classic loop. The declaration table keeps the per-iteration marker. All marked bindings of the same head advance together before the first test and before each update, including on `continue`. A single-element array remains an ordinary object unless the producer provides explicit cell information.

A physical store represents a logical store when every live binding has a live location containing the same initialization state and value, all observers agree on it, and distinct live bindings occupy distinct locations. Reads, initialization and assignment must preserve this relation with the same result or exception. Moving a binding requires copying its state and redirecting every observer before any can use its old location. Promotion on an exposing branch requires evidence of no earlier exposure and a common handle. Without that evidence allocate the persistent location at creation.

## Representation independence

An array hole or a deletion clears presence. A read of an absent own property on a plain object with no inherited value yields `undefined`. Assigning that result to another property sets its presence. The write determines presence even if its value came from an absent entry.

A source heap H maps an object and property name to a value when the property exists. MIR memory M stores a presence marker and a value at a pointer and field offset. Distinct live identities need distinct pointers. Within each layout, distinct fields need distinct offsets. Omitted and present-undefined fields read alike and have different membership.

For a supported operation on related states H ∼ M, the [selected instruction](../crates/perry-mir/src/site.rs) must produce related states H′ ∼ M′ and corresponding results or exceptions. The [simulation](site.rs) quantifies over every address after a write. Aliases see that write and unrelated fields remain unchanged. A cast returns its operand. A guard chooses the native path or the ordinary operation on the same operands. The result instruction must name the actual return slot and carry the declared WIT check, including for identity conversions.

This law covers configurable own data fields on plain records, nullish access errors, reference equality and casts. A permitted reflective write changes the receiver. A denied write returns false and leaves memory unchanged. The law assumes the supplied write permission, the active native layout, injective field offsets and the WIT validator contract. It specifies neither accessor execution nor pliron internals.

## Precision and handoff

For an exact binding the consumer must see exactly the direct answer, including through a wrapper, an alias and a recursive call. An incremental summary `Q` is sufficient for a consumer `C` only if `C = C′ ∘ Q` and `Q(x ∪ y) = Q(x) ⊔ Q(y)` for every subsequent contribution `y`.

An unknown receiver, reentry or exhausted naming bound may require widening. Widening must contain the concrete alternatives and revoke any decision that relies on the lost distinction. In particular, a missing proof of a type cannot justify an unchecked conversion.

The external contracts are the normalization of Perry HIR operations and call targets, stable identities for interned names, and the semantics of pliron operations and host adapters. The proof inventory identifies the connected Rust operations for each claim. This semantics stops at the typed MIR and WIT decisions.

## Array copies

An array constructor extends a prefix of optional values. A hole appends an absent position. An ordinary item appends one present value. A spread appends every iterated value in order, reading an absent position as present `undefined`. Two edits with the same bound instruction must agree on the whole suffix for every prefix, element and input sequence. The iteration result has one abstract element register, independent of how many values it supplies when executed.

The source read produces values in the register used by the destination write. Both accesses use the ordinary member rules. An object observation retains its identity when copied. Mutating a referenced object can therefore reach both aliases. A transfer between distinct arrays does not create a reverse edge.

An empty element row is pending. A mixed row has no single-element witness. A direct list export needs the returned identity, one matching element type and the required layout. Each array contract installs an element read on its own result before saturation. The closed result and element rows decide adaptation. A WIT signature resolves declared types independently of guest observations. Let W be the handle for a declared port and G the handle for its guest value. Parameter i validates the original operand at i and converts W to G. The result validates the return slot and converts G to W. Both directions require validation when W = G. The port identifies the precise WIT contract, including distinctions such as u8 and u32 that can share a guest representation. Captured receivers, exposure and adapter execution remain open.

## Guest copies

For a copy from S to T, every sentinel in S must survive in T. A dynamic box can also carry them. A present payload may keep its handle, widen an i32 to an exact number, retain its pointer under a compatible view, enter the corresponding case with its original payload or keep its identity in a dynamic box. The empty payload imposes no obligation. A plain copy has no license to test a type assertion and throw. If none of these movements exists, emission needs a more general plan.

Reading a property can expose a value stored behind a dynamic handle. If the read establishes a concrete representation, opening the handle must preserve the observable payload, including any allocation identity. This relies on a matching native descriptor for a shared reference. It does not authorize reconstruction of a mutable object from unrelated data.

## From HIR to edges

A summary orders assignments, observations, calls and control transfers. Data effects and binding links supply the seeds for the local dataflow graph. Reading the original sequence with a frame plan preserves each position. The call at ordinal j uses target j of this frame and borrows its original arguments.

One binding resolves each call for propagation and the instruction reader. The argument prefix stays in registers. The first spread starts a tail. A later scalar contributes one position and a later range contributes every iterated value. The possible elements of the tail share a fact register. Parameter i beyond the prefix reads the tail at i minus the prefix length, or reads undefined if the position is missing. A reply always moves from the callee’s result to this call’s own destination.

A register holds observations. A member instruction also identifies its lookup base, receiver, key and operand. A call maps every register, including the register of a computed key, through one frame. It has separate normal and exceptional exits. Repeated argument positions can map to one register. A callee's writable parameter is a local copy.

A binding has one logical write location per generation. A read observes a value at its evaluation point. In a straight-line block, a read after an unshared assignment uses the assigned operand. At a join or after capture, a read takes a fresh snapshot from the location. The snapshot of an object keeps its identity. Changing a field remains visible through aliases, while rebinding the variable does not change an earlier operand. An update converts its operand to a numeric value once, writes the successor and yields the old value for postfix or the successor for prefix.

Binding links have no instruction position. Each capture pairs two registers in declaration order. The parent writes the initial value and reads back any rebindings. The child reads, writes or forwards the same private key according to its observed uses.

A closure’s environment is a projection of its allocating body. Both allocation and opening use the same capture list. A forwarded capture follows its enclosing template and outer register until it reaches the declaring frame. Template numbers decrease along these edges. A snapshot stores the declared value. A shared capture stores the location, including its initialization bit when required. An environment containing only one location can use the location directly.

Each module declaration owns one slot. Every reader has a directed copy from that slot, including readers in helpers. Changing a binding reaches those readers. A property change reaches readers of that property through any alias. A call invalidates the block’s cached value of a binding.

The initializer and the WIT entry adapters form the root group. An object allocated during initialization, supplied as a WIT parameter or restored as a fresh result at a root has one abstract identity. Entry adapters identify their arguments by adapter and register. Ordinary functions use the activation and allocation site. Calls pass that identity unchanged. Their requests omit the object's fields. A non-root write to such an object records the destination in the reply. Its callers relay the write to the root, where it meets the readers of that very object. A rebinding has the declaration itself as its destination.

A membership test evaluates the key operand before the base. Its successful result is boolean even if the lookup would return a different type. Project each ordinary reference into the base, optional computed key, optional assigned value and optional explicit receiver in evaluation order. Each requested expression supplies one register. Assignment returns the assigned value. A reflective write and a deletion each bind their own status register. Two projections of the same bound instruction must agree on the operation and its status destination. A deletion also contributes absence to the selected property. The collecting semantics retains earlier writes and cannot conclude that a key is definitely present.

A data read looks up an object at the base. An ordinary data write stores on the receiver. A setter is looked up on the base and called with the receiver. The distinction matters for inherited properties. A fixed key is its own observation. A computed key comes from the bound key register. Both the object and key are dependencies, even when one has no observations yet.

For every writer and reader, add a flow from the written value to the read result exactly when a common object and overlapping keys witness that pair. Match within the same descriptor part. A data redefinition invalidates a data observation. A descriptor that may introduce an accessor also supplies both accessor lookups. For exposed receivers only these callback candidates can cross the shared registry. The selected callable still comes from a runtime lookup on the original object. The operation chooses the getter or setter and invokes it on the original receiver. A reader installed later sees earlier writes, and a writer installed later reaches earlier readers. An alias contributes another way to witness the same edge. Direct calls instantiate the callee's operations in the caller's frame. Recursion closes a cycle on an existing frame.

## Types and representation

A type denotes a set of possible values. Inclusion orders these sets. Joining observations takes their union. An absent field contributes an absence observation only for shapes that lack the field. A missing observation during iteration contributes nothing. Object names remain independent of this order.

A machine representation covers a set when every member has a valid encoding in that representation. An unguarded operation requires the same interpretation for all covered inputs. Widening may enlarge a set, and must preserve every previous observation. A representation decision on the enlarged set must cover the enlargement. If there is no such common specialized operation, use the general representation or guard the operation. A source declaration describes a requested view. It supplies no observation of a guest computation.


### Writes through aliases

For each register or result, consider every receiver identity in the row. For each write to that identity, the selected position must exist and its declared type must cover every alternative of the source register. Arrays admit element writes, tuples admit their declared indices and records admit their declared fields. This condition quantifies over the closed graph, so it includes writes in callees and through aliases that arrived after a read.

A layout also depends on the objects reachable through its fields. A set of permissions is consistent when all three rules hold.

- A permitted slot requires every object it may reference.
- A permitted object requires every source slot written into it.
- Every write must fit each permitted object's fixed layout.

The union of consistent sets is consistent. Starting with every choice available, remove incompatible objects and propagate each exclusion to its dependents. What remains is the greatest consistent set. A cycle needs no depth limit. An unrelated object stays eligible even if it has the same declared type as an excluded object.

A fixed layout survives exactly when it passes the direct check and its slot belongs to that greatest set. A composite layout also requires membership. Otherwise storage becomes general and a requested guest use requires a guard. WIT validation is mandatory in either case. Losing a layout preserves identity and introduces no conversion at a type assertion.

For a fresh record, the allocation supplies the ordered keys. For a list, all element writes share one column. Let `W(o,k)` be the set of sources of writes to key `k` on identity `o`. The column contains the union of the closed alternatives at those sources. A reference copied through a call retains its identity and sees the same writes. Two calls that allocate distinct objects have separate writer sets.

Each nonempty column also records the intersection of its writers’ identity claims. A source contributes a singleton only if it publishes exactly one object with one type. Otherwise it contributes the empty set. A column with no writes supplies no child. This distinguishes repeated aliases from two calls that allocate objects with the same keys.

One traversal of the writers either validates a fixed layout or collects the columns of a fresh one. The closed table records the result by object and type, including rejections. An alias requesting a different layout must check that layout against the writers.

Each unfinished object has a completion on the stack. For every child it needs, either the handle is available or the stack will visit that child first. A back edge to a record reserves the handle that completion must fill. A back edge to a list uses the general element representation. Each new visit consumes one unseen object. Every other step shortens the stack. At completion no reservation can remain open. The proof assumes pliron honors the constructor operands and record reservations.

A constructor preserves each operand position. A record field contributes its exact spelling, child and optional state. A column names its child by allocation and type when every writer agrees and the closed table supplies a projection. Otherwise it contributes the whole set of alternatives. For any assignment of handles to those children, the assembled constructor must use the assigned handle at every position. Each tuple position and variant payload has the same obligation.

Every alias goes through selection. The layout builder interns the present part by allocation and type, then applies the requested absence. Each register still checks its own permission and keeps its own access policy. In particular a returned alias can require WIT validation even if a local access was direct. Reuse ends with the closed batch.

The key domain belongs to the selected carrier. A record exposes exactly its field names, a tuple the positions below its arity and a list the element operation. The list operation still needs runtime bounds and presence checks. A key outside this domain requires ordinary lookup. An absent field can be inherited or missing.

Projection requires one local identity and permission to keep the layout. Every record key needs a writer. Each write must have a known destination and a nonempty source of present values. An explicit `undefined` contributes a value. A deletion rules out a required field. A type request supplies no values and cannot fill an empty column.

### Disjunction and storage

A row denotes a finite set of alternatives. Each alternative retains its origin and an immutable type ID. A type join takes set union and removes duplicate IDs. It never needs to unfold a recursive type. The common bound used for storage can be less precise than that set. It keeps a class, a refinement that agrees across all present values, null and undefined flags, and a separate missing-property flag. Changing the object reached by a reference does not change this order.

For example, the alternatives for `{x: 1}` and `{x: null, y: true}` retain the correlation between the two fields. A shared record layout needs space for both values of `x` and an optional `y`. Reading the missing `y` yields undefined. A membership test can still distinguish a missing property from an explicit undefined.

A field projection collects every child ID stored under its key. It is optional if any shape lacks a required occurrence and read-only if any occurrence requires that restriction. For any finite suffix of keys, each reachable leaf has a witness in one of those child sets. The converse holds for each witness. Induction uses the number of keys left and places no depth limit on the records. The projection describes the original graph, so merging layouts cannot create a new alias.

An integer literal and a general number share a number carrier. Two different integer literals that fit signed 32-bit registers share an integer carrier. Negative zero, fractional values, infinities and NaNs require the number carrier. A common carrier alone cannot justify doing an intermediate multiplication as an integer.
