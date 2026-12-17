# Property observations and incremental work

A property read must preserve completion, identity and ordered effects. The receiver and key expression each run once. Optional access can skip the key. On a null base, computed access evaluates the key expression but throws before coercing an object key. A saved value keeps its identity. A subsequent read observes intervening writes through any alias.

[verify.rs](verify.rs) is a standalone Verus crate. It includes the executable Rust files built by Cargo. The models, trait contracts and lemmas live here. The production files contain the preconditions, postconditions, loop invariants and calls needed to check those bodies. Ordinary builds erase proof state and need no verifier.

```sh
nix develop -c python3 -B proofs/check.py
nix develop -c python3 -B proofs/mutate.py
```

CI runs the first command. It uses rustc 1.100.1 from the flake, a SHA-256 pinned Verus 0.2026.12.13.c2ee748 archive and its Z3 4.16.0. [check.py](check.py) runs the entire crate with `--no-cheating`, checks for skipped decisions and reports wall time. The second command also builds the control, rebuilds each defect in a disposable copy and requires the intended failure. Python reads Verus’s executable IR **after** verification to check that exactly one targeted executable body changed. It supplies no translated bodies to Verus.

## From a call to a read

| Checked production step | Independent obligation | Where execution takes over |
| --- | --- | --- |
| [Generated calls](protocol.rs) | Plan the iterator step under the right caller, including a site without a lexical expression. Apply the registered target and its effects. | HIR traversal, resolution of the concrete callee and the implementation of the call summary |
| [Selection](slots.rs) and [subscriptions](subscriptions.rs) | Include overlapping writes and deletion, register absent slots, schedule affected readers and invalidate active cached reads before reuse. | Concrete object, reference, membership and cache stores |
| [Inspection](inspection.rs) | Preserve equivalence to uncached inventory lookup through admissible registrations, changes, connections, alias updates and cache clears. | Construction of the source sets and prototype dependencies supplied by the catalog |
| [Field storage](storage.rs), [records](records.rs) and [carriers](carriers.rs) | Keep both matching fields, every required absence state and a reader for reachable storage. | Interner operations, recursive child merges, Pliron values and emitted conversions |
| [Runtime lookup](lookup.rs) | Respect missing entries, present undefined, the integer-indexed barrier, the selected holder and data or accessor dispatch with the original receiver. | Heap access, built-in properties, JavaScript calls and actual exception transport |

These contracts compose within their stated models. They do not prove a refinement from arbitrary JavaScript through emitted Wasm. In particular, evidence for source evaluation order and the actual invocation of a getter comes from [executable observations](../tests/fixtures/observations). A test that cannot enter a raw Wasm export says nothing about evaluation.

## One order for each join

[Order](laws.rs) requires a domain to give its own precision relation, legal values and a strictly increasing rank. Given a least upper bound, one theorem yields idempotence, commutativity, associativity and monotonicity. [Monotone](../runtime/abi/src/join.rs) also derives the test for an already covered input and the condition for strict advancement. Reoffering a member of the summarized history cannot advance it. The history is erased.

[Numeric types](lattice.rs) use inclusion of represented values. The proof covers canonical numeric forms. It excludes general structural widening, contextual acceptance, storage compatibility and history-dependent recursion limits. For example, limiting a recursive join can widen one direction first. The structural proof instead checks pairing by field name and the two operands at the actual merge. Replacing the right operand by the left loses a value supplied only by the right field.

MIR propagates possible values forward and [demand](requirements.rs) backward. For one result with U offers and R return sites, service scans at most 7R sites and costs at most 3U + 49 + 14R. [Binding](selecting.rs) distinguishes visits V from changes U to its observed ports. With arity A and at most K candidates, the bound is 5V + 4U + 2 + (3K + 2)A + 2K(U + 1). [Placement](sharing.rs) favors the narrowest compatible signature, then the least growth, then the earliest context. This is a local choice. Finite height alone gives no bound on the number of contexts created.

[Range widening](carriers.rs) must enclose both inputs. A moving endpoint jumps as far as the [applicable integer carriers](numeric.rs) permit. Shared storage and specialized literals keep all choices open. A fixed integer requires its entire width. An ordinary number without a fixed width can widen immediately. For example, widening an array slot from 1 to include 2 must preserve both signed and unsigned byte choices. Going to the largest 128-bit integer instead made a later merge with a signed 32-bit value require a tagged carrier that the array lacked.

## Descriptor propagation

An inventory belongs to a particular origin and inspection kind. Its local observation K is the ordered set of part and key pairs. Across an inspection edge, a symbolic argument key becomes `Any` and the part survives. Q keeps first occurrences in this image. [Factorization](boundary.rs) checks the receiver obtains the same result from the raw key or its image, including after an extension.

```text
Q(K followed by Δ) = ordered_union(Q(K), Q(Δ))
```

An inventory delivery is due for a source, an exported pair and an inspection target. The [problem](drain.rs) defines live facts by the least solution of seed and edge constraints, independently of allocated entries, visits and cache epochs. New exported pairs meet earlier targets. Late targets receive earlier pairs. A cycle can introduce a new premise. An unchanged image, an unrelated write or eviction creates no inventory delivery. A local change must still invalidate its own readers. Value, alias, order, effects and timing travel separately.

### Cost model

Count offers including duplicates, indexed probes including misses, entries examined and deliveries including redundant offers at the destination. [Scan](scan.rs) derives the exact sequence of positions from the [production access primitive](../crates/perry-mir/src/scan.rs). A scan ending on a failed lookup uses one additional position. Inventory delivery, inspection and MIR return service share this proof. The erased trace lives at issuance of a position, so adding a traversal through this interface requires no change to the caller’s accounting. The model trusts the work behind indexed adapters and does not instrument arbitrary Rust loops or hash table buckets.

Let S count distinct seeds, E the inspection edges, A all external submissions including repeats, R inventory rows and I the origin directory extent. At quiescence F counts live local pairs and X counts exported pairs summed over rows. For each row i let Dᵢ be its inspection targets and J = Σ |Q(Kᵢ)| × |Dᵢ|.

- [Discharge](discharge.rs) and [drain](drain.rs) give exactly A + J admission probes. F ≤ S + J. Transfer work is at most 2A + 4X + 4E + 5J, hence at most 2A + 4S + 4E + 9J.
- [Wave expense](complexity.rs) includes directory, image, publication, notification and pending queue charges. With W previous waiter memberships it is at most I + 2A + 15W + 23S + 4E + 28J. For at most one export per row the last two terms reduce to 32E.
- [Peak state](drain.rs) is at most R + I + C + 4F + 3E logical records for C connected contexts, including pending and scratch records. The production graph retains no set of discharged tuples. This bound excludes capacity, bytes, old interned sets outside the graph and process RSS.
- [Source updates](source_updates.rs) cost at most 4B + 4027n per connection for B supplied sets. For growing sets n is the final cardinality. Otherwise it counts total symmetric differences starting from empty.

The initial target of 16 units per distinct input failed. Repeated external submissions cost work, and distinct names supplied to disjoint empty targets can require quadratic live output. The same argument fails for 256 argument keys with one part. Their 256 inspections require just 256 deliveries. Bounded exports give linear transfer work in submissions, rows and edges. Bounded fan-out gives linear work in submissions, live facts and edges. Hash membership assumes expected constant cost and amortized growth. These are local results. They place no limit on scheduling the entire compiler, importing origins across all calls or running user code.

### Cost-only negative controls

The [mutation suite](mutate.py) separates semantic, work and space obligations. A timeout, harness failure, unrelated rejection or compilation failure earns no credit. The redundant read mutant adds only a loop over earlier positions to `Row::contributions`. All ghost code and counters stay fixed. On n distinct keys and n late consumers the original performs n(n + 1) probes. The mutant adds n²(n − 1)/2. At 256 this changes 65,792 probes to 8,421,632 while preserving 65,536 deliveries and 66,048 retained records. Earlier accounting at successful delivery accepted the defect.

Other controls replay old deliveries, forward raw argument keys, retain discharge history, revisit unchanged source branches or reselect a call without new evidence. The [ownership ledger](ownership.md) counts shared production decisions separately from proof coverage and code size.
