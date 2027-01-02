# Compiler verification

## Verification boundary

| Status | Evidence |
| --- | --- |
| Proven | A current proof reaches the stated endpoint. |
| Modeled | A result holds in the [mathematical model](model/README.md). |
| Witnessed | A regression case exercises the named behavior. |
| Open | A required result still needs evidence. |
| Superseded | A replacement has made the old mechanism unnecessary. |

R1 describes mathematical results. R2 concerns an executable operation and
R3 connects a producer with its consumer. R4 would cover execution from
source through the host. A witness establishes a case, never the universal
claim. Work and space bounds need separate evidence.

| Endpoint | Status | Scope |
| --- | --- | --- |
| [Structural specialization](model/README.md) | Modeled | Typed specialization preserves values, shapes and membership in logical types. |
| [Translation validation](#translation-validation) | Proven | An accepted pair of extracted functions performs the same operations in the same order for every input in the scope of its verdict. After any number of loop iterations either both are still running or both have returned or thrown the same value. |
| [Module validation](refinement/module.rs) | Proven | A linked module supplies every export. Each execution in the [call model](refinement/composition.rs) agrees with the source at the export and every internal invocation, up to any number of loop iterations. |
| [Frontend capture](refinement/extract/mod.rs) | Witnessed | The test harness checks actual compilations. The extraction boundary is unchecked Rust. |
| Production contracts in the old Verus root | Superseded | Retiring the harness also retires its trusted adapters and mutation baseline. |
| Whole compiler | Open | No source-to-host theorem. |

## Translation validation

The [executable validator](refinement/validator.rs) compares one source function or
closure with one compiled function. Its theorem quantifies over inputs, captured values
and possible behaviors of the operations that the functions perform. Each proof states which of
them it covers.

| Scope | Executions |
| --- | --- |
| Every | All of them. |
| Typed | Those that respect the [type facts](#type-facts). Module validation checks internal callers and results. |

The validator tries Every first. [`validate_module`](refinement/module.rs) reports one local verdict for each source declaration and a separate `linked` flag. Only `linked` certifies the extracted module. The theorem starts at a function export and excludes command bodies and module initialization. Local verdicts remain useful when another function is unsupported or an internal contract fails.

| Verdict | Meaning |
| --- | --- |
| Proven | Within the scope both functions return or throw the same value, or neither ever does. No execution performs an operation. |
| Proven except for operations | Within the scope both also perform the same operations on the same operands in the same order. The verdict lists the operations. |
| Different | The validator found no proof. The compilation can still be correct. |
| Unsupported | One of the programs uses a construct without a semantics, or the types of the target contradict each other. |
| Out of budget | The comparison needs more terms than the budget allows. |

A value includes the insertion order of each object literal. The order of its physical
slots is invisible. With `a = true` and `b = false`, projecting `left` from
`{ right: b, left: a }` returns `true`. Reading `right` instead preserves the type and
changes the answer, so the verdict is Different.

### Operations

The [semantics](refinement/semantics.rs) decides truthiness, `!`, `== null`, `===`, order
comparisons of numbers, calls of known functions and projections from captured values. Every
other operation is a name applied to a row of operands, such as `+`, `get .x` or `call f`.
It appends itself to a history, and its answer is an unknown value that can depend on the
whole history. In `const x = f(n); const y = g(n); return x;` the validator therefore
rejects a compilation that swaps the calls, drops the call of `g` or repeats the call of `f`.

The verdict assumes that each listed operation has the same meaning in source and target,
for example that the MIR instruction for `+` computes the JavaScript sum of its operands.

An object literal, a write and a closure with captured variables are such operations. Aliases need
no model of the heap: a read after a write has a longer history, hence another answer. A
read of a data property or a module variable has no effect itself. The compiler can drop it
or repeat it while the history stays the same. Creating a closure reads none of its captured
variables, so [`called`](refinement/semantics.rs) omits them and the history names only the
code. They belong to the function value. An operation that calls the closure or receives it
as an operand shows them.

Across internal calls, the [call model](refinement/composition.rs) propagates only
explicit throws and exceptions raised by temporal dead zone (TDZ) guards. Primitive
operations always return a value in the model. For example, in
`try { return f() } catch { return 0n }`, if `f` evaluates `1n / 0n`, the theorem
does not cover the resulting `RangeError` or its delivery to `catch`.

### Statements and closures

Both programs run [symbolically](refinement/state.rs). A state holds the history, the variables, the returned or
thrown value and the condition under which execution is still running. A branch runs both
arms and joins them by a choice on its condition. `return` in one arm leaves the code after
the branch to the other arm.

The validator checks the body of each closure on its own, for every environment, and the
creation of the closure inside the enclosing function.

A function that captures nothing is a constant. The result of comparing two closures without
captures is an unknown answer, because the compiler can share them while the source creates
new ones.

### Loops

An execution is a sequence of rounds. A round starts at the entry or at a loop that runs again. It
ends when the function returns or throws, or when the next loop runs again. In MIR that is a jump to
an earlier block.

| | Loops |
| --- | --- |
| Law | [`refines`](refinement/validator.rs): after every number of rounds both programs have left with the same value and the same history, or both run a loop again with the same history. |
| Nontermination | A program that never leaves runs a loop again after every number of rounds. So if one side never leaves, neither does the other, and every finite part of their histories agrees. The law does not tell which programs terminate. |
| Proof | A [cut](refinement/cuts.rs) describes what both programs hold when a loop runs again. The entry and every cut start a round that leaves with the same result or meets a cut. The law follows by induction over the rounds. |
| Search | [`plan`](refinement/plans.rs) guesses the cuts by joining the values of successive rounds. It is unverified Rust. The validator checks each round against the cuts, so a wrong guess only loses the proof. |
| Scope | `while`, `do`, `for`, labels, `break`, `continue`, and `return`, `throw` and internal calls in the body. |
| First unchecked connection | [The loop capture](refinement/extract/hir/loops.rs) gives each loop and each target of a jump its own label. |
| Witness | [Loops](../tests/support/loops.rs) that link and [agree with Node](../tests/integration/command_test/loops.rs). `spins` in the [small programs](refinement/extract/programs.rs) links although it never returns. |

A cut lists values that can differ from round to round, each with the kind that is known
of it, and how the variables of the source, the block arguments and the earlier values of the
target are made of them. In `for (let i = 0; i < n; i++) s = s + i` both programs carry `i` and
`s`. A target that passes the old `s` to the next iteration carries a value that the source does
not have, and the verdict is Different.

Each iteration of `for (let …)` has its own variable, but `var` and a variable declared outside
have one for the whole loop:

```ts
let f: (() => number) | undefined;
for (let i = 0; i < n; i++) { if (i === 2) f = () => i; i = i + 1; }
return f ? f() : -1;
```

HIR spells out the copies between iterations. The declaration of `i` creates a cell in every
iteration, and each creation extends the history, so its answer is another cell. With `n = 9` the
result is 3. A target that creates the cell once and writes it in every iteration returns 9 and is
Different. With `let i = 0` before the loop the closure returns 9, and a target that gives it a copy
of `i` is Different.

A private cell has one place in the state. If its declaration runs again, the validator
shares the cell. So no proof confuses the cells of two iterations, even if a closure keeps an
earlier one.

[Mutations](refinement/extract/changes/loops.rs) run a loop once more, invert its condition, omit
the update of the loop variable, pass the sum of the previous iteration on, reuse one cell for all
iterations, copy a cell that the iterations share, lose a captured write before the next iteration
(D20) and drop a call from the body.

### Captured variables

A captured [variable](../docs/src/semantics.md#bindings) lives in a cell if the program assigns
it after its declaration or if a closure captures it before its declaration. Other captured
variables are values in the environment of the closure. A cell holds the value of the variable
and whether its declaration has run. The [semantics](refinement/semantics.rs) creates, tests,
reads, writes and initializes cells. An access to a `let` or `const` that a closure captures
before its declaration tests the cell first and throws a `ReferenceError` if the declaration
has yet to run. A declaration without an initializer stores `undefined`. Reading a private cell
has no semantics unless it is initialized on every path that gets there, so a target that omits
a necessary test of such a cell is Unsupported. Initializing a private cell requires that a write
has stored a value first. Perry omits this write for a function that captures nothing, so a
target that initializes a private cell for one is Unsupported too.

The source takes its cells from HIR and the target takes them from MIR. Each creation names the
declaration of the variable on both sides.

A cell is shared if the function passes it on: inside a closure that it calls, returns,
throws or stores, or as an operand of another operation. Operations on shared cells belong
to the history. All other cells are private, and operations on them leave the history alone. A
cell is also shared if its declaration runs twice in one activation, so each private cell has
one variable and one lifetime.

```ts
let t = n;
const unused = () => t;
t = t + 1;
return t;
```

The compiler keeps `t` in SSA values here. The same source also validates against a target that
keeps `t` in a cell. With `return unused()` at the end the cell is shared, and a target
whose closure captures the first value of `t` is Different.

| | Private cells |
| --- | --- |
| Law | Within the scope of a proof, source and target perform the same operations on the same operands in the same order, except on private cells. They return or throw the same value. |
| Scope | One activation. Execution stops before an operation passes a private cell on, and the source of an accepted pair never stops. The law lets the compiler omit a cell. It must still create every closure with captured variables. |
| External contracts | Arguments and answers contain no private cell. An allocation succeeds. The program cannot observe when the collector frees a cell or what a closure keeps alive. |
| Consistency | [`consistent`](refinement/facts.rs) constructs an execution that satisfies the contracts on arguments and answers together with the type facts. |
| First unchecked connection | [MIR capture](refinement/extract/mir.rs) decides which values are cells. |
| Witness | [`private_cells_have_no_effect`](refinement/extract/changes/cells.rs) validates both targets of the program above, of one with two cells and of one with a conditional write. |

The [validator](refinement/verify.rs) starts with every cell as private and shares each one that it
finds passed on. The theorem holds for any choice, so the search needs no proof.

The heap behind a shared cell, including its contents on entry to a callee, remains a primitive
contract. The call theorem passes the reference and does not propagate a heap.

```ts
let t = n;
const indirect = () => read;
const read = () => t;
t = t + 1;
return indirect()();
```

Here `indirect` loads a closure from the cell of `read`. The [link check](refinement/links.rs)
compares the type of what that closure captures with the input contract of `read`. It takes this
type from the cell's record type. Which cell the closure captures and what it holds belong to
the heap contract.

### Values without storage

A function that captures nothing has no storage at run time. Neither has the `undefined` of a
property that a record type lacks. MIR states both until a [pass](../crates/perry-mir/src/known.rs)
after the validation boundary erases them:

* The type `perry.static_function` has one value, a source function. Arguments, results,
  properties and captured variables can have this type.
* A record type lists such properties after its stored fields. Allocations, reads and writes
  must agree with the type. Each object of a type therefore holds the same function in `f`, and a
  read of `f` has the type of this function.
* A read of a property that the record type lacks has the type `undefined`.

### Shared terms

Source and target build their values in one [table](refinement/terms.rs) that stores each
term once. Two values are equal if they have the same index. A choice between values is an
ordered test, as in a binary decision diagram, so equal choices get the same index
however the programs nest their conditions. The compiler can therefore fold a condition, drop
an arm or remove an unused record. In `const on = true; return on ? a : b;` both sides are
the term `a`.

An operation that the semantics decides distributes over the choices in its operands. Both
programs then agree on `s || t ? a : b`, whether they join `s` and `t` first or test each of
them.

Sharing keeps the table small for a parity of 60 flags and for records that join
repeatedly. A condition whose decision diagram grows exponentially in this order of tests exhausts the
budget. An example is `a1 && b1 || … || an && bn` if all `a` come first.

### Type facts

A specialization decides operations by types that the source leaves open. For `x ? 1 : 2`
with an object `x` it returns 1 without a test. The capture passes the types of
the target as [facts](refinement/facts.rs): the kind of each input, and the kind of an
answer if the operands have given kinds.

A local proof that needs inferred types has scope Typed. The validator constructs a
context that satisfies the facts, including captured values in closure environments.
Contradictory facts would prove anything, so the validator rejects them.

The host knows only the signature in the source and converts its arguments to scalar
annotations. An export therefore has facts about parameters with such an annotation and about
no others. A wrong narrowing of an exported parameter is Different.

### Calls of specialized functions

A [MIR declaration and its calls](../crates/perry-mir/src/identity.rs) carry the same
source function and specialization IDs. The extractor resolves the actual symbol and
checks those IDs. Global slots and cells carry local IDs. When different dispatch arms return
different static functions, the selected arm materializes its callable value before the
results join.

The compiler omits a parameter that the body never reads. Such an argument is still
evaluated, and it is no operand of the call. A missing argument is `undefined`.

Each export of the source needs a MIR function with its name. Without one the function
fails before any body is compared. A function with several specializations is Different if
one of them is, whatever the verdict on the others.

The host passes the arguments of an export by position. An export therefore holds every
source parameter at its own position, and the [entry](refinement/target.rs) rejects an
export that omits or permutes one.

The [module checker](refinement/module.rs) requires distinct specialization IDs and
a unique target for each export name. A named export on a function without an
instance prevents linking, even if another function supplies that name.
Each tagged function constant in the MIR initializer must match a
[constant binding](#extraction-assumptions) of the source by both local ID and function ID.
Changing the initializer cannot change which function the source calls.

A successful local verdict covers every emitted specialization, with the weakest
scope and the union of the operations used by their proofs.
The [call check](refinement/links.rs) follows the target's symbolic execution.
It checks each argument and capture against the selected specialization's input
contract. Each called body must establish its result contract at every reachable
return. That contract must imply every applicable answer fact at the call site.
Two calls to the same declaration can use different answers when their operands
exclude each other's conditions.

The [composition theorem](refinement/composition.rs) starts with converted host inputs
and a finite tree of MIR invocations. A frame covers any number of rounds of one invocation,
and each call in them has returned or thrown. Each child receives the caller's actual
environment and arguments. Induction over the tree discharges the input contracts
and, on normal return, the answer contracts. A [replay lemma](refinement/replay.rs)
shows why completing the answer table at unobserved histories leaves the source
behavior unchanged. A thrown value need not have the callee's return type.

Each frame keeps call markers for replay. Expanding a marker replaces it with the
child's public operations, recursively and in order. At either outcome the new public
history is the caller's prefix followed by the child's history. A normal return defines
the result and resumes the caller. A throw leaves that result undefined and propagates
the exact payload or passes it to the catch block. The theorem compares the outcome
and history at the root and every reached invocation. It makes no termination claim. If a
call never returns, the theorem covers the earlier rounds of its caller and no later instruction.

The [witnesses](refinement/extract/programs.rs) include a call to `read` before
`let t = n`, a callee that calls `mark(n)` before throwing, and handlers that
return a constant or the thrown value. Given an unready shared cell, the closure's
`ReferenceError` reaches its caller. Host conversion, heap state (including cell
readiness) and primitive operations still have external contracts. Unresolved target
calls fail the module check.

The [MIR capture](refinement/extract/mir/exceptions.rs) recognizes the immediate
`caught` status check, nonzero branch, exit-status bypass and single-entry `catch`
pad. It requires `perry_exit_only` on the bypass and rejects it on a user throw.
Without interception a synchronous throw leaves the caller. The supported
source shape is `try { return f(args) } catch (e) { return expr }` with a direct
internal call, literals or unguarded local arguments, and an optional catch binding.
General handlers, `finally`, asynchronous rejection and `process.exit` remain outside
the model. [Mutations](refinement/extract/changes/exceptions.rs) remove the caller's
catch, replace the thrown value with another of the same type, corrupt the exit
marker, invert the status check, substitute the normal value in the handler and
delete the callee's effect before the throw. Each starts from a linked module and
changes only live MIR.

### Coverage

The [census](refinement/extract/census.rs) validates every function and closure of the
[conformance programs](../crates/conformance/cases) and prints the number per verdict.
The census counts linked nonempty modules separately. The [small programs](refinement/extract/programs.rs)
and [generated programs](../tests/support/random_records.rs) require module validation.
[Mutations](refinement/extract/changes.rs) exchange specialization IDs and corrupt
argument, capture and answer contracts while keeping the local verdicts unchanged.

The verdict Different also covers correct compilations. Known cases are:

* a branch on a captured variable with a literal type
* a comparison of functions or a test for `undefined` that the compiler decides by the types
* a test of an optional object, because the facts have no kind for a record that can be `undefined`
* a known function that the compiler reads from a global
* a loop that declares a captured variable, if the compiler drops the closure and with it the cell

The source capture covers declarations, accesses before initialization, assignments, `x++`, `if`,
loops, `return`, `throw`, conditional and logical expressions, object literals with fixed keys,
property access by name, direct and indirect calls and closures. `for…of`, `for…in`, other `try`
forms, `switch`, method calls, arrays, classes, async functions, generators, `typeof`, templates,
`o.x++` and default or rest parameters are unsupported. A loop over a captured `var` is an
unsupported target, because MIR converts the possibly `undefined` variable before it compares it
and the facts cannot tell its type. So are functions above a fixed number of
statements, because transport and validation recurse over them.

### Build-path measurement

Run `scripts/check.sh measure` for the default conformance campaign and the integration
test executable. [The driver](refinement/extract/measure.py) instruments a disposable
copy of the frontend and builds it under `target/capture`. Each call to `lower_world`
triggers a separate capture with the same source files, world and types. The extractor
snapshots HIR before specialization, promotes MIR with `mem2reg` and records a
validator request. This includes generated programs and WIT bindings.
Repeated builds count separately. Cache hits and diagnostics that
prevent entry into the frontend produce no request.

[The ignored test](refinement/extract/measure.rs) sends those requests to one verified
validator. Under `scripts/check.sh witnesses` it measures just the checked-in
conformance fixtures. Set `PERRY_VALIDATE_CORPUS` to an optional directory of
standalone JavaScript or TypeScript programs. A worker with a 16 MiB stack visits
subdirectories, loads local imports and skips declaration files. For Test262 this
measures the individual files without a runtime harness or test oracle.

Unreadable files, including invalid UTF-8, count separately from frontend rejections.
Each successful build contributes one module. An unlinked module counts once, in
order of precedence, by a local `Different`, an export mismatch (`NotExported` or
an unbound export adapter), budget exhaustion, unsupported source or target, or
failure of linking alone. The report names every `Different` declaration. A local
`NotCompiled` can denote an unused declaration.

Only named function exports of linked modules count as covered. Resource adapters
without a matching source function prevent linking. A top-level `perry_main` without
an initializer is a command body. With an initializer it is a separate command stub.
The theorem covers none of these bodies. A module with no extracted functions can
link without covering any entry point.

On an arm64 Mac without an external corpus, **conformance covered 0 of 1,395
exports**. Only one of its nine linked modules contained a source declaration.
**Integration covered 103 of 1,132 exports** across 75 modules. Of its 103 linked
modules, 99 contained a source declaration.

| Builds | Conformance | Integration |
| --- | ---: | ---: |
| Attempts | 1,484 | 888 |
| Unreadable | 0 | 0 |
| Frontend rejections | 1 | 96 |
| Validated modules | 1,483 | 792 |
| Linked | 9 | 103 |
| Unlinked, local Different | 0 | 5 |
| Unlinked, export mismatch | 477 | 41 |
| Unlinked, over budget | 0 | 0 |
| Unlinked, unsupported | 961 | 624 |
| Unlinked, link check alone | 36 | 19 |

| Entry points (covered / total) | Conformance | Integration |
| --- | ---: | ---: |
| Exports | 0 / 1,395 | 103 / 1,132 |
| Command bodies | 0 / 88 | 0 / 100 |
| Initializers | 0 / 1,064 | 0 / 253 |
| Command stubs | 0 / 1,064 | 0 / 253 |

The validator proved 1,011 declarations in conformance and 4,467 in integration.
All 477 conformance export mismatches involved unbound exports. The five local
`Different` verdicts in integration are correct compilations of the [known cases](#coverage).

| Local verdict | Conformance | Integration |
| --- | ---: | ---: |
| Proven, Every | 549 | 1,018 |
| Proven except for operations, Every | 408 | 3,258 |
| Proven, Typed | 1 | 0 |
| Proven except for operations, Typed | 53 | 191 |
| Unsupported source | 6,910 | 1,609 |
| Unsupported target | 238 | 270 |
| NotCompiled | 1,371 | 327 |
| NotExported | 477 | 64 |
| Different | 0 | 5 |
| OutOfBudget | 0 | 0 |
| **Total** | **10,007** | **6,742** |

Building, running and capturing took 72.29 s for conformance and 102.26 s for
integration. Replaying the captures took 3.062 s, including 0.469 s for conformance
queries and 2.529 s for integration queries. Query times include wire transport.
Peak RSS for the validator alone was 40.33 MiB. Timings depend on build caches
and machine load.

### Obligations

| Obligation | Status | Endpoint |
| --- | --- | --- |
| Source semantics | Proven | [`execute`](refinement/source.rs) computes the behavior of the source for every admitted context. |
| Target semantics | Proven | [`execute`](refinement/target.rs) computes the behavior of the target. It checks definitions, block arguments and edges. A round ends at a jump backwards. |
| Loops | Proven | [`rounds`](refinement/validator.rs) lifts the checked rounds to every number of them. [`patrol`](refinement/links.rs) does the same for the calls of a module. |
| Private cells | Proven | [`operate`](refinement/semantics.rs) stops before it passes a private cell on. [`State::operate`](refinement/state.rs) follows it on every path. |
| Shared terms | Proven | Each operation on the [table](refinement/terms.rs) preserves the meaning of all earlier terms, and its result has the stated meaning. |
| Type facts | Proven | [`consistent`](refinement/facts.rs) gives an execution that satisfies all facts. |
| Internal inputs, returns and throws | Proven | [`exports_refine`](refinement/composition.rs) discharges internal contracts over finite call trees. [Delivery](refinement/composition.rs) preserves the child’s effects and routes its return value or exception. |
| Host conversion and primitive operations | Open | Host arguments must have their converted kinds. Primitive operations must return normally and respect their answer contracts. |
| Soundness | Proven | If [`validate`](refinement/validator.rs) accepts, both behaviors are equal in every context of the scope, and the verdict lists every operation in the history. |
| Termination of the validator | Proven | Verus checks it. The unverified search for cuts makes a fixed number of passes. |
| Termination of the programs | Open | A target that runs forever in place of a source that leaves is rejected. No verdict tells whether the source leaves. |
| Bounded work | Open | Every new term and every new choice spends from a fixed budget. The cost of a step has no proven bound. |
| Production capture | Witnessed | The [test module](../crates/perry-frontend/src/lower/tests.rs) captures the source before specialization and the target after slot promotion. |
| Compiler completeness | Witnessed | The validator accepts [random programs](../tests/support/random_records.rs) with writes, closures and early returns. Their components [agree with Node](../tests/integration/command_test/random_records.rs) on every input. |

### Extraction assumptions

The [standalone Verus root](refinement/verify.rs) imports [structural values](model/structure.rs) directly.
The compiler has no dependency on Verus or on the model. The guarantee
starts at the [plain data](refinement/data.rs) supplied to the validator.
The following reads and transport steps are outside the proof.

* [HIR capture](refinement/extract/hir.rs) reads the functions and closures from
  `perry_input::prepare` before specialization. A module variable is a constant if its only
  declaration is a `let` or `const` that directly binds a capture-free function and the source
  has no writes to it. A `let` that binds a declared function also allows assignments that
  directly name the same function. This assumes initialization completed before entry.
  The proof does not cover execution of the module initializer.
  The `undefined` declarations at the start of a body are its `var` variables, and a later declaration
  of one assigns it.
  The capture recognizes Perry's generated literal constructors by their
  field assignments and names each operation after its JavaScript operator. It decides which
  variables need a cell. Perry's HIR lists the variables whose accesses need a test for
  initialization, and its reference collector tells which parameters a body reads.
* [MIR capture](refinement/extract/mir.rs) reads `build_module`'s result after Pliron
  `mem2reg`. It gives each instruction its meaning. Runtime functions for property access
  and loose equality are the operations that they implement. A cell is the result of an
  allocation that MIR marks as one, or a captured value whose source variable lives in a cell.
  An access to a cell counts as one only if the record type has the field. An uninitialized
  cell must hold `UndefOp` or `undefined`. Only a write to a cell may skip the update of the
  insertion order. Unknown instructions are unsupported, and so is a pending exception that
  the next instruction does not throw. `UnwrapOp` throws on an absent value. The capture puts an
  unsupported instruction on that path, so a proof has to show that no execution takes it.
* The facts assume that MIR is well typed and that an object keeps its record type. A typed
  property holds data and has no accessor. The type of a property that holds a function also
  tells what this function captures.
* Both captures erase the representation of a value. `JsonBoxOp`, which boxes a value as
  JSON, and `WrapOp`, which makes a value optional, are the identity. The validator therefore
  cannot detect a value that the compiler stores or reads in the wrong representation.
* The [wire format](refinement/wire.rs) must transmit both programs and return the verdict.
  The [changes](refinement/extract/changes.rs) edit live MIR and extracted contracts and require the expected rejection.

The theorem assumes no correspondence between a source expression and an emitted
instruction. It ends before the erasure of values without storage, later MIR optimizations, code generation, runtime and host execution.

## Production obligations

These 49 former R2 and R3 claims and the two runtime time bounds have lost
their production proofs. The R1 column records the modeled part. Every
full production obligation remains open, including the ones with executable
[defect witnesses](#defect-audit). The [syntax map](COVERAGE.md)
records where the structural laws apply to Perry HIR and MIR.

### Types and values

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Type queries | R2 | Atomic predicates | A reported class holds for every admitted value. Queries can miss a class hidden by the type. | Open |
| Joins and union reduction | R2 | Exact union and least upper bound | Joins retain every input value and prefer the primitive least upper bound when one exists. Union reduction can widen to dynamic only past the member limit. | Open |
| Object identity | R2 | — | Merging two layouts of the same object joins corresponding slots. | Open |
| Operators | R2 | — | The result type covers every modeled primitive conversion. Only addition can yield text. | Witnessed D25 |
| Ranges | R2 | — | Monotonicity justifies endpoint bounds. A comparison is constant exactly when all pairs in the supplied ranges agree. | Witnessed D16, D18 |
| Integer operations | R2 | — | Specialization preserves the exact result or the demanded low bits. Rounding and observable negative zero rule out exact integer lowering. | Witnessed D11, D19 |
| Registers and carriers | R2 | — | The register covers the supplied range. Integer casts preserve the demanded low bits. | Witnessed D09, D10, D17 |
| Union words | R3 | — | Reading a packed word recovers its class and payload up to NaN equivalence. Host signaling NaNs must be quieted first. | Open |
| Numbers and union layouts | R2 | — | JSON maps negative zero to zero and nonfinite numbers to null. Unboxed objects in one union share a layout. | Open |
| Optional values | R2 | Logical presence | The carrier represents every admitted absence. If selection succeeds, the selected cases agree on the present type. | Open |
| Structured clone | R2 | — | Only scalars may retain identity. The selected copy method fits the carrier. Opaque values require a graph copy. | Witnessed D26 |
| Conversions | R2 | — | The native path requires a conversion the program cannot override. | Open |
| Function IDs and helper selection | R2 | — | Each issued ID is fresh. Calls to a specialized helper agree on one implementation. | Open |

### Property access

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Absence and branch tests | R2 | Presence and exact predicate refinement | Adding absence preserves present values. Branches retain the states consistent with the test. | Witnessed D24 |
| Members and items | R2 | Named lookup and tuple slots | Reads include matching values and `undefined` for missing fields. Writes select exactly the matching slots, including tuple indices and dictionary entries. | Witnessed D06 |
| Optional fields | R3 | Optional versus required members | Normalization and joins preserve presence, mutability and possible reads. Only optional fields can move `undefined` out of the payload. | Open |
| List elements | R3 | Sequence membership by actual length | The list query returns an element type exactly for arrays, tuples and sequences. It covers every position. | Open |
| Property edits | R3 | — | Published edits wake affected readers. Each edit restricts the allowed tuple widths and dictionary layouts. An undeclared element rules out fixed width. | Witnessed D05, D28, D30 |
| Receivers and throws | R2 | — | Receiver sets include carried objects. A throw keeps the object’s identity unless a dynamic reader can receive it. | Open |
| Lengths, keys and indices | R2 | Tuple positions | Backward bounds preserve index safety. A dense write requires room for every possible index. Array keys use canonical decimal spelling. | Witnessed D15 |

### JSON conversion

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Input classes | R2 | — | The first token and the parsed node agree on the input class for valid JSON. | Open |
| Descriptor fields | R3 | Field presence | Rows preserve the field name, slot offset and absence flags. Optional fields and bare JSON allow omission. Boxing a required field keeps it required. | Open |
| Field and case lookup | R3 | Field lookup and [variant payloads](model/verify.rs) | For distinct sorted keys and a consistent comparator, lookup returns the matching row exactly when present. Field lookup yields its stored slot or the table length on a miss. | Open |
| Scalar matches | R3 | — | A match requires the declared input kind and any string literal. Accepted values fit the descriptor’s slot. A 64-bit conversion records the exact bits and signedness. | Open |
| Union selection | R3 | — | Given correct input classes and member checks, the selector rejects exactly when no member matches. A match needing no conversion always wins. Otherwise it minimizes any ranking consistent with conversion path order. | Witnessed D12 |
| Integer conversion paths | R3 | — | For edits on the same input, the comparison finds the first differing key recursively and accounts for later conversions on both sides, regardless of key insertion order. | Witnessed D13 |
| Array elements | R2 | — | For a validated JSON node and a compatible slot, packing preserves the reference, scalar payload or null marker. | Witnessed D14 |
| Open record unions | R2 | Open field constraints | With extra fields allowed, a selected record accepts exactly what the union accepts. Replacing the union also requires an identity conversion. | Open |
| Record projections | R3 | Projection by name or position | Copies match names or tuple indices and preserve both field types. A missing optional field may be omitted. Only a boundary may supply null for a missing field. | Open |
| Sequence headers | R3 | Sequence shape | Reading a projected array header recovers its declared width, required count and rest position. | Open |
| Sequence positions | R2 | Prefix, optional slots, rest and suffix | For any element decoder, arrays select the declared slot at the actual length, including after a rest. Fixed slots agree at exact width. | Open |
| Tuple storage and slot joins | R3 | Tuple positions and logical unions | Mixed slots that can hold objects use dynamic elements for computed reads and iteration. Joining fixed slots keeps a raw 64-bit integer’s type or uses dynamic storage. Converting a tuple of 64-bit integers to an array uses dynamic elements. | Witnessed D32 |
| Absence markers | R3 | Field presence | An absence-only descriptor preserves null, undefined and omission in every carrier with markers. | Witnessed D31 |
| Wide integers | R2 | — | An exact magnitude and sign convert to two’s complement bits precisely in the declared 64-bit range. Decimal parsing is outside this proof. | Open |
| JSON absence | R3 | Logical presence | MIR checks whether the target admits each serialized absence. Null survives. Undefined becomes null in arrays and disappears from objects. | Open |

### Bindings and calls

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Arguments, slots and locations | R2 | Spread positions | Given the prefix before a spread, parameters admit all arguments that can reach them. Writes preserve prior types and notify readers. | Witnessed D08 |
| Variable aliases | R3 | — | Module addresses stay fixed. Nested functions read the declaring activation’s slot or its shared replacement. Reads admit earlier writes. | Witnessed D23 |
| Activations | R3 | — | Each activation gets fresh slots. Parameter initialization checks the owner, index and capacity and changes only the assigned slot. | Open |
| Loop variables | R2 | — | Each iteration preserves test and body writes and gives known captures fresh bindings. | Witnessed D20–22 |
| Block functions | R2 | Lexical shadowing | A block function adds a `var` binding exactly when a replacement `var` is legal and no parameter has that name. | Witnessed D01 |
| Call effects | R3 | — | One argument binding determines the receiver, key, value and phase of each edit, including through a catch. A dynamic receiver requires list storage. | Witnessed D02, D27, D29 |

### Scheduling

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| Effect delivery | R3 | — | Callers receive earlier and later writes unless an existing effect covers them. | Open |
| Subscriptions | R3 | — | After announced changes and restarts, a reader outside the worklist has seen the current facts it read. Nested evaluation restores the saved site. | Open |
| MIR demand | R3 | — | Changes reach registered dependents. Unfixed demands grow by least joins. Ordinary jobs precede deferred calls. | Open |
| MIR revisits | R2 | — | A change can reschedule only dependent operations before the first-pass cursor. | Open |

### Space complexity

| Decision | Endpoint | Modeled at R1 | Production obligation | Status |
| --- | --- | --- | --- | --- |
| MIR queue | R2 | — | At most one entry per pending job across both queues. | Open |
| Effect summaries | R2 | — | Each summary caps distinct local writes. The cap excludes reentry and writes through parameters or the receiver. | Open |
| Dense arrays | R2 | — | The new capacity covers the request and at least doubles the previous capacity when representable. | Witnessed D15 |
| Weak tables | R2 | — | For `n ≤ usize::MAX / 8` live entries, the bucket count is at least `2n` and either eight or below `4n`. | Open |

### Time complexity

| Decision | Status | Production obligation |
| --- | --- | --- |
| [JSON selection](../runtime/json/src/choice/graph.rs) | Open | At most one validation per union member, excluding subtree and path comparisons. |
| [Field and case lookup](../runtime/abi/src/layout/schema.rs) | Open | Scan at most 15 rows or halve the remaining search interval on each miss, excluding key reads. |

## Defect audit

[The catalog](defects.toml) preserves the original defects, edits and
historical revisions. IDs below follow file order. A witnessed defect has
an executable regression case. The general production invariant remains
open even when a test catches the defect.

| ID | Status | Behavior and evidence |
| --- | --- | --- |
| D01 | Witnessed | [Block function](../crates/perry-input/src/source/scopes.rs) replacement conflicts with a parameter, ordinary `var` does not. |
| D02 | Witnessed | [`nullable_property_guards_follow_control_flow`](../crates/perry-frontend/src/lower/tests.rs) keeps a guard valid until a delayed write can run. |
| D03 | Open | Callers must receive a growing callee summary across re-evaluation. |
| D04 | Open | [`Call::actual`](../crates/perry-frontend/src/engine/solve/effects.rs) uses `UNKNOWN` beyond the known arguments of a spread call. A witness must distinguish writes to existing objects from writes to fresh ones there. |
| D05 | Witnessed | [`property_reads_preserve_identity_effects_and_absence`](../tests/integration/object_test.rs) catches a missing notification when a key receives its first edit. |
| D06 | Witnessed | [`properties_outside_a_layout_reach_the_host`](../tests/integration/component_test/mod.rs) and [`normalize_json_copy_rewrites_parse_stringify_and_preserves_edge_cases`](../tests/integration/optimization_test/json_copy.rs) observe properties outside the declared layout. |
| D07 | Open | Restoring the active reader after a nested announcement requires a subscription invariant. |
| D08, D24 | Witnessed | [`an_unwritten_reference_can_be_absent_and_a_dynamic_write_can_replace_it`](../crates/perry-frontend/src/engine/mod.rs) exercises absence and object slot widening. |
| D09–10, D17 | Witnessed | [Carrier joins and casts](../crates/perry-mir/src/facts/carriers.rs) retain the original wide literal and account for NaN. [Bitwise operands](../tests/integration/optimization_test/integers.rs) exercise the Wasm result. |
| D11, D16 | Witnessed | [Rounding precedes low-bit observation](../runtime/abi/tests/layout.rs) for an inexact integer product. |
| D12 | Witnessed | [`wide_integers_cross_boundaries_and_helpers`](../tests/integration/optimization_test/integers.rs) prefers a number to a conversion in both member orders. |
| D13 | Witnessed | [Nested conversion paths](../runtime/json/src/choice.rs) compare a sibling after a common prefix. |
| D14–15, D18–19, D31 | Witnessed | [ABI layout tests](../runtime/abi/tests/layout.rs) distinguish payloads from node addresses, lengths from indices, a boundary comparison from a constant, mask bounds and Boolean null markers. |
| D20–22 | Witnessed | [`loop_let_boxes_nullable_functions_typeof_and_wide_objects`](../tests/integration/command_test/inference.rs) captures body writes and generator iterations with a destructuring update. [Translation validation](#loops) proves `fresh` and `distinct`, whose closures keep the variable of one iteration, and `sharedVar` and `sharedLet`, whose iterations share one. Its mutations restore D20 and a single cell for all iterations. D21 and D22 concern generators, which it does not support. |
| D23 | Witnessed | [`callable_instances_preserve_arguments_identity_captures_and_exceptions`](../tests/integration/command_test/inference.rs) reads an enclosing activation. |
| D25 | Witnessed | [`operators_convert_objects_to_any_primitive`](../tests/integration/command_test/inference.rs) returns a BigInt from `valueOf`. |
| D26 | Witnessed | [`structured_clone_shares_storage_only_within_the_copy`](../tests/integration/collection_test.rs) writes through a direct `ArrayBuffer` clone and observes the original buffer unchanged. |
| D27 | Witnessed | [`caught_writes_reach_the_thrown_object`](../tests/integration/command_test/inference.rs) preserves the value written through a caught alias of a thrown object. |
| D28 | Witnessed | [`tuple_guards_survive_writes_to_other_indexes`](../tests/integration/component_test/mod.rs) preserves an unrelated element. |
| D29 | Witnessed | [`every_write_to_a_tuple_reaches_its_typed_view`](../tests/integration/collection_test.rs) exercises indirect writes. |
| D30 | Witnessed | [`every_write_to_a_tuple_reaches_its_typed_view`](../tests/integration/collection_test.rs) and [`tuple_guards_survive_writes_to_other_indexes`](../tests/integration/component_test/mod.rs) catch a write that widens an unrelated tuple slot. |
| D32 | Witnessed | [`typed_stringify_keeps_undeclared_members_and_mutations`](../tests/integration/json_read_test.rs) decodes different record shapes in a fixed tuple and after a rest. |
