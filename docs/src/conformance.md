# Conformance

`perry-conformance` tests Perry-WIT differentially against Node.js.
A contract names one capability, such as `ecma.string.operations`, and supplies directed cases plus a property-based generator (`proptest`) of TypeScript programs and inputs.
Executable cases and their metamorphic variants run under Node.js and as compiled components in Wasmtime with WASI 0.3, fuel metering, and memory limits. Aggregate cases with exact integers beyond 2^53 compare against an expected-value model instead.
The runner checks that each variant matches its oracle and that transformations preserve return values, evaluation traces and standard streams. Rejection cases and their variants must report the required diagnostic.

## Expected Outcomes

Each case declares what must happen:

| Outcome | Meaning |
| :--- | :--- |
| `EquivalentExecution` | The component produces the same observable result as Node.js. |
| `CompilerRejection` | The compiler rejects the program with a diagnostic, for constructs outside the subset. |
| `InjectedFaultDetection` | The harness detects a deliberately broken export adapter: a wrong value, a dropped effect or a leaked host resource. These cases test the harness itself. |
| `BoundedGrowth` | Fuel for an input of size 4n is at most 6 times the fuel for size n. This admits O(n log n) work and rejects quadratic growth (16 times). |

## Expected-Pass List

`passing.txt` in `perry-conformance` lists the contracts that must pass.
A listed contract that fails is a regression, and an unlisted contract that passes fails the run until it is added, so the list only grows.
`deferred.txt` records contracts outside the supported domain with their exclusion rationale.

```sh
cargo run -p perry-conformance -- check
cargo run -p perry-conformance -- check --select node.fs
cargo run -p perry-conformance -- list
cargo run -p perry-conformance -- doc
```

`--select` filters by contract ID prefix. `doc` prints the catalog table below.

## Test262

[Test262](https://github.com/tc39/test262) is the official ECMAScript test suite. Each case runs as a compiled component in Node.js, with the unmodified harness of the suite.

A case is judged if Node.js itself passes it as strict code with frozen intrinsics. This leaves out sloppy mode, cases that modify built-ins, and features that Node.js lacks.

A valid program passes if its component completes, including the suite's own assertions about thrown errors. An invalid program passes if the compiler rejects it. A diagnostic about something else, such as an unsupported regular expression, counts as a mismatch within the passes.

The results are compared with an inventory of known failures, grouped by areas such as `ecma.array`. A failure outside the inventory is a regression. A known failure that passes is a gain and leaves the inventory.

## Catalog

{{#include conformance-catalog.md}}
