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

[Test262](https://github.com/tc39/test262) is the official test suite of ECMAScript. The [Test262 workflow](https://github.com/ahirner/perry-wit/actions/workflows/test262.yml) compiles its cases with the release compiler and runs the components in Node.js. It runs for each release tag and on demand:

```sh
gh workflow run test262.yml --ref my-branch
```

A case applies if Node.js passes it as strict code under `--frozen-intrinsics`. Each case runs with the unmodified harness of Test262. No WIT types or TypeScript annotations are added.

[`inventory.json`](https://github.com/ahirner/perry-wit/blob/main/tests/upstream/test262/inventory.json) counts the results per area and lists the known failures by the directories of Test262. The [areas](https://github.com/ahirner/perry-wit/blob/main/tests/upstream/test262/areas.mjs) use the terms of the catalog below, such as `ecma.array`.

| Outcome | Meaning |
| :--- | :--- |
| `pass` | The component completes, or the compiler rejects an invalid program. |
| `mismatch` | Part of `pass`: the compiler rejects an invalid program with a diagnostic about something else, such as an unsupported regex. The run writes each one to stderr. |
| `compile_fail` | The compiler rejects a valid program or crashes. |
| `runtime_fail` | The component throws, traps or does not complete. |
| `missed_error` | The compiler accepts an invalid program. |
| `timeout` | The compiler takes longer than 60 seconds or the component longer than 20. |

The run compares itself with the inventory:

- **Gained** cases open a pull request against the branch. It removes them from the known failures.
- **Regressed** cases fail the run, and a failed run for a tag blocks the npm release. To accept them, download the reports and commit the inventory:

```sh
gh run download RUN --pattern 'test262-report-*' --dir reports
node tests/upstream/test262/inventory.mjs --accept-regressions reports/*/*.json
```

## Catalog

{{#include conformance-catalog.md}}
