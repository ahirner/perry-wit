---
name: develop-verus-proofs
description: Plan, develop, simplify or review Perry-WIT proofs with rust-verify-with-verus. Choose the model or refinement proof root, trace a compiler decision and check its witnesses and coverage.
---

# Develop Perry-WIT proofs

Start with the behavior a caller can distinguish and the last decision
the proof must cover. For new work use `spec-planning` and the law patterns
in `rust-verify-with-verus`.

## Choose the endpoint

- **Structural laws (R1).** Start at the [structural model](../../../proofs/model/README.md).
  Keep the [model root](../../../proofs/model/verify.rs) independent of evaluation
  strategy and compiler data structures. Check the [syntax map](../../../proofs/COVERAGE.md)
  for a direct rule, a derivation or a gap.
- **Executable operation (R2) or producer and consumer (R3).** Find the
  [guarantee and remaining obligation](../../../proofs/README.md).
  Read [the architecture](../../../ARCHITECTURE.md) and trace the HIR or WIT
  fact to the operation that uses it. Keep work and space bounds separate.

Register new modules in the corresponding root. The [refinement root](../../../proofs/refinement/verify.rs)
checks an executable validator against independent source and target interpretations.
Keep proofs out of production code. Document mechanical [extraction assumptions](../../../proofs/README.md#extraction-assumptions)
and prove any semantic correspondence inside the validator.

## Challenge the claim

Use a reachable example with an independent expected result. For example,
a [read of another property](../../../proofs/refinement/extract/changes.rs) has the right type
but returns the other value. Two interpretations can share the same mistake.

- Run `scripts/check.sh model refinement` for both roots. For the [model alone](../../../proofs/model/README.md#verification)
  change one structural decision in a scratch copy and keep its oracle fixed.
- Use `scripts/check.sh witnesses` for real compilations. A change of emitted MIR
  tests the unproven capture. Verus covers the validator itself.
  Let CI report a failing law before pushing a
  repair because another push cancels the run.
- Update the affected guarantee, witness and coverage rows. Retire a weaker
  law only when its replacement excludes the same defects.

## Compiler changes

Node is the behavioral reference. After solver or lowering changes run
`scripts/check.sh upstream`. Report compile time and component size.

Keep Test262 held out. Derive defects from laws, specifications and local
programs. Before pushing, predict the gain per commit. Run the branch workflow
for gains and regressions. Inspect a case only after a regression.
