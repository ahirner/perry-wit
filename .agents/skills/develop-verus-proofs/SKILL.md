---
name: develop-verus-proofs
description: Develop, simplify and review Verus proofs for Perry's
  executable Rust and compiler guarantees.
---

# Develop Verus proofs

- Read proofs/README.md and identify the intended guarantee,
  refinement boundary and trusted adapters.
- State the semantic obligation independently of its implementation.
  Identify a production mutation that should violate it.
- Simplify production representations before expanding proofs.
  Prefer types that exclude invalid states and shared operations
  that inherit existing guarantees.
- Search the pinned vstd sources for applicable lemmas before
  introducing mathematical machinery.
- Prefer type invariants for private representation constraints,
  scoped broadcast lemmas for repeated deductions and shared
  trait contracts for genuinely common behavior.
- Keep phase, history and caller obligations explicit. Try a
  type invariant for facts that hold at construction and after
  each mutation.
  Check [unwinding](https://verus-lang.github.io/verus/guide/reference-unwind-sig.html)
  on the callee borrowing a field read by the invariant.
  Marking a wrapper `no_unwind` requires proof for its calls too.
  Benchmark any workaround that moves or rebuilds a collection.
- Verify the executable bodies used by Cargo. Preserve existing
  preconditions, guarantees and trusted boundaries.
  Check that the proof root still includes the production file.
- Diagnose failures using native Verus diagnostics.
- After verification, remove redundant predicates, assertions,
  lemmas and annotations. Reverify after simplification.
  Try deleting a whole helper before pruning individual hints.
  Remove one assertion or proof block at a time and restore
  the ones needed for verification or readability.
- Scope collection broadcasts to their consumers. Try changing
  one quantifier’s trigger at a time. Compare solver effort per
  function with `--time-expanded --output-json` at fixed limits
  on both a passing proof and its failing mutation.
- Demonstrate that relevant production mutations fail their
  intended obligations. Preserve independent execution witnesses.
  For a work bound, try bypassing the measured accessor.
  Distinguish an API that prevents the edit from a well-typed
  mutation that preserves results and fails only on work.
- Measure combined production, proof and test changes.

## Verus references

[Agent workflow](https://verus-lang.github.io/verus/guide/llmforverusproof.html) · [Debugging](https://verus-lang.github.io/verus/guide/checklist.html) · [Type invariants](https://verus-lang.github.io/verus/guide/container_bst_type_invariant.html) · [Broadcast lemmas](https://verus-lang.github.io/verus/guide/broadcast_proof.html) · [Performance](https://verus-lang.github.io/verus/guide/performance.html)

Cache the source matching the flake’s Verus version. After the first fetch, both commands support `nix --offline`.

```sh
version=$(nix eval --raw .#verus.version)
src=$(nix flake prefetch --json "https://github.com/verus-lang/verus/archive/refs/tags/release/$version.tar.gz" | jq -er .storePath)/source
```

Search `$src/vstd` for lemmas. Read `$src/docs/guide/src/SUMMARY.md` or open a chapter by replacing its `.html` suffix with `.md` in that directory.
