---
name: develop-verus-proofs
description: Develop, simplify and review Verus proofs for Perry's
  executable Rust and compiler guarantees.
---

# Develop Verus proofs

1. Choose an R0 row or boundary in proofs/README.md whose failure
   programs can observe, preferably connecting proved operations.
   Take expected results from an independent oracle.
2. Derive the law from semantics, never from the function it checks.
   Constrain every result and changed state. Bound work by distinct
   inputs and storage independently of history. For new laws, have a
   separate agent withhold defects.
3. Simplify production before proving. Give each decision one owner.
   Prefer types that exclude invalid states. If proofs outgrow
   guarantees, change the representation.
4. Prove few general laws over bodies Cargo runs, from producer to
   consumer. Search pinned vstd first. Prefer type invariants, scoped
   broadcast lemmas and shared trait contracts. Preserve existing
   guarantees and trusted boundaries.
5. Production mutations must fail their intended obligations in native
   diagnostics. Report withheld defects that escape before revising.
   Keep execution witnesses.
6. A violation needs a program contradicting the law. Repair only when
   asked.
7. Remove redundant proof code and reverify. Update README levels and
   boundaries. Report production, proof, test and compiler cost, lost
   guarantees and added trust.

## Verus references

[Agent workflow](https://verus-lang.github.io/verus/guide/llmforverusproof.html) · [Debugging](https://verus-lang.github.io/verus/guide/checklist.html) · [Type invariants](https://verus-lang.github.io/verus/guide/container_bst_type_invariant.html) · [Broadcast lemmas](https://verus-lang.github.io/verus/guide/broadcast_proof.html) · [Performance](https://verus-lang.github.io/verus/guide/performance.html)

Cache the source matching the flake’s Verus version. After the first fetch, both commands support `nix --offline`.

```sh
version=$(nix eval --raw .#verus.version)
src=$(nix flake prefetch --json "https://github.com/verus-lang/verus/archive/refs/tags/release/$version.tar.gz" | jq -er .storePath)/source
```

Search `$src/vstd` for lemmas. Read `$src/docs/guide/src/SUMMARY.md` or open a chapter by replacing its `.html` suffix with `.md` in that directory.
