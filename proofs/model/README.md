# Structural model

This model describes immutable values with opaque leaves of type `A`.
A leaf can hold a scalar or the identity of a suspended computation.
Looking up a field returns its payload without deciding when to evaluate it.

| Module | Guarantee |
| --- | --- |
| [Structure](structure.rs) | For a typed term, specializing names to slots preserves the result and its shape. Lookup uses the first matching label. |
| [Schemes](schemes.rs) | Each applicable substitution of a typed scheme preserves its result. An open row can require a member while leaving other fields unconstrained. Tuple positions depend on actual argument counts. |
| [Lazy demand](demand.rs) | Reading a projected field forces only the addressed thunk and leaves sibling diverging fields unevaluated. |
| [Logical types](logical.rs) | Sets of values describe unions, refinements, field presence and variable-length sequences. Specialization preserves membership. |

`Value::lookup` returns `End` on a miss. An empty row also has that
value. Use `logical::field` when the distinction matters. The
[verification root](verify.rs) checks that example, projections across
opposite field orders and both outcomes of a variant case.

## Perry-WIT contracts

The [validator](../refinement/verify.rs) imports `structure.rs` directly.
Its [record representation](../refinement/records.rs) pairs each value
with its insertion rank. The [trace](../refinement/trace.rs) uses
`projection` when reading the property and then its content. Evaluation
order and operation requests belong to the validator.

The [syntax inventory](../COVERAGE.md) maps Perry operations to these
structural laws. [Production obligations](../README.md#production-obligations)
track what still needs to be established about executable code.

## Verification

Run `scripts/check.sh model` for the inventory and structural laws.
For the model alone, run the following from the repository root.

```sh
nix shell .#verus -c rust_verify --no-cheating --rlimit 30 --edition=2024 -D warnings --crate-type lib proofs/model/verify.rs
```
