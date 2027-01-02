# Perry syntax and the structural model

The [model](model/README.md) gives a **Direct** rule for a structural
operation or a **Derived** rule that needs a translation. The last column
limits each claim. Every other name is a **Gap** in this model.
The [validator census](README.md#coverage) separately measures which
compiled functions the translation validator accepts.

| Case | Expr | Stmt | MIR | Modeled behavior |
| --- | --- | --- | --- | --- |
| Direct · values | Undefined Null Bool String Number Integer BigInt | | UndefinedOp NullOp StringConstOp BigIntConstOp | [`specialize`](model/structure.rs) preserves literals as opaque values. |
| Derived · function reference | | | StaticFunctionOp | [`specialize`](model/structure.rs) preserves the name and empty environment of a constant function. Calls and erasure are outside this structural rule. |
| Derived · projection | Object PropertyGet | | FieldGetOp | [`open_row`](model/schemes.rs) resolves labels in immutable rows. |
| Derived · tuple spread | Array ArraySpread CallSpread | | | [`after_spread`](model/schemes.rs) and [`read`](model/logical.rs) locate arguments and suffixes by length. |
| Direct · binding | LocalGet ScopedTemp | Let | LocalOp LoadOp | [`specialize`](model/structure.rs) preserves immutable bindings under shadowing. |
| Direct · alternatives | | | VariantNewOp VariantTagOp VariantPayloadOp | [`payloads`](model/verify.rs) checks case selection and payload binding for differently shaped alternatives. |

[`inventory.py`](inventory.py) checks names and linked functions during
`scripts/check.sh model`. A change in operands or semantics under an
existing name still needs review.
