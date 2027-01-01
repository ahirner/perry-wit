# Syntax coverage

**Direct** means the calculus has a rule for the behavior in the last
column. **Derived** means it takes a translation or several rules. Every
unlisted name and any behavior beyond that column is a **Gap**. See the
[law map](LAWS.md) for production obligations.

| Case | Expr | Stmt | MIR | Modeled behavior |
| --- | --- | --- | --- | --- |
| Direct · values | Undefined Null Bool String Number Integer BigInt | | UndefinedOp NullOp StringConstOp BigIntConstOp | [`specialize`](structure.rs) preserves literals. |
| Derived · projection | Object PropertyGet | | FieldGetOp | [`open_row`](schemes.rs) resolves labels in immutable rows. |
| Derived · tuple spread | Array ArraySpread CallSpread | | | [`after_spread`](schemes.rs) and [`read`](logical.rs) locate arguments and suffixes by length. |
| Direct · binding | LocalGet ScopedTemp | Let | LocalOp LoadOp | [`specialize`](structure.rs) preserves immutable bindings under shadowing. |
| Direct · alternatives | | | VariantNewOp VariantTagOp VariantPayloadOp | [`payloads`](examples/values.rs) checks case selection and payload binding for differently shaped alternatives. |
| Direct · transfer | | Return | BrOp ReturnOp | [`block_lowering`](language.rs) preserves explicit continuations and returns. |
| Derived · calls | Call Closure FuncRef | | CallOp CallableEnvironmentOp | [`creation`](functions.rs) and [`guest_functions`](examples/replayed.rs) cover function objects and tail calls with an explicit continuation. |
| Direct · writes | LocalSet Update | | StoreOp | [`preserves`](jobs.rs) checks scalar cells, including alias writes and arithmetic updates. |
| Derived · globals | GlobalGet GlobalSet | | GlobalLoadOp | [`persistent_zero`](examples/replayed.rs) reads a module cell across calls. |
| Direct · throw | | Throw | RaiseOp | [`raise`](language.rs) jumps to a handler or emits an uncaught exception. |
| Derived · catch | | Try | CatchOp | [`decode_timing`](examples/replayed.rs) handles a failed decode with an explicit handler. |
| Derived · jobs | Await QueueMicrotask | | AwaitOp | [`fifo`](jobs.rs) orders ready jobs. [`resume`](examples/scheduling.rs) covers host fulfillment and rejection. |
| Derived · operators | Binary | | BinaryOp | [`apply`](language.rs) covers numeric addition, subtraction, multiplication, division and low-byte extraction. |
| Derived · equality | | | CompareOp | [`same`](functions.rs) compares function IDs. |
| Derived · conversion | | | NumericCastOp | [`conversion`](numbers.rs) wraps integers to a destination width. |
| Derived · typed decoding | JsonParse JsonParseTyped | | JsonDecodeOp | [`decode`](intent.rs) accepts preclassified numeric tokens and records with an optional integer id. [`record_boundary`](examples/replayed.rs) distinguishes exact and rounded results. |

[`inventory.py`](inventory.py) checks names and linked functions during
`scripts/check.sh proofs`. A change in operands or semantics under an
existing name still needs review.
