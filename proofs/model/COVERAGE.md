# Syntax coverage

Each row maps HIR variants and MIR operations to the behavior covered by
the [model](README.md). **Direct** identifies a rule in the calculus.
**Derived** identifies a case expressed through other rules. **Gap**
covers unlisted names and behavior beyond the stated rule. Production
compiler support requires [separate evidence](LAWS.md).

| Case | Expr | Stmt | MIR | Modeled behavior |
| --- | --- | --- | --- | --- |
| Direct · values | Undefined Null Bool String Number Integer BigInt | | UndefinedOp NullOp StringConstOp BigIntConstOp | `specialize` preserves literal values. |
| Direct · projection | Object PropertyGet | | AllocOp FieldGetOp | `projection` and `open_row` resolve a named field to its slot in an immutable row. |
| Derived · tuple spread | Array ArraySpread CallSpread | | | `after_spread` locates arguments after an evaluated tuple. [`Sequence::read`](logical.rs) checks optional, rest and suffix positions at the actual length. |
| Direct · binding | LocalGet ScopedTemp | Let | LocalOp LoadOp | `specialize` preserves immutable bindings under shadowing. |
| Direct · alternatives | Conditional | If Switch | VariantNewOp VariantTagOp CondBrOp | `check_specialization` checks tag tests whose branches have the same result shape. |
| Direct · transfer | Call Closure FuncRef | Return | CallOp BrOp ReturnOp CallableEnvironmentOp | `block_lowering` preserves explicit continuations. `Enter` allocates a fresh frame. [`Create`](functions.rs) allocates function IDs over selected cells. `Publish` preserves the IDs. |
| Direct · writes | LocalSet PropertySet PropertyUpdate Update GlobalGet GlobalSet | | StoreOp FieldSetOp GlobalLoadOp AggregateViewOp | [`sharing`](allocation.rs) and [`preserves`](jobs.rs) maintain one domain per cell across direct writes, alias writes and arithmetic updates. |
| Direct · failure | | Throw Try | RaiseOp CatchOp | `raise` transfers control to an explicit handler or reports an uncaught throw. |
| Direct · jobs | Await QueueMicrotask | | AsyncCallOp AwaitOp PromiseSettleOp ForeignOp | `fifo` and `host_order` preserve queue order and reaction registration order. `resume` covers fulfillment and rejection after suspension. |
| Direct · operators | Binary | | BinaryOp | `Same` compares function IDs. `Arithmetic::apply` defines addition, subtraction, multiplication, division and low-byte extraction for Number and BigInt. Mixed operands yield `TypeError`. |
| Direct · conversion | | | NumericCastOp | [`conversion`](numbers.rs) wraps integers to the destination width. `integral_exact` covers safe integers. `round_trip` covers values that fit the integer domain. |
| Derived · typed decoding | JsonParse JsonParseTyped | | JsonDecodeOp | For a fresh JSON integer token or `-0`, [`Site::resolve`](intent.rs) gives a direct schema priority over a declared destination. Otherwise decoding is dynamic. |

## Updating the map

[`inventory.py`](inventory.py) reads this table. Start each row with
`Direct` or `Derived`, list space-separated names once per column and
name the rule in the last cell. Run from the repository root.

```sh
python3 proofs/model/inventory.py
```

The script reads the pinned HIR from Cargo's cache. To use a local checkout,
pass its `crates/perry-hir/src/ir` directory as the first argument. The
inventory checks names only. Review changes to operands or behavior within
an existing operation separately.
