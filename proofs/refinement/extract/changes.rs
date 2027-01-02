//! The MIR capture reports each fact that a change of the compiled function can touch.
use super::*;
use perry_mir::{
    AllocOp, BinaryOp, CallOp, CondBrOp, FieldGetOp, FieldOrder, FieldSetOp, GlobalLoadOp, RaiseOp,
    RethrowOp, ReturnOp, StoreOp, TruthyOp,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::{StringAttr, TypeAttr},
        op_interfaces::{OneRegionInterface, OneResultInterface},
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    context::Ptr,
    linked_list::ContainsLinkedList,
    operation::Operation,
    r#type::Typed,
};

fn operations<O: Op>(ctx: &Context, f: &FuncOp) -> Vec<O> {
    (perry_mir::operations(ctx, f).into_iter())
        .filter_map(|op| Operation::get_op::<O>(op, ctx))
        .collect()
}

fn erase<O: Op>(ctx: &mut Context, f: &FuncOp) {
    let op = operations::<O>(ctx, f)[0].get_operation();
    Operation::erase(op, ctx);
}

fn entry(ctx: &Context, f: &FuncOp) -> Ptr<BasicBlock> {
    f.get_region(ctx).deref(ctx).get_head().unwrap()
}

/// Declare the types that the arguments of the entry block have.
fn redeclare(ctx: &mut Context, f: &FuncOp) {
    let entry = entry(ctx, f);
    let arguments = (entry.deref(ctx).arguments())
        .map(|argument| argument.get_type(ctx))
        .collect();
    let results = f.get_type(ctx).deref(ctx).res_types();
    let signature = FunctionType::get(ctx, arguments, results);
    f.set_attr_builtin_func_type(ctx, TypeAttr::new(signature.into()));
}

/// Make the first argument a pending exception and return.
fn leave_pending(ctx: &mut Context, f: &FuncOp) {
    let thrown = entry(ctx, f).deref(ctx).get_argument(0);
    let raise = RaiseOp::new(ctx, thrown).get_operation();
    let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
    raise.insert_before(ctx, exit);
}

fn closure(lowered: &Lowered) -> FuncOp {
    (lowered.functions())
        .find(|f| !perry_mir::is_exported(&lowered.ctx, f))
        .unwrap()
}

fn swap_operands(ctx: &Context, op: Ptr<Operation>) {
    let (a, b) = (op.deref(ctx).get_operand(0), op.deref(ctx).get_operand(1));
    Operation::replace_operand(op, ctx, 0, b);
    Operation::replace_operand(op, ctx, 1, a);
}

#[derive(Clone, Copy)]
enum Rejection {
    Different,
    Unsupported,
    NotExported,
}

impl Rejection {
    fn matches(self, outcome: &Outcome) -> bool {
        match self {
            Self::Different => matches!(outcome, Outcome::Different(_)),
            Self::Unsupported => *outcome == Outcome::UnsupportedTarget,
            Self::NotExported => *outcome == Outcome::NotExported,
        }
    }
}

struct Change {
    name: &'static str,
    text: &'static str,
    rejection: Rejection,
    /// Edits the exported function or the closure that it creates.
    apply: fn(&mut Lowered, &FuncOp),
}

/// Two captured variables of the same type that a closure reads and writes.
const CELLS: &str = "export function f(a: number, b: number): number {
    let p = a;
    let q = b;
    const g = (x: number): number => { p = p + x; q = q * x; return p; };
    g(2);
    return p - q;
}";

const CHANGES: &[Change] = &[
    Change {
        name: "operands of the same type",
        text: "export function f(a: boolean, b: boolean) { return { left: a, right: b }; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation())
        },
    },
    Change {
        name: "declaration order in place of insertion order",
        text: "export function f(a: boolean, b: boolean) { return { right: b, left: a }; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            operations::<AllocOp>(ctx, f)[0]
                .set_attr_perry_field_order(ctx, FieldOrder(vec![0, 1]));
        },
    },
    Change {
        name: "receiver of the same shape",
        text: "export function f(a: boolean, b: boolean) {
            const r = { left: a, right: b };
            const s = { left: b, right: a };
            return r.left;
        }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let other = operations::<AllocOp>(ctx, f)[1].get_result(ctx);
            let read = operations::<FieldGetOp>(ctx, f)[0].get_operation();
            Operation::replace_operand(read, ctx, 0, other);
        },
    },
    Change {
        name: "property of the same type",
        text: "export function f(a: boolean, b: boolean) { return { left: a, right: b }.left; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            operations::<FieldGetOp>(ctx, f)[0]
                .set_attr_perry_get_field(ctx, StringAttr::new("right".into()));
        },
    },
    Change {
        name: "function with the name of a specialization",
        text: "function f(x: boolean) { return x; }
        function f_instance_1(x: boolean) { return false; }
        export function run(x: boolean) { const other = f_instance_1(x); return f(x); }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let calls = operations::<CallOp>(ctx, f);
            let other = calls[0].get_attr_perry_callee(ctx).unwrap().clone();
            calls[1].set_attr_perry_callee(ctx, other);
        },
    },
    Change {
        name: "arguments of the same type",
        text: "function g(x: number, y: number) { return x - y; }
        export function f(a: number, b: number) { return g(a, b); }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            swap_operands(ctx, operations::<CallOp>(ctx, f)[0].get_operation())
        },
    },
    Change {
        name: "captured variables of the same type",
        text: "export function f(a: number, b: number) {
            const g = (x: number): number => a - b * x;
            return g(3);
        }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation())
        },
    },
    Change {
        name: "module variable of the same type",
        text: "let p = 1;
        let q = 2;
        export function f(a: number) { p = a; q = p + 1; return p - q; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let loads = operations::<GlobalLoadOp>(ctx, f);
            let [.., p, q] = &loads[..] else {
                panic!("two loads")
            };
            let other = q.get_operation().deref(ctx).get_operand(0);
            Operation::replace_operand(p.get_operation(), ctx, 0, other);
        },
    },
    Change {
        name: "slot without a property",
        text: "export function f(a: boolean, b: boolean) {
            const s = { left: b, right: b };
            return a ? { left: a } : s;
        }",
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            let allocations = operations::<AllocOp>(ctx, f);
            let (full, partial) = (&allocations[0], &allocations[1]);
            let right = full.get_operation().deref(ctx).get_operand(1);
            Operation::replace_operand(partial.get_operation(), ctx, 1, right);
            partial.set_attr_perry_field_order(ctx, FieldOrder(vec![0]));
        },
    },
    Change {
        name: "exported parameters in another order",
        text: "export function f(a: boolean, b: boolean) { return { left: a, right: b }; }",
        rejection: Rejection::Unsupported,
        apply: |Lowered {
                    ctx, declarations, ..
                },
                f| {
            swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation());
            let declaration = declarations.get_mut(&f.get_symbol_name(ctx)).unwrap();
            declaration.arguments.swap(0, 1);
        },
    },
    Change {
        name: "export without an unread parameter",
        text: "export function f(a: boolean, unread: boolean) { return a; }",
        rejection: Rejection::Unsupported,
        apply: |Lowered {
                    ctx, declarations, ..
                },
                f| {
            BasicBlock::pop_argument(entry(ctx, f), ctx);
            redeclare(ctx, f);
            let declaration = declarations.get_mut(&f.get_symbol_name(ctx)).unwrap();
            declaration.arguments.pop();
        },
    },
    Change {
        name: "export without its name",
        text: "export function f(a: boolean) { return a; }",
        rejection: Rejection::NotExported,
        apply: |Lowered { ctx, .. }, f| {
            let exports = Identifier::try_from("perry_exports").unwrap();
            let removed = (f.get_operation().deref_mut(ctx).attributes.0).remove(&exports);
            assert!(removed.is_some());
        },
    },
    Change {
        name: "export without its declaration",
        text: "export function f(a: boolean) { return a; }",
        rejection: Rejection::NotExported,
        apply: |Lowered {
                    ctx, declarations, ..
                },
                f| {
            declarations.remove(&f.get_symbol_name(ctx)).unwrap();
        },
    },
    Change {
        name: "wrong specialization after an unsupported one",
        text: "function g(x, a: number, b: number) { return { x, d: a - b }; }
        export function f(a: number, b: number): number { return g(true, a, b).d - g(1, a, b).d; }",
        rejection: Rejection::Different,
        apply: |lowered, _| {
            let internal: Vec<_> = (lowered.functions())
                .filter(|f| !perry_mir::is_exported(&lowered.ctx, f))
                .collect();
            let [unsupported, wrong] = internal[..] else {
                panic!("two specializations")
            };
            let ctx = &mut lowered.ctx;
            leave_pending(ctx, &unsupported);
            swap_operands(ctx, operations::<BinaryOp>(ctx, &wrong)[0].get_operation());
        },
    },
    Change {
        name: "export that trusts the type of its argument",
        text: "export function f(x: unknown): number {
            const r = { k: true };
            return x ? 1 : 2;
        }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let record = operations::<AllocOp>(ctx, f)[0];
            let (ty, always) = (
                record.get_result(ctx).get_type(ctx),
                record.get_operation().deref(ctx).get_operand(0),
            );
            let branch = operations::<CondBrOp>(ctx, f)[0].get_operation();
            Operation::replace_operand(branch, ctx, 0, always);
            erase::<TruthyOp>(ctx, f);
            let argument = entry(ctx, f).deref(ctx).get_argument(0);
            argument.set_type(ctx, ty);
            redeclare(ctx, f);
        },
    },
    Change {
        name: "property write that never happens",
        text: "export function f(a: number) { const o = { x: a }; o.x = a + 1; return o.x; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| erase::<FieldSetOp>(ctx, f),
    },
    Change {
        name: "property writes in another order",
        text: "export function f(a: number, b: number) {
            const o = { x: 0 };
            o.x = a;
            o.x = b;
            return o.x;
        }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let writes = operations::<FieldSetOp>(ctx, f);
            let (first, second) = (writes[0].get_operation(), writes[1].get_operation());
            first.unlink(ctx);
            first.insert_after(ctx, second);
        },
    },
    Change {
        name: "variable write that never happens",
        text: "let p = 1; export function f(a: number) { p = a; return p; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| erase::<StoreOp>(ctx, f),
    },
    Change {
        name: "return in place of a throw",
        text: "export function f(a: boolean, n: number): number { if (a) throw n; return n; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let raise = operations::<RaiseOp>(ctx, f)[0].get_operation();
            let thrown = raise.deref(ctx).get_operand(0);
            let result = ReturnOp::new(ctx, vec![thrown]).get_operation();
            result.insert_before(ctx, raise);
            erase::<RethrowOp>(ctx, f);
            erase::<RaiseOp>(ctx, f);
        },
    },
    Change {
        name: "pending exception without a throw",
        text: "export function f(n: number): number { return n; }",
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| leave_pending(ctx, f),
    },
    Change {
        name: "read of another captured cell",
        text: CELLS,
        rejection: Rejection::Different,
        apply: |lowered, _| {
            let (ctx, g) = (&lowered.ctx, closure(lowered));
            let writes = operations::<FieldSetOp>(ctx, &g);
            let other = writes[1].get_operation().deref(ctx).get_operand(0);
            let read = operations::<FieldGetOp>(ctx, &g).pop().unwrap();
            Operation::replace_operand(read.get_operation(), ctx, 0, other);
        },
    },
    Change {
        name: "write to another captured cell",
        text: CELLS,
        rejection: Rejection::Different,
        apply: |lowered, _| {
            let (ctx, g) = (&lowered.ctx, closure(lowered));
            let writes = operations::<FieldSetOp>(ctx, &g);
            let other = writes[0].get_operation().deref(ctx).get_operand(0);
            Operation::replace_operand(writes[1].get_operation(), ctx, 0, other);
        },
    },
];

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn changes_are_rejected() {
    let mut validator = Validator::start();
    let mut survivors = Vec::new();
    for change in CHANGES {
        let Change { name, text, .. } = change;
        let mut compilation = compile("fixture.ts", text);
        let before = compilation.outcomes(&mut validator);
        let validates = before.iter().all(|(_, outcome)| outcome.validates());
        assert!(validates, "{name}\n{before:?}");
        let lowered = &mut compilation.lowered;
        let exported = (lowered.functions())
            .find(|f| perry_mir::is_exported(&lowered.ctx, f))
            .unwrap();
        (change.apply)(lowered, &exported);
        verify_operation(lowered.module.get_operation(), &lowered.ctx)
            .unwrap_or_else(|_| panic!("Pliron rejects {name}"));
        let after = compilation.outcomes(&mut validator);
        if !after
            .iter()
            .any(|(_, outcome)| change.rejection.matches(outcome))
        {
            survivors.push((name, after));
        }
    }
    validator.finish();
    assert!(survivors.is_empty(), "{survivors:#?}");
}
