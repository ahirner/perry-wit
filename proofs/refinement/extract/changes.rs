//! The MIR capture reports each fact that a change of the compiled function can touch.
use super::*;
use perry_mir::{AllocOp, CallOp, FieldGetOp, FieldOrder, GlobalLoadOp};
use pliron::{
    builtin::{attributes::StringAttr, op_interfaces::OneResultInterface},
    context::Ptr,
    operation::Operation,
};

fn operations<O: Op>(ctx: &Context, f: &FuncOp) -> Vec<O> {
    (perry_mir::operations(ctx, f).into_iter())
        .filter_map(|op| Operation::get_op::<O>(op, ctx))
        .collect()
}

fn swap_operands(ctx: &Context, op: Ptr<Operation>) {
    let (a, b) = (op.deref(ctx).get_operand(0), op.deref(ctx).get_operand(1));
    Operation::replace_operand(op, ctx, 0, b);
    Operation::replace_operand(op, ctx, 1, a);
}

struct Change {
    name: &'static str,
    text: &'static str,
    apply: fn(&Context, &FuncOp),
}

const CHANGES: [Change; 8] = [
    Change {
        name: "operands of the same type",
        text: "export function f(a: boolean, b: boolean) { return { left: a, right: b }; }",
        apply: |ctx, f| swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation()),
    },
    Change {
        name: "declaration order in place of insertion order",
        text: "export function f(a: boolean, b: boolean) { return { right: b, left: a }; }",
        apply: |ctx, f| {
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
        apply: |ctx, f| {
            let other = operations::<AllocOp>(ctx, f)[1].get_result(ctx);
            let read = operations::<FieldGetOp>(ctx, f)[0].get_operation();
            Operation::replace_operand(read, ctx, 0, other);
        },
    },
    Change {
        name: "property of the same type",
        text: "export function f(a: boolean, b: boolean) { return { left: a, right: b }.left; }",
        apply: |ctx, f| {
            operations::<FieldGetOp>(ctx, f)[0]
                .set_attr_perry_get_field(ctx, StringAttr::new("right".into()));
        },
    },
    Change {
        name: "function with the name of a specialization",
        text: "function f(x: boolean) { return x; }
        function f_instance_1(x: boolean) { return false; }
        export function run(x: boolean) { const other = f_instance_1(x); return f(x); }",
        apply: |ctx, f| {
            let calls = operations::<CallOp>(ctx, f);
            let other = calls[0].get_attr_perry_callee(ctx).unwrap().clone();
            calls[1].set_attr_perry_callee(ctx, other);
        },
    },
    Change {
        name: "arguments of the same type",
        text: "function g(x: number, y: number) { return x - y; }
        export function f(a: number, b: number) { return g(a, b); }",
        apply: |ctx, f| swap_operands(ctx, operations::<CallOp>(ctx, f)[0].get_operation()),
    },
    Change {
        name: "captured variables of the same type",
        text: "export function f(a: number, b: number) {
            const g = (x: number): number => a - b * x;
            return g(3);
        }",
        apply: |ctx, f| swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation()),
    },
    Change {
        name: "module variable of the same type",
        text: "let p = 1;
        let q = 2;
        export function f(a: number) { p = a; q = p + 1; return p - q; }",
        apply: |ctx, f| {
            let loads = operations::<GlobalLoadOp>(ctx, f);
            let [.., p, q] = &loads[..] else {
                panic!("two loads")
            };
            let other = q.get_operation().deref(ctx).get_operand(0);
            Operation::replace_operand(p.get_operation(), ctx, 0, other);
        },
    },
];

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn changed_functions_differ() {
    let mut validator = Validator::start();
    for Change { name, text, apply } in CHANGES {
        let mut compilation = compile("fixture.ts", text);
        let before = compilation.outcomes(&mut validator);
        let validates = before.iter().all(|(_, outcome)| outcome.validates());
        assert!(validates, "{name}\n{before:?}");
        let ctx = &compilation.lowered.ctx;
        let exported = (compilation.lowered.functions())
            .find(|f| perry_mir::is_exported(ctx, f))
            .unwrap();
        apply(ctx, &exported);
        verify_operation(exported.get_operation(), ctx)
            .unwrap_or_else(|_| panic!("Pliron rejects {name}"));
        let after = compilation.outcomes(&mut validator);
        let different = |(_, outcome): &(_, _)| matches!(outcome, Outcome::Different(_));
        assert!(after.iter().any(different), "{name}\n{after:?}");
    }
    validator.finish();
}
