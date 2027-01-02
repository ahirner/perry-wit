//! The MIR capture reports each fact that a change of the compiled function can touch.
use super::*;
use perry_mir::{
    Absence, AllocOp, BinaryOp, BrOp, CallOp, CompareKind, CompareOp, CondBrOp, FieldGetOp,
    FieldOrder, FieldSetOp, GlobalLoadOp, IsAbsentOp, RaiseOp, RecordType, RethrowOp, ReturnOp,
    StoreOp, TruthyOp,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::{StringAttr, TypeAttr, UnitAttr},
        op_interfaces::OneResultInterface,
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    context::Ptr,
    operation::Operation,
    r#type::Typed,
};

mod cells;
mod contracts;

fn operations<O: Op>(ctx: &Context, f: &FuncOp) -> Vec<O> {
    (perry_mir::operations(ctx, f).into_iter())
        .filter_map(|op| Operation::get_op::<O>(op, ctx))
        .collect()
}

fn erase<O: Op>(ctx: &mut Context, f: &FuncOp) -> Option<()> {
    let op = operations::<O>(ctx, f).first()?.get_operation();
    Operation::erase(op, ctx);
    Some(())
}

/// Declare the types that the arguments of the entry block have.
fn redeclare(ctx: &mut Context, f: &FuncOp) {
    let entry = f.get_entry_block(ctx);
    let arguments = (entry.deref(ctx).arguments())
        .map(|argument| argument.get_type(ctx))
        .collect();
    let results = f.get_type(ctx).deref(ctx).res_types();
    let signature = FunctionType::get(ctx, arguments, results);
    f.set_attr_builtin_func_type(ctx, TypeAttr::new(signature.into()));
}

/// Make the first argument a pending exception and return.
fn leave_pending(ctx: &mut Context, f: &FuncOp) -> Option<()> {
    let thrown = f.get_entry_block(ctx).deref(ctx).get_argument(0);
    let raise = RaiseOp::new(ctx, thrown).get_operation();
    let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
    raise.insert_before(ctx, exit);
    Some(())
}

fn swap_operands(ctx: &Context, op: Ptr<Operation>) {
    let (a, b) = (op.deref(ctx).get_operand(0), op.deref(ctx).get_operand(1));
    Operation::replace_operand(op, ctx, 0, b);
    Operation::replace_operand(op, ctx, 1, a);
}

/// Call the function that another call reaches.
fn redirect(ctx: &Context, call: &CallOp, other: &CallOp) -> Option<()> {
    let callee = other.get_attr_perry_callee(ctx)?.clone();
    call.set_attr_perry_callee(ctx, callee);
    Instance::of(ctx, other)?.attach(ctx, call);
    Some(())
}

#[derive(Clone, Copy)]
enum Rejection {
    Different,
    Unsupported,
    NotExported,
}

impl Rejection {
    fn matches(self, outcome: &Judgment) -> bool {
        match self {
            Self::Different => matches!(outcome, Judgment::Different(_)),
            Self::Unsupported => *outcome == Judgment::UnsupportedTarget,
            Self::NotExported => *outcome == Judgment::NotExported,
        }
    }
}

struct Change {
    name: &'static str,
    text: &'static str,
    rejection: Rejection,
    /// Edits the exported function or the closure that it creates.
    apply: fn(&mut Lowered, &FuncOp) -> Option<()>,
}

const CHANGES: &[Change] = &[
    Change {
        name: "exception resumes the normal path",
        text: programs::CAUGHT,
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            let check = operations::<CompareOp>(ctx, f).into_iter().next()?;
            (*check.get_attr_perry_compare_kind(ctx)? == CompareKind::Ne).then_some(())?;
            check.set_attr_perry_compare_kind(ctx, CompareKind::Eq);
            Some(())
        },
    },
    Change {
        name: "catch returns the normal value",
        text: programs::CAUGHT,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let catch = operations::<perry_mir::CatchOp>(ctx, f)
                .into_iter()
                .next()?;
            let block = catch.get_operation().deref(ctx).get_parent_block()?;
            let exit = block.deref(ctx).get_terminator(ctx)?;
            Operation::get_op::<ReturnOp>(exit, ctx)?;
            let n = f.get_entry_block(ctx).deref(ctx).get_argument(0);
            Operation::replace_operand(exit, ctx, 0, n);
            Some(())
        },
    },
    Change {
        name: "callee drops mark before throwing",
        text: programs::AFTER_EFFECT,
        rejection: Rejection::Different,
        apply: |lowered, caller| {
            let calls = operations::<CallOp>(&lowered.ctx, caller);
            let fail = lowered.resolve(calls.get(1)?)?;
            let ctx = &mut lowered.ctx;
            (!operations::<RaiseOp>(ctx, &fail).is_empty()).then_some(())?;
            erase::<CallOp>(ctx, &fail)
        },
    },
    Change {
        name: "operands of the same type",
        text: "export function f(a: boolean, b: boolean) { return { left: a, right: b }; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation());
            Some(())
        },
    },
    Change {
        name: "declaration order in place of insertion order",
        text: "export function f(a: boolean, b: boolean) { return { right: b, left: a }; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            operations::<AllocOp>(ctx, f)[0]
                .set_attr_perry_field_order(ctx, FieldOrder(vec![0, 1]));
            Some(())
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
            Some(())
        },
    },
    Change {
        name: "property of the same type",
        text: "export function f(a: boolean, b: boolean) { return { left: a, right: b }.left; }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            operations::<FieldGetOp>(ctx, f)[0]
                .set_attr_perry_get_field(ctx, StringAttr::new("right".into()));
            Some(())
        },
    },
    Change {
        name: "function with the name of a specialization",
        text: "function f(x: boolean) { return x; }
        function f_instance_1(x: boolean) { return !x; }
        export function run(x: boolean) { const other = f_instance_1(x); return f(x); }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let calls = operations::<CallOp>(ctx, f);
            redirect(ctx, &calls[1], &calls[0])?;
            Some(())
        },
    },
    Change {
        name: "arguments of the same type",
        text: "function g(x: number, y: number) { return x - y; }
        export function f(a: number, b: number) { return g(a, b); }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            swap_operands(ctx, operations::<CallOp>(ctx, f)[0].get_operation());
            Some(())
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
            swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation());
            Some(())
        },
    },
    Change {
        name: "property that holds another function",
        text: "function twice(n: number): number { return n * 2; }
        function half(n: number): number { return n / 2; }
        function make(n: number) { return { f: twice, g: half, x: n }; }
        export function f(n: number): number {
            const r = make(n);
            const f = r.f;
            const g = r.g;
            return f(r.x) - g(n);
        }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let reads = operations::<FieldGetOp>(ctx, f);
            let [f_read, g_read] = [reads[0], reads[1]];
            let half = g_read.get_result(ctx).get_type(ctx);
            f_read.set_attr_perry_get_field(ctx, StringAttr::new("g".into()));
            f_read.get_result(ctx).set_type(ctx, half);
            let calls = operations::<CallOp>(ctx, f);
            redirect(ctx, &calls[1], &calls[2])?;
            Some(())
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
                return None;
            };
            let other = q.get_operation().deref(ctx).get_operand(0);
            Operation::replace_operand(p.get_operation(), ctx, 0, other);
            Some(())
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
            Some(())
        },
    },
    Change {
        name: "exported parameters in another order",
        text: "export function f(a: boolean, b: boolean) { return { left: a, right: b }; }",
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation());
            let mut params = Parameters::of(ctx, f)?;
            params.0.swap(0, 1);
            params.attach(ctx, f);
            Some(())
        },
    },
    Change {
        name: "export without an unread parameter",
        text: "export function f(a: boolean, unread: boolean) { return a; }",
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            BasicBlock::pop_argument(f.get_entry_block(ctx), ctx);
            redeclare(ctx, f);
            let mut params = Parameters::of(ctx, f)?;
            params.0.pop();
            params.attach(ctx, f);
            Some(())
        },
    },
    Change {
        name: "export without its name",
        text: "export function f(a: boolean) { return a; }",
        rejection: Rejection::NotExported,
        apply: |Lowered { ctx, .. }, f| {
            let exports = Identifier::try_from("perry_exports").ok()?;
            let removed = (f.get_operation().deref_mut(ctx).attributes.0).remove(&exports);
            assert!(removed.is_some());
            Some(())
        },
    },
    Change {
        name: "export without its declaration",
        text: "export function f(a: boolean) { return a; }",
        rejection: Rejection::NotExported,
        apply: |Lowered { ctx, .. }, f| {
            let key = Identifier::try_from("perry_instance").ok()?;
            assert!(
                f.get_operation()
                    .deref_mut(ctx)
                    .attributes
                    .0
                    .remove(&key)
                    .is_some()
            );
            Some(())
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
            let [unsupported, wrong]: [_; 2] = internal.try_into().ok()?;
            let ctx = &mut lowered.ctx;
            leave_pending(ctx, &unsupported)?;
            swap_operands(ctx, operations::<BinaryOp>(ctx, &wrong)[0].get_operation());
            Some(())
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
            erase::<TruthyOp>(ctx, f)?;
            let argument = f.get_entry_block(ctx).deref(ctx).get_argument(0);
            argument.set_type(ctx, ty);
            redeclare(ctx, f);
            Some(())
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
            Some(())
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
            erase::<RethrowOp>(ctx, f)?;
            erase::<RaiseOp>(ctx, f)?;
            Some(())
        },
    },
    Change {
        name: "pending exception without a throw",
        text: "export function f(n: number): number { return n; }",
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| leave_pending(ctx, f),
    },
    Change {
        name: "property write that leaves the insertion order unchanged",
        text: "export function f(a: boolean, n: number): number {
            const o: { x?: number, y: number } = { x: 1, y: n };
            o.x = a ? n : undefined;
            return o.y;
        }",
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            let write = operations::<FieldSetOp>(ctx, f)[0];
            assert!(write.updates_order(ctx));
            write.set_attr_perry_private_field(ctx, UnitAttr::new());
            Some(())
        },
    },
];

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn changes_are_rejected() -> Result<(), String> {
    let mut validator = Validator::start();
    let mut survivors = Vec::new();
    for change in CHANGES.iter().chain(cells::CHANGES) {
        let Change { name, text, .. } = change;
        let mut compilation = compile("fixture.ts", text);
        let before = compilation.report(&mut validator);
        let validates = before
            .outcomes
            .iter()
            .all(|o| matches!(o, Judgment::Proven(..) | Judgment::NotCompiled));
        assert!(validates && before.linked, "{name}\n{before:?}");
        let lowered = &mut compilation.lowered;
        let exported = (lowered.functions())
            .find(|f| perry_mir::is_exported(&lowered.ctx, f))
            .ok_or_else(|| format!("missing export for {name}"))?;
        (change.apply)(lowered, &exported).ok_or_else(|| format!("cannot apply {name}"))?;
        verify_operation(lowered.module.get_operation(), &lowered.ctx)
            .map_err(|_| format!("Pliron rejects {name}"))?;
        let after = compilation.report(&mut validator);
        if after.linked
            || !after
                .outcomes
                .iter()
                .any(|outcome| change.rejection.matches(outcome))
        {
            survivors.push((name, after));
        }
    }
    validator.finish();
    assert!(survivors.is_empty(), "{survivors:#?}");
    Ok(())
}
