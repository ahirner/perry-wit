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

/// Call the function that another call reaches.
fn redirect(ctx: &Context, call: &CallOp, other: &CallOp) {
    let callee = other.get_attr_perry_callee(ctx).unwrap().clone();
    call.set_attr_perry_callee(ctx, callee);
    Instance::of(ctx, other).unwrap().attach(ctx, call);
}

/// Give the closure a new cell that holds the first argument.
fn capture_initial_value(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) {
    let allocations = operations::<AllocOp>(ctx, f);
    let (cell, environment) = (allocations[0], allocations[1].get_operation());
    let layout = perry_mir::typed::<RecordType>(ctx, cell.get_result(ctx).get_type(ctx)).unwrap();
    let initial = entry(ctx, f).deref(ctx).get_argument(0);
    let snapshot = AllocOp::capture_cell(ctx, layout, vec![initial]);
    Local::of(ctx, &cell).unwrap().attach(ctx, &snapshot);
    snapshot.get_operation().insert_before(ctx, environment);
    Operation::replace_operand(environment, ctx, 0, snapshot.get_result(ctx));
}

/// Store the arguments in the cells before their declarations.
fn fill_reserved_cells(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) {
    for (i, cell) in operations::<AllocOp>(ctx, f)[..2].iter().enumerate() {
        let value = entry(ctx, f).deref(ctx).get_argument(i);
        Operation::replace_operand(cell.get_operation(), ctx, 1, value);
    }
}

/// Return whether both or none of the two cells hold the first argument at an operation.
fn compare_cells(ctx: &mut Context, f: &FuncOp, at: Ptr<Operation>) {
    let cells = [0, 1].map(|cell| operations::<AllocOp>(ctx, f)[cell].get_result(ctx));
    let first = entry(ctx, f).deref(ctx).get_argument(0);
    let [p, q] = cells.map(|cell| {
        let read = FieldGetOp::new(ctx, cell, "v".into()).unwrap();
        read.get_operation().insert_before(ctx, at);
        let held = CompareOp::new(ctx, CompareKind::Eq, read.get_result(ctx), first);
        held.get_operation().insert_before(ctx, at);
        held.get_result(ctx)
    });
    let same = CompareOp::new(ctx, CompareKind::Eq, p, q);
    same.get_operation().insert_before(ctx, at);
    let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
    Operation::replace_operand(exit, ctx, 0, same.get_result(ctx));
}

fn compare_reserved_cells(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) {
    let declaration = operations::<FieldSetOp>(ctx, f)[0].get_operation();
    compare_cells(ctx, f, declaration);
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

/// No code calls the closure.
const UNUSED: &str = "export function f(n: number): number {
    let t = n;
    const unused = (): number => t;
    t = t + 1;
    return t;
}";

const EARLY: &str = "export function f(a: boolean, n: number): number {
    const read = (): number => t;
    if (a) return read();
    let t = n;
    return read();
}";

const ALIAS: &str = "export function f(n: number, ok: boolean): number {
    let t = n;
    const read = (): number => t;
    const alias = read;
    t = t + 1;
    if (ok) return alias();
    return t;
}";

/// Two cells that are uninitialized until the declarations. No code calls the closures.
const RESERVED: &str = "export function f(a: number, b: number): boolean {
    const g = (): number => p;
    const h = (): number => q;
    let p = a;
    let q = b;
    return true;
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
        function f_instance_1(x: boolean) { return !x; }
        export function run(x: boolean) { const other = f_instance_1(x); return f(x); }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let calls = operations::<CallOp>(ctx, f);
            redirect(ctx, &calls[1], &calls[0]);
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
            let [f_read, g_read] = [0, 1].map(|read| operations::<FieldGetOp>(ctx, f)[read]);
            let half = g_read.get_result(ctx).get_type(ctx);
            f_read.set_attr_perry_get_field(ctx, StringAttr::new("g".into()));
            f_read.get_result(ctx).set_type(ctx, half);
            let calls = operations::<CallOp>(ctx, f);
            redirect(ctx, &calls[1], &calls[2]);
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
        apply: |Lowered { ctx, .. }, f| {
            swap_operands(ctx, operations::<AllocOp>(ctx, f)[0].get_operation());
            let mut params = Parameters::of(ctx, f).unwrap();
            params.0.swap(0, 1);
            params.attach(ctx, f);
        },
    },
    Change {
        name: "export without an unread parameter",
        text: "export function f(a: boolean, unread: boolean) { return a; }",
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            BasicBlock::pop_argument(entry(ctx, f), ctx);
            redeclare(ctx, f);
            let mut params = Parameters::of(ctx, f).unwrap();
            params.0.pop();
            params.attach(ctx, f);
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
        apply: |Lowered { ctx, .. }, f| {
            let key = Identifier::try_from("perry_instance").unwrap();
            assert!(
                f.get_operation()
                    .deref_mut(ctx)
                    .attributes
                    .0
                    .remove(&key)
                    .is_some()
            );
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
    Change {
        name: "declaration that leaves the variable uninitialized",
        text: EARLY,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let ready = operations::<FieldSetOp>(ctx, f).pop().unwrap();
            Operation::erase(ready.get_operation(), ctx);
        },
    },
    Change {
        name: "access without a check for initialization",
        text: EARLY,
        rejection: Rejection::Different,
        apply: |lowered, _| {
            let read = closure(lowered);
            let ctx = &mut lowered.ctx;
            let check = operations::<CondBrOp>(ctx, &read)[0].get_operation();
            let initialized = check.deref(ctx).get_successor(1);
            let proceed = BrOp::new(ctx, initialized, Vec::new()).get_operation();
            proceed.insert_before(ctx, check);
            Operation::erase(check, ctx);
        },
    },
    Change {
        name: "initial value of a variable that changes",
        text: UNUSED,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let initial = entry(ctx, f).deref(ctx).get_argument(0);
            let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
            Operation::replace_operand(exit, ctx, 0, initial);
        },
    },
    Change {
        name: "initial value that is never computed",
        text: "let ticks = 0;
        function tick(): number { ticks = ticks + 1; return ticks; }
        export function f(n: number): number {
            let t = tick();
            const unused = (): number => t;
            t = n;
            return t;
        }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let other = entry(ctx, f).deref(ctx).get_argument(0);
            let captured = operations::<AllocOp>(ctx, f)[0].get_operation();
            Operation::replace_operand(captured, ctx, 0, other);
            erase::<CallOp>(ctx, f);
        },
    },
    Change {
        name: "closure that captures the initial value of a variable",
        text: "export function f(n: number): number {
            let t = n;
            const read = (): number => t;
            t = t + 1;
            return read();
        }",
        rejection: Rejection::Different,
        apply: capture_initial_value,
    },
    Change {
        name: "alias of a closure that captures the initial value",
        text: ALIAS,
        rejection: Rejection::Different,
        apply: capture_initial_value,
    },
    Change {
        name: "inverted check for initialization",
        text: EARLY,
        rejection: Rejection::Different,
        apply: |lowered, _| {
            let (ctx, read) = (&lowered.ctx, closure(lowered));
            let ready = operations::<FieldGetOp>(ctx, &read)[1].get_result(ctx);
            let check = operations::<CondBrOp>(ctx, &read)[0].get_operation();
            Operation::replace_operand(check, ctx, 0, ready);
        },
    },
    Change {
        name: "reads of cells before their declarations",
        text: RESERVED,
        rejection: Rejection::Unsupported,
        apply: compare_reserved_cells,
    },
    Change {
        name: "reads of different values in uninitialized cells",
        text: RESERVED,
        rejection: Rejection::Unsupported,
        apply: |lowered, f| {
            fill_reserved_cells(lowered, f);
            compare_reserved_cells(lowered, f);
        },
    },
    Change {
        name: "values in uninitialized cells",
        text: RESERVED,
        rejection: Rejection::Unsupported,
        apply: fill_reserved_cells,
    },
    Change {
        name: "declarations that initialize cells without a value",
        text: RESERVED,
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            for declaration in operations::<FieldSetOp>(ctx, f) {
                if *declaration.get_attr_perry_set_field(ctx).unwrap() == "v".into() {
                    Operation::erase(declaration.get_operation(), ctx);
                }
            }
            let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
            compare_cells(ctx, f, exit);
        },
    },
    Change {
        name: "check for initialization of a cell without one",
        text: "export function f(n: number): boolean {
            let t = n;
            const read = (): number => t;
            t = t + 1;
            read();
            return false;
        }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let cell = operations::<AllocOp>(ctx, f)[0].get_result(ctx);
            let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
            let undefined = perry_mir::void_type(ctx);
            let ready = FieldGetOp::with_type(ctx, cell, "ready".into(), undefined).unwrap();
            ready.get_operation().insert_before(ctx, exit);
            let absent = IsAbsentOp::new(ctx, Absence::Undefined, ready.get_result(ctx));
            absent.get_operation().insert_before(ctx, exit);
            Operation::replace_operand(exit, ctx, 0, absent.get_result(ctx));
        },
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
        let before = compilation.report(&mut validator);
        let validates = before
            .outcomes
            .iter()
            .all(|o| matches!(o, Judgment::Proven(..) | Judgment::NotCompiled));
        assert!(validates && before.linked, "{name}\n{before:?}");
        let lowered = &mut compilation.lowered;
        let exported = (lowered.functions())
            .find(|f| perry_mir::is_exported(&lowered.ctx, f))
            .unwrap();
        (change.apply)(lowered, &exported);
        verify_operation(lowered.module.get_operation(), &lowered.ctx)
            .unwrap_or_else(|_| panic!("Pliron rejects {name}"));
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
}

/// A target can keep the cells that only its own function accesses.
#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn private_cells_have_no_effect() {
    let mut validator = Validator::start();
    for (text, calls) in [
        (UNUSED, "unused();"),
        (
            "export function f(n: number): number {
                let p = n;
                let q = n * 2;
                const g = (): number => p;
                const h = (): number => q;
                p = p + 1;
                q = q + p;
                return p - q;
            }",
            "g(); h();",
        ),
        (
            "export function f(a: boolean, n: number): number {
                let t = n;
                const unused = (): number => t;
                if (a) t = t + 1;
                return t;
            }",
            "unused();",
        ),
    ] {
        let mut c = compile("fixture.ts", text);
        assert!(c.report(&mut validator).linked, "{text}");
        assert!(stored(&c).is_empty());
        let called = text.replace("return", &format!("{calls} return"));
        c.lowered = compile("fixture.ts", &called).lowered;
        assert!(!c.report(&mut validator).linked, "{text}");
        let f = (c.lowered.functions())
            .find(|f| perry_mir::is_exported(&c.lowered.ctx, f))
            .unwrap();
        for call in operations::<CallOp>(&c.lowered.ctx, &f) {
            Operation::erase(call.get_operation(), &mut c.lowered.ctx);
        }
        assert!(!stored(&c).is_empty());
        let report = c.report(&mut validator);
        assert!(report.linked, "{text}\n{report:?}");
    }
    validator.finish();
}

fn stored(c: &Compilation) -> Vec<FieldSetOp> {
    let ctx = &c.lowered.ctx;
    (c.lowered.functions())
        .filter(|f| perry_mir::is_exported(ctx, f))
        .flat_map(|f| operations(ctx, &f))
        .collect()
}

#[test]
fn function_identity_survives_until_preparation() {
    use perry_mir::{StaticFunctionOp, StaticFunctionType};

    let mut lowered = compile(
        "reference.ts",
        "function twice(n: number) { return n * 2; }
        function pick() { return twice; }
        function invoke(f, n: number) { return f(n); }
        export function run(n: number) { return invoke(pick(), n); }",
    )
    .lowered;
    let ctx = &lowered.ctx;
    let code = |v: pliron::value::Value| {
        Some(
            perry_mir::typed::<StaticFunctionType>(ctx, v.get_type(ctx))?
                .deref(ctx)
                .function(),
        )
    };
    let returned = lowered
        .functions()
        .flat_map(|f| operations::<ReturnOp>(ctx, &f))
        .find_map(|ret| {
            let value = ret.get_operation().deref(ctx).operands().next()?;
            Operation::get_op::<StaticFunctionOp>(value.defining_op()?, ctx)?;
            code(value)
        })
        .expect("return a reference to twice");
    let calls = || {
        lowered
            .functions()
            .flat_map(|f| operations::<CallOp>(ctx, &f))
    };
    assert!(calls().any(|op| {
        op.get_operation()
            .deref(ctx)
            .results()
            .any(|v| code(v) == Some(returned))
    }));
    assert!(calls().any(|op| {
        op.get_operation()
            .deref(ctx)
            .operands()
            .any(|v| code(v) == Some(returned))
    }));
    assert!(lowered.functions().any(|f| {
        f.get_entry_block(ctx)
            .deref(ctx)
            .arguments()
            .any(|v| code(v) == Some(returned))
    }));

    let root = lowered.module.get_operation();
    perry_mir::canonicalize(root, &mut lowered.ctx).unwrap();
    let ctx = &lowered.ctx;
    verify_operation(root, ctx).unwrap();
    for f in lowered.functions() {
        let values = perry_mir::function_values(ctx, &f);
        let types = values
            .into_iter()
            .map(|v| v.get_type(ctx))
            .chain(f.get_type(ctx).deref(ctx).res_types());
        assert!(!perry_mir::nested_types(ctx, types).any(|ty| StaticFunctionType::is(ctx, ty)));
    }
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn named_initializer_cannot_shadow_an_export() -> Result<(), &'static str> {
    let mut validator = Validator::start();
    let mut c = compile(
        "module.ts",
        "let g = 1; export function run(x: number): number { return x + g; }",
    );
    let before = c.report(&mut validator);
    assert!(before.linked);
    let init = c.lowered.initializer().ok_or("missing initializer")?;
    perry_mir::add_export(&mut c.lowered.ctx, &init, "run");
    verify_operation(c.lowered.module.get_operation(), &c.lowered.ctx)
        .map_err(|_| "Pliron rejected the duplicate export")?;
    let after = c.report(&mut validator);
    validator.finish();
    assert!(!after.linked, "{after:?}");
    assert_eq!(before.outcomes, after.outcomes);
    Ok(())
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn initializer_cannot_justify_a_wrong_call() -> Result<(), &'static str> {
    use perry_mir::{StaticFunctionOp, StaticFunctionType};

    let mut validator = Validator::start();
    let mut c = compile(
        "module.ts",
        "function twice(n: number): number { return n * 2; }
        function half(n: number): number { return n / 2; }
        const g = twice;
        export function run(n: number): number { return g(n) - half(n); }",
    );
    let mut original = c.targets();
    let before = validator.validate(&c.sources, &original);
    assert!(before.linked);
    let lowered = &c.lowered;
    let ctx = &lowered.ctx;
    let run = lowered
        .functions()
        .find(|f| !perry_mir::export_names(ctx, f).is_empty())
        .ok_or("missing export")?;
    let calls = operations::<CallOp>(ctx, &run);
    let [first, second] = calls.as_slice() else {
        return Err("expected two calls");
    };
    let half = Instance::of(ctx, second).ok_or("missing instance")?;
    redirect(ctx, first, second);
    let root = lowered.module.get_operation();
    verify_operation(root, ctx).map_err(|_| "Pliron rejected the redirected call")?;
    assert!(!c.report(&mut validator).linked);

    let init = c.lowered.initializer().ok_or("missing initializer")?;
    let ctx = &mut c.lowered.ctx;
    let refs = operations::<StaticFunctionOp>(ctx, &init);
    let [reference] = refs.as_slice() else {
        return Err("expected one initializer reference");
    };
    let wrong = StaticFunctionType::get(ctx, half.function);
    reference.get_result(ctx).set_type(ctx, wrong.into());
    verify_operation(root, ctx).map_err(|_| "Pliron rejected the changed initializer")?;
    let both = c.targets();
    let after = validator.validate(&c.sources, &both);
    assert!(!after.linked, "{after:?}");
    assert!(
        after
            .outcomes
            .iter()
            .any(|o| matches!(o, Judgment::Different(_)))
    );

    // Isolate the initializer check while keeping every original body.
    original.constants = both.constants;
    let initializer_only = validator.validate(&c.sources, &original);
    validator.finish();
    assert!(!initializer_only.linked, "{initializer_only:?}");
    assert_eq!(before.outcomes, initializer_only.outcomes);
    Ok(())
}

/// Pliron ties the type of a load to its cell, so only the contract can name another layout.
#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn indirect_reader_rejects_the_wrong_capture_layout() {
    use data::{Kind, Operator};
    let mut validator = Validator::start();
    let mut c = compile("indirect.ts", programs::INDIRECT);
    let mut targets = c.targets();
    let before = validator.validate(&c.sources, &targets);
    assert!(before.linked, "{before:?}");

    // One cell holds `read`, which captures the other cell.
    let indirect = (targets.functions.iter_mut())
        .find(|f| matches!(f.result.kind, Some(Kind::Function(_))))
        .unwrap();
    let holder = indirect.facts.inputs[0].kind;
    let load = (indirect.facts.answers.iter_mut())
        .find(|a| a.operator == Operator::Read && Some(a.kind) == indirect.result.kind)
        .unwrap();
    assert_eq!(load.captures, indirect.result.captures);
    assert!(matches!(load.captures[..], [Some(Kind::Record(_))]));
    assert_ne!(load.captures[0], holder);
    load.captures[0] = holder;
    let after = validator.validate(&c.sources, &targets);
    validator.finish();
    assert!(!after.linked, "{after:?}");
    assert_eq!(before.outcomes, after.outcomes);
}

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn module_contracts() {
    use data::{Kind, Linkage, MirOp, Operator};
    let mut validator = Validator::start();
    let mut c = compile(
        "module.ts",
        "function choose(x): number { return x ? 1 : 2; }
        export function run(a: boolean): number { return choose({ k: a }) + choose(3); }",
    );
    let targets = c.targets();
    let report = validator.validate(&c.sources, &targets);
    assert!(report.linked, "{report:?} {targets:?}");
    assert!(
        report
            .outcomes
            .iter()
            .any(|o| matches!(o, Judgment::Proven(data::Scope::Typed, _)))
    );
    let mut duplicate = c
        .targets()
        .functions
        .into_iter()
        .find(|f| f.linkage == Linkage::Export)
        .unwrap();
    duplicate.instance = usize::MAX;
    let mut ambiguous = c.targets();
    ambiguous.functions.push(duplicate);
    assert!(!validator.validate(&c.sources, &ambiguous).linked);

    let mut altered = c.targets();
    let caller = altered
        .functions
        .iter_mut()
        .find(|m| m.linkage == Linkage::Export)
        .unwrap();
    let mut calls = caller.body.iter_mut().filter_map(|op| match op {
        MirOp::Operate(_, Operator::Call(_), _, Some(id)) => Some(id),
        _ => None,
    });
    let (a, b) = (calls.next().unwrap(), calls.next().unwrap());
    assert_ne!(*a, *b);
    std::mem::swap(a, b);
    let swapped = validator.validate(&c.sources, &altered);
    assert!(!swapped.linked);
    assert_eq!(report.outcomes, swapped.outcomes);

    let mut c = compile(
        "capture.ts",
        "export function run(n: number) {
        const add = (x: number) => n + x; return add(2);
    }",
    );
    let targets = c.targets();
    let report = validator.validate(&c.sources, &targets);
    assert!(report.linked, "{report:?} {targets:?}");
    let mut reject = |targets: &TargetModule| {
        let after = validator.validate(&c.sources, targets);
        assert!(!after.linked, "{targets:?}");
        assert_eq!(report.outcomes, after.outcomes);
    };
    let mut targets = targets;
    let closure = targets
        .functions
        .iter()
        .position(|m| m.captures == 1)
        .unwrap();
    for position in 0..2 {
        let old = targets.functions[closure].facts.inputs[position]
            .kind
            .replace(Kind::Boolean);
        reject(&targets);
        targets.functions[closure].facts.inputs[position].kind = old;
    }
    let answer = targets
        .functions
        .iter_mut()
        .flat_map(|m| &mut m.facts.answers)
        .find(|a| matches!(a.operator, Operator::Call(_)))
        .unwrap();
    answer.kind = Kind::Boolean;
    reject(&targets);
    // Even agreeing declarations cannot override the value returned by the body.
    targets.functions[closure].result.kind = Some(Kind::Boolean);
    reject(&targets);

    let mut factory = compile(
        "factory.ts",
        "function adder(n: number) { return (x: number) => x + n; }
        export function run(n: number) { return adder(n)(1); }",
    );
    let mut targets = factory.targets();
    let before = validator.validate(&factory.sources, &targets);
    assert!(before.linked);
    let add = targets
        .functions
        .iter_mut()
        .find(|f| f.captures == 1)
        .unwrap();
    add.facts.inputs[0].kind = Some(Kind::Boolean);
    let after = validator.validate(&factory.sources, &targets);
    assert!(!after.linked);
    assert_eq!(before.outcomes, after.outcomes);
    validator.finish();
}
