//! Live changes to cell allocation, initialization and access.
use super::*;

fn closure(lowered: &Lowered) -> Option<FuncOp> {
    (lowered.functions()).find(|f| !perry_mir::is_exported(&lowered.ctx, f))
}

/// Give the closure a new cell that holds the first argument.
fn capture_initial_value(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) -> Option<()> {
    let allocations = operations::<AllocOp>(ctx, f);
    let (cell, environment) = (allocations[0], allocations[1].get_operation());
    let layout = perry_mir::typed::<RecordType>(ctx, cell.get_result(ctx).get_type(ctx))?;
    let initial = f.get_entry_block(ctx).deref(ctx).get_argument(0);
    let snapshot = AllocOp::capture_cell(ctx, layout, vec![initial]);
    Local::of(ctx, &cell)?.attach(ctx, &snapshot);
    snapshot.get_operation().insert_before(ctx, environment);
    Operation::replace_operand(environment, ctx, 0, snapshot.get_result(ctx));
    Some(())
}

/// Store the arguments in the cells before their declarations.
fn fill_reserved_cells(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) -> Option<()> {
    for (i, cell) in operations::<AllocOp>(ctx, f)[..2].iter().enumerate() {
        let value = f.get_entry_block(ctx).deref(ctx).get_argument(i);
        Operation::replace_operand(cell.get_operation(), ctx, 1, value);
    }
    Some(())
}

/// Return whether both or none of the two cells hold the first argument at an operation.
fn compare_cells(ctx: &mut Context, f: &FuncOp, at: Ptr<Operation>) -> Option<()> {
    let allocations = operations::<AllocOp>(ctx, f);
    let cells = [0, 1].map(|cell| allocations[cell].get_result(ctx));
    let first = f.get_entry_block(ctx).deref(ctx).get_argument(0);
    let [p, q] = cells.map(|cell| {
        let read = FieldGetOp::new(ctx, cell, "v".into()).ok()?;
        read.get_operation().insert_before(ctx, at);
        let held = CompareOp::new(ctx, CompareKind::Eq, read.get_result(ctx), first);
        held.get_operation().insert_before(ctx, at);
        Some(held.get_result(ctx))
    });
    let same = CompareOp::new(ctx, CompareKind::Eq, p?, q?);
    same.get_operation().insert_before(ctx, at);
    let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
    Operation::replace_operand(exit, ctx, 0, same.get_result(ctx));
    Some(())
}

fn compare_reserved_cells(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) -> Option<()> {
    let declaration = operations::<FieldSetOp>(ctx, f)[0].get_operation();
    compare_cells(ctx, f, declaration)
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

pub(super) const CHANGES: &[Change] = &[
    Change {
        name: "read of another captured cell",
        text: CELLS,
        rejection: Rejection::Different,
        apply: |lowered, _| {
            let (ctx, g) = (&lowered.ctx, closure(lowered)?);
            let writes = operations::<FieldSetOp>(ctx, &g);
            let other = writes[1].get_operation().deref(ctx).get_operand(0);
            let read = operations::<FieldGetOp>(ctx, &g).pop()?;
            Operation::replace_operand(read.get_operation(), ctx, 0, other);
            Some(())
        },
    },
    Change {
        name: "write to another captured cell",
        text: CELLS,
        rejection: Rejection::Different,
        apply: |lowered, _| {
            let (ctx, g) = (&lowered.ctx, closure(lowered)?);
            let writes = operations::<FieldSetOp>(ctx, &g);
            let other = writes[0].get_operation().deref(ctx).get_operand(0);
            Operation::replace_operand(writes[1].get_operation(), ctx, 0, other);
            Some(())
        },
    },
    Change {
        name: "declaration that leaves the variable uninitialized",
        text: EARLY,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let ready = operations::<FieldSetOp>(ctx, f).pop()?;
            Operation::erase(ready.get_operation(), ctx);
            Some(())
        },
    },
    Change {
        name: "access without a check for initialization",
        text: EARLY,
        rejection: Rejection::Different,
        apply: |lowered, _| {
            let read = closure(lowered)?;
            let ctx = &mut lowered.ctx;
            let check = operations::<CondBrOp>(ctx, &read)[0].get_operation();
            let initialized = check.deref(ctx).get_successor(1);
            let proceed = BrOp::new(ctx, initialized, Vec::new()).get_operation();
            proceed.insert_before(ctx, check);
            Operation::erase(check, ctx);
            Some(())
        },
    },
    Change {
        name: "initial value of a variable that changes",
        text: UNUSED,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let initial = f.get_entry_block(ctx).deref(ctx).get_argument(0);
            let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
            Operation::replace_operand(exit, ctx, 0, initial);
            Some(())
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
            let other = f.get_entry_block(ctx).deref(ctx).get_argument(0);
            let captured = operations::<AllocOp>(ctx, f)[0].get_operation();
            Operation::replace_operand(captured, ctx, 0, other);
            erase::<CallOp>(ctx, f)?;
            Some(())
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
            let (ctx, read) = (&lowered.ctx, closure(lowered)?);
            let ready = operations::<FieldGetOp>(ctx, &read)[1].get_result(ctx);
            let check = operations::<CondBrOp>(ctx, &read)[0].get_operation();
            Operation::replace_operand(check, ctx, 0, ready);
            Some(())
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
            fill_reserved_cells(lowered, f)?;
            compare_reserved_cells(lowered, f);
            Some(())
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
                if *declaration.get_attr_perry_set_field(ctx)? == "v".into() {
                    Operation::erase(declaration.get_operation(), ctx);
                }
            }
            let exit = operations::<ReturnOp>(ctx, f)[0].get_operation();
            compare_cells(ctx, f, exit)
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
            let ready = FieldGetOp::with_type(ctx, cell, "ready".into(), undefined).ok()?;
            ready.get_operation().insert_before(ctx, exit);
            let absent = IsAbsentOp::new(ctx, Absence::Undefined, ready.get_result(ctx));
            absent.get_operation().insert_before(ctx, exit);
            Operation::replace_operand(exit, ctx, 0, absent.get_result(ctx));
            Some(())
        },
    },
];

/// A target can keep the cells that only its own function accesses.
#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn private_cells_have_no_effect() -> Result<(), &'static str> {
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
            .ok_or("missing export")?;
        for call in operations::<CallOp>(&c.lowered.ctx, &f) {
            Operation::erase(call.get_operation(), &mut c.lowered.ctx);
        }
        assert!(!stored(&c).is_empty());
        let report = c.report(&mut validator);
        assert!(report.linked, "{text}\n{report:?}");
    }
    validator.finish();
    Ok(())
}

fn stored(c: &Compilation) -> Vec<FieldSetOp> {
    let ctx = &c.lowered.ctx;
    (c.lowered.functions())
        .filter(|f| perry_mir::is_exported(ctx, f))
        .flat_map(|f| operations(ctx, &f))
        .collect()
}
