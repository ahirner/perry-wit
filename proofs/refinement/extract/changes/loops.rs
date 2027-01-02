//! Live changes to loop conditions, to what a loop carries, and to the cells of its iterations.
use super::super::loops::{FRESH, SHARED};
use super::*;

const SUM: &str = "export function f(n: number): number {
    let s = 0;
    for (let i = 0; i < n; i++) { s = s + i; }
    return s;
}";

fn compare_with(ctx: &Context, f: &FuncOp, kind: CompareKind) -> Option<()> {
    let condition = operations::<CompareOp>(ctx, f).into_iter().next()?;
    (*condition.get_attr_perry_compare_kind(ctx)? == CompareKind::Lt).then_some(())?;
    condition.set_attr_perry_compare_kind(ctx, kind);
    Some(())
}

/// The jump that starts the next iteration.
fn back_edge(ctx: &Context, f: &FuncOp) -> Option<(Ptr<BasicBlock>, Ptr<Operation>)> {
    let condition = operations::<CompareOp>(ctx, f).first()?.get_operation();
    let header = condition.deref(ctx).get_parent_block()?;
    let jumps = operations::<BrOp>(ctx, f)
        .into_iter()
        .map(|jump| jump.get_operation());
    let mut entering = jumps.filter(|jump| jump.deref(ctx).get_successor(0) == header);
    entering.find_map(|jump| {
        let update = jump.deref(ctx).get_operand(0).defining_op()?;
        Operation::is_op::<BinaryOp>(update, ctx).then_some((header, jump))
    })
}

/// Allocate the cell of the loop variable once, before the loop, and write it in each iteration.
fn reuse_cell(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) -> Option<()> {
    let cell = operations::<AllocOp>(ctx, f).into_iter().find(|alloc| {
        let initial = alloc.get_operation().deref(ctx).operands().next();
        initial.is_some_and(|value| value.defining_op().is_none())
    })?;
    let (allocation, reference) = (cell.get_operation(), cell.get_result(ctx));
    let value = allocation.deref(ctx).get_operand(0);
    let write = FieldSetOp::private(ctx, reference, "v".into(), value).get_operation();
    write.insert_before(ctx, allocation);
    allocation.unlink(ctx);
    let entry = f.get_entry_block(ctx);
    let n = entry.deref(ctx).get_argument(0);
    Operation::replace_operand(allocation, ctx, 0, n);
    allocation.insert_at_front(entry, ctx);
    Some(())
}

/// Let the closure capture a new cell with the current value of the variable.
fn copy_cell(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) -> Option<()> {
    let allocations = operations::<AllocOp>(ctx, f);
    let (cell, environment) = (allocations[0], allocations[1].get_operation());
    let layout = perry_mir::typed::<RecordType>(ctx, cell.get_result(ctx).get_type(ctx))?;
    let read = FieldGetOp::new(ctx, cell.get_result(ctx), "v".into()).ok()?;
    let copy = AllocOp::capture_cell(ctx, layout, vec![read.get_result(ctx)]);
    Local::of(ctx, &cell)?.attach(ctx, &copy);
    read.get_operation().insert_before(ctx, environment);
    copy.get_operation().insert_before(ctx, environment);
    Operation::replace_operand(environment, ctx, 0, copy.get_result(ctx));
    Some(())
}

pub(super) const CHANGES: &[Change] = &[
    Change {
        name: "loop that runs once more",
        text: SUM,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| compare_with(ctx, f, CompareKind::Le),
    },
    Change {
        name: "inverted loop condition",
        text: SUM,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| compare_with(ctx, f, CompareKind::Ge),
    },
    Change {
        name: "loop variable without its update",
        text: SUM,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let (header, jump) = back_edge(ctx, f)?;
            let stale = header.deref(ctx).get_argument(0);
            Operation::replace_operand(jump, ctx, 0, stale);
            Some(())
        },
    },
    Change {
        name: "sum of the previous iteration",
        text: SUM,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let (header, jump) = back_edge(ctx, f)?;
            let stale = header.deref(ctx).get_argument(1);
            Operation::replace_operand(jump, ctx, 1, stale);
            Some(())
        },
    },
    Change {
        name: "one cell for all iterations",
        text: FRESH.1,
        rejection: Rejection::Different,
        apply: reuse_cell,
    },
    Change {
        name: "new cell for a variable that the iterations share",
        text: SHARED.1,
        rejection: Rejection::Different,
        apply: copy_cell,
    },
    Change {
        name: "captured write that the next iteration misses",
        text: FRESH.1,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let (header, _) = back_edge(ctx, f)?;
            let stale = header.deref(ctx).get_argument(0);
            let jumps = operations::<BrOp>(ctx, f)
                .into_iter()
                .map(|jump| jump.get_operation());
            let keeps = jumps.filter(|jump| {
                let first = jump.deref(ctx).operands().next();
                let read = first.and_then(|value| value.defining_op());
                read.is_some_and(|op| Operation::is_op::<FieldGetOp>(op, ctx))
            });
            Operation::replace_operand(keeps.last()?, ctx, 0, stale);
            Some(())
        },
    },
    Change {
        name: "call in a loop that never happens",
        text: "let seen = 0;
        function mark(n: number): void { seen = seen + n; }
        export function f(n: number): number {
            for (let i = 0; i < n; i++) { mark(i); }
            return n;
        }",
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| erase::<CallOp>(ctx, f),
    },
];
