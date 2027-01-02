use super::super::loops as programs;
use super::*;
use pliron::builtin::ops::ConstantOp;

fn head_cell(ctx: &Context, f: &FuncOp) -> Option<AllocOp> {
    operations::<AllocOp>(ctx, f)
        .into_iter()
        .find(|alloc| alloc.get_attr_perry_capture_cell(ctx).is_some())
}

// Keep the per-iteration initialization, but let every environment retain
// the same cell. The first closure will see the last iteration's write.
fn share_cell(Lowered { ctx, .. }: &mut Lowered, f: &FuncOp) -> Option<()> {
    let cell = head_cell(ctx, f)?;
    let allocation = cell.get_operation();
    let value = allocation.deref(ctx).get_operand(0);
    let header = value.defining_block()?;
    let index = value.try_find_index(ctx).ok()?;
    let (entry, initial) = operations::<BrOp>(ctx, f).into_iter().find_map(|br| {
        let op = br.get_operation();
        let edge = op.deref(ctx);
        let initial = edge.operands().nth(index)?;
        (edge.get_successor(0) == header
            && Operation::is_op::<ConstantOp>(initial.defining_op()?, ctx))
        .then_some((op, initial))
    })?;
    let write = FieldSetOp::private(ctx, cell.get_result(ctx), "v".into(), value);
    write.get_operation().insert_after(ctx, allocation);
    allocation.unlink(ctx);
    Operation::replace_operand(allocation, ctx, 0, initial);
    allocation.insert_before(ctx, entry);
    Some(())
}

pub(super) const CHANGES: &[Change] = &[
    Change {
        name: "include the exclusive loop bound",
        text: programs::WHILE,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let comparison = operations::<CompareOp>(ctx, f).into_iter().find(|op| {
                op.get_attr_perry_compare_kind(ctx).as_deref() == Some(&CompareKind::Lt)
            })?;
            comparison.set_attr_perry_compare_kind(ctx, CompareKind::Le);
            Some(())
        },
    },
    Change {
        name: "pass the stale counter on the backedge",
        text: programs::WHILE,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let increment = operations::<BinaryOp>(ctx, f).into_iter().next()?;
            let old = increment.get_operation().deref(ctx).get_operand(0);
            let header = old.defining_block()?;
            let index = old.try_find_index(ctx).ok()?;
            let backedge = operations::<BrOp>(ctx, f)
                .into_iter()
                .map(|br| br.get_operation())
                .find(|&br| {
                    br.deref(ctx).get_successor(0) == header
                        && br.deref(ctx).get_operand(index) == increment.get_result(ctx)
                })?;
            Operation::replace_operand(backedge, ctx, index, old);
            Some(())
        },
    },
    Change {
        name: "reuse the first head cell on every iteration",
        text: programs::FRESH,
        rejection: Rejection::Different,
        apply: share_cell,
    },
    Change {
        name: "increment the head without copying back the body assignment",
        text: programs::FRESH,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let cell = head_cell(ctx, f)?;
            let initial = cell.get_operation().deref(ctx).get_operand(0);
            let header = initial.defining_block()?;
            let index = initial.try_find_index(ctx).ok()?;
            let branches = operations::<BrOp>(ctx, f);
            let update = operations::<BinaryOp>(ctx, f).into_iter().find(|binary| {
                branches.iter().any(|br| {
                    let edge = br.get_operation().deref(ctx);
                    edge.get_successor(0) == header
                        && edge.get_operand(index) == binary.get_result(ctx)
                })
            })?;
            Operation::replace_operand(update.get_operation(), ctx, 0, initial);
            Some(())
        },
    },
    Change {
        name: "drop the write before a loop exit",
        text: programs::FOR,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| erase::<StoreOp>(ctx, f),
    },
];
