//! Stack scheduling: single-use values evaluated in place at their user (tree folding).
use super::function::FunctionEmitter;
use crate::{
    attrs::Effect,
    control::{BrOp, CondBrOp},
    ops::{NumOp, SelectOp},
};
use pliron::{
    basic_block::BasicBlock,
    builtin::ops::ConstantOp,
    context::{Context, Ptr},
    linked_list::ContainsLinkedList,
    operation::Operation,
};
use std::collections::HashMap;

/// Constants are rematerialized at every use: `i32.const 0` is as short as a `local.get`.
pub(super) fn is_constant(ctx: &Context, op: Ptr<Operation>) -> bool {
    Operation::get_op::<ConstantOp>(op, ctx).is_some()
}

/// Whether evaluating `op` later than its position is unobservable: no effects, no traps,
/// no memory reads.
pub(super) fn movable(ctx: &Context, op: Ptr<Operation>) -> bool {
    is_constant(ctx, op)
        || Operation::get_op::<SelectOp>(op, ctx).is_some()
        || Operation::get_op::<NumOp>(op, ctx)
            .is_some_and(|num| num.opcode(ctx).effect() == Effect::Pure)
}

impl FunctionEmitter<'_> {
    /// Decide which single-use values are evaluated in place at their user.
    pub(super) fn schedule(&mut self, block: Ptr<BasicBlock>) {
        let ctx = self.ctx;
        let mut roots = HashMap::new();
        let mut effects = Vec::new();
        for user in block.deref(ctx).iter(ctx) {
            // Branch arguments run only on the selected edge.
            let first_edge = if Operation::is_op::<CondBrOp>(user, ctx) {
                1
            } else if Operation::is_op::<BrOp>(user, ctx) {
                0
            } else {
                usize::MAX
            };
            let op = user.deref(ctx);
            let mut anchored = !movable(ctx, user);
            let mut cursor = op.get_num_operands();
            while cursor > 0 {
                cursor -= 1;
                let Some(def) = op.get_operand(cursor).defining_op() else {
                    continue;
                };
                let Some(&effectful) = roots.get(&def) else {
                    continue;
                };
                let tree = def.deref(ctx);
                let Some(offset) = (cursor + 1).checked_sub(tree.get_num_results()) else {
                    continue;
                };
                if !tree
                    .results()
                    .enumerate()
                    .all(|(j, v)| op.get_operand(offset + j) == v && v.num_uses(ctx) == 1)
                {
                    continue;
                }
                if effectful {
                    // The operands fold right to left, so their effects must form a suffix.
                    if cursor >= first_edge || effects.last() != Some(&def) {
                        continue;
                    }
                    effects.pop();
                    anchored = true;
                }
                self.folded.insert(def, user);
                cursor = offset;
            }
            if op.get_num_results() > 0 && !is_constant(ctx, user) {
                roots.insert(user, anchored);
            }
            if anchored {
                effects.push(user);
            }
        }
    }

    /// Whether `op` is evaluated in place at its user on the operand stack.
    pub(super) fn in_place(&self, op: Ptr<Operation>) -> bool {
        self.folded.contains_key(&op) || is_constant(self.ctx, op)
    }
}
