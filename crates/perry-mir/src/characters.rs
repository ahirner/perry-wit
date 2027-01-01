//! Keep unobserved character strings in scalar SSA form through comparison and append.
use crate::{
    collections::{ConcatOp, ConcatReuseOp, StringConstOp, StringLenOp},
    intrinsics::{Intrinsic, IntrinsicOp},
    scalar::CompareOp,
};
use pliron::{
    analyses::relative_order::{BlockOrderAnalysis, OpOrderAnalysis},
    context::{Context, Ptr},
    irbuild::{
        inserter::Inserter,
        match_rewrite::{MatchRewrite, MatchRewriter},
        rewriter::Rewriter,
    },
    op::Op,
    operation::Operation,
    result::Result,
    value::{Use, Value},
};

#[derive(Clone, Copy)]
enum CompareOperand {
    Character,
    Literal(i32),
}

enum UserAction {
    Compare {
        kind: crate::attrs::CompareKind,
        lhs: CompareOperand,
        rhs: CompareOperand,
    },
    Length,
    Concat {
        prefix: Value,
        append: bool,
    },
}

/// Extract a single Unicode scalar or `-1` for the empty string. UTF-8 byte order agrees with
/// scalar order, and `-1` precedes `NUL`.
fn literal(ctx: &Context, value: Value) -> Option<i32> {
    let constant = Operation::get_op::<StringConstOp>(value.defining_op()?, ctx)?;
    let text = constant.get_attr_perry_string_value(ctx)?;
    let text: &str = text.as_ref();
    let mut chars = text.chars();
    let scalar = chars.next().map_or(-1, |c| c as i32);
    chars.next().is_none().then_some(scalar)
}

fn classify_user(ctx: &Context, op: Ptr<Operation>, character: Value) -> Option<UserAction> {
    let operation = op.deref(ctx);
    if let Some(compare) = Operation::get_op::<CompareOp>(op, ctx) {
        let operand = |value: Value| {
            if value == character {
                Some(CompareOperand::Character)
            } else {
                literal(ctx, value).map(CompareOperand::Literal)
            }
        };
        let lhs = operand(operation.get_operand(0))?;
        let rhs = operand(operation.get_operand(1))?;
        drop(operation);
        return Some(UserAction::Compare {
            kind: compare.kind(ctx),
            lhs,
            rhs,
        });
    }
    if Operation::get_op::<ConcatOp>(op, ctx).is_some()
        || Operation::get_op::<ConcatReuseOp>(op, ctx).is_some()
    {
        let prefix = operation.get_operand(0);
        let suffix = operation.get_operand(1);
        drop(operation);
        return (suffix == character && prefix != character).then(|| UserAction::Concat {
            prefix,
            append: Operation::get_op::<ConcatReuseOp>(op, ctx).is_some(),
        });
    }
    drop(operation);
    Operation::get_op::<StringLenOp>(op, ctx)
        .is_some()
        .then_some(UserAction::Length)
}

/// Materialized characters that escape, enter unknown calls or join other string values
/// retain their ordinary representation. The existing append pass supplies ownership proof.
#[derive(Default)]
pub(crate) struct ScalarizeCharacters {
    blocks: BlockOrderAnalysis,
    ops: OpOrderAnalysis,
}

impl ScalarizeCharacters {
    fn insert(&mut self, ctx: &Context, rewriter: &mut MatchRewriter, op: Ptr<Operation>) {
        rewriter.insert_operation(ctx, op);
        self.ops.invalidate_op(ctx, op);
    }

    fn lower_compare_operand(
        &mut self,
        ctx: &mut Context,
        rewriter: &mut MatchRewriter,
        scalar: Value,
        operand: CompareOperand,
    ) -> Value {
        match operand {
            CompareOperand::Character => scalar,
            CompareOperand::Literal(value) => {
                let constant = crate::constants::integer_constant(ctx, 32, value as u32 as u64)
                    .get_operation();
                self.insert(ctx, rewriter, constant);
                constant.deref(ctx).get_result(0)
            }
        }
    }

    fn matched_scalar_op(
        ctx: &Context,
        op: Ptr<Operation>,
    ) -> Option<(Intrinsic, Vec<Use<Value>>)> {
        let kind = match crate::intrinsics::intrinsic_of(ctx, op)? {
            Intrinsic::StringCharAt => Intrinsic::StringScalarAt,
            Intrinsic::StringCharAtIndex => Intrinsic::StringScalarAtIndex,
            _ => return None,
        };
        let character = op.deref(ctx).get_result(0);
        let users = character.uses(ctx);
        (!users.is_empty()
            && users
                .iter()
                .all(|usage| classify_user(ctx, usage.user_op(), character).is_some()))
        .then_some((kind, users))
    }
}

impl MatchRewrite for ScalarizeCharacters {
    fn r#match(&mut self, ctx: &Context, op: Ptr<Operation>) -> bool {
        Self::matched_scalar_op(ctx, op).is_some()
    }

    fn rewrite(
        &mut self,
        ctx: &mut Context,
        rewriter: &mut MatchRewriter,
        op: Ptr<Operation>,
    ) -> Result<()> {
        let Some((kind, mut users)) = Self::matched_scalar_op(ctx, op) else {
            return Ok(());
        };
        let character = op.deref(ctx).get_result(0);
        users.sort_unstable_by(|a, b| {
            use std::cmp::Ordering::*;
            let (a, b) = (a.user_op(), b.user_op());
            if a == b {
                return Equal;
            }
            let before = match (
                a.deref(ctx).get_parent_block(),
                b.deref(ctx).get_parent_block(),
            ) {
                (Some(x), Some(y)) if x != y => self.blocks.strictly_precedes_in_region(ctx, x, y),
                _ => self.ops.strictly_precedes_in_block(ctx, a, b),
            };
            if before { Less } else { Greater }
        });
        users.dedup_by_key(|usage| usage.user_op());
        let args = op.deref(ctx).operands().collect();
        let scalar = IntrinsicOp::new(ctx, kind, args).get_operation();
        self.insert(ctx, rewriter, scalar);
        let scalar = scalar.deref(ctx).get_result(0);
        for usage in users {
            let user = usage.user_op();
            let action = classify_user(ctx, user, character).expect("validated character user");
            rewriter.set_insertion_point_before_operation(user);
            let replacement = match action {
                UserAction::Compare { kind, lhs, rhs } => {
                    let lhs = self.lower_compare_operand(ctx, rewriter, scalar, lhs);
                    let rhs = self.lower_compare_operand(ctx, rewriter, scalar, rhs);
                    CompareOp::new(ctx, kind, lhs, rhs).get_operation()
                }
                UserAction::Length => {
                    IntrinsicOp::new(ctx, Intrinsic::StringScalarLength, vec![scalar])
                        .get_operation()
                }
                UserAction::Concat { prefix, append } => IntrinsicOp::new(
                    ctx,
                    if append {
                        Intrinsic::StringScalarAppend
                    } else {
                        Intrinsic::StringScalarConcat
                    },
                    vec![prefix, scalar],
                )
                .get_operation(),
            };
            self.insert(ctx, rewriter, replacement);
            rewriter.replace_operation(ctx, user, replacement);
        }
        rewriter.erase_operation(ctx, op);
        Ok(())
    }
}
