//! Optional-value and exact-conversion canonicalization.
use crate::{
    attrs::Absence,
    collections::{ConcatOp, StringConstOp},
    exceptions::caught,
    optional::{
        IsNullOp, IsUndefinedOp, ToNumberOp, ToStringOp, UnwrapOp, WrapOp, literal_absence,
    },
    scalar::{CompareOp, NumericCastOp},
    types::{BigIntType, NumericType, StringType},
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{
            BranchOpInterface, OneOpdInterface, OneRegionInterface, OneResultInterface,
        },
        types::{FP64Type, IntegerType},
    },
    context::{Context, Ptr},
    derive::op_interface_impl,
    irbuild::{IRStatus, rewriter::Rewriter},
    linked_list::ContainsLinkedList,
    op::{Op, op_cast},
    operation::Operation,
    opts::canonicalize::CanonicalizeInterface,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};

fn wrapped(ctx: &Context, value: Value) -> Option<Value> {
    Some(Operation::get_op::<WrapOp>(value.defining_op()?, ctx)?.get_operand(ctx))
}

/// Simplify arguments at control-flow joins, preserving entry-block function parameters.
pub(crate) fn simplify_block_arguments(root: Ptr<Operation>, ctx: &mut Context) -> IRStatus {
    let mut status = IRStatus::Unchanged;
    for function in crate::aggregates::functions(root, ctx) {
        let blocks: Vec<_> = function
            .get_region(ctx)
            .deref(ctx)
            .iter(ctx)
            .skip(1)
            .collect();
        for block in blocks {
            let arguments: Vec<_> = block.deref(ctx).arguments().collect();
            for (index, argument) in arguments.into_iter().enumerate().rev() {
                if argument.is_used(ctx) {
                    status |= narrow_wrapped_argument(ctx, block, index, argument);
                    continue;
                }
                for predecessor in block.uses(ctx) {
                    let successor = predecessor.find_index(ctx);
                    let branch = Operation::get_op_dyn(predecessor.user_op(), ctx);
                    op_cast::<dyn BranchOpInterface>(&*branch)
                        .expect("MIR branch")
                        .remove_successor_operand(ctx, successor, index);
                }
                BasicBlock::remove_argument(block, ctx, index);
                status = IRStatus::Changed;
            }
        }
    }
    status
}

/// Carry the payload through a join when every incoming edge wraps a present value
/// or forwards the same argument unchanged on a backedge.
fn narrow_wrapped_argument(
    ctx: &mut Context,
    block: Ptr<BasicBlock>,
    index: usize,
    argument: Value,
) -> IRStatus {
    let optional = argument.get_type(ctx);
    let Some(payload) = crate::optional_value(ctx, optional) else {
        return IRStatus::Unchanged;
    };
    let mut incoming = Vec::new();
    for edge in block.uses(ctx) {
        let terminator = edge.user_op();
        let dynamic = Operation::get_op_dyn(terminator, ctx);
        let branch = op_cast::<dyn BranchOpInterface>(&*dynamic).expect("MIR branch");
        let position = branch
            .successor_operand_range(ctx, edge.find_index(ctx))
            .start
            + index;
        let value = terminator.deref(ctx).get_operand(position);
        let inner = if value == argument {
            argument
        } else if let Some(inner) = wrapped(ctx, value) {
            inner
        } else {
            return IRStatus::Unchanged;
        };
        incoming.push((terminator, position, inner));
    }
    if !incoming.iter().any(|&(_, _, value)| value != argument) {
        return IRStatus::Unchanged;
    }

    argument.set_type(ctx, payload);
    let wrap = WrapOp::with_type(ctx, argument, optional).get_operation();
    wrap.insert_at_front(block, ctx);
    let replacement = wrap.deref(ctx).get_result(0);
    argument.replace_some_uses_with(ctx, |_, usage| usage.user_op() != wrap, &replacement);
    for (terminator, position, value) in incoming {
        Operation::replace_operand(terminator, ctx, position, value);
    }
    IRStatus::Changed
}

fn forward(
    ctx: &mut Context,
    rewriter: &mut dyn Rewriter,
    op: &dyn OneResultInterface,
    value: Value,
) -> IRStatus {
    rewriter.replace_value_uses_with(ctx, op.get_result(ctx), value);
    rewriter.erase_operation(ctx, op.get_operation());
    IRStatus::Changed
}

fn fold_test(
    ctx: &mut Context,
    rewriter: &mut dyn Rewriter,
    test: &dyn OneOpdInterface,
    expected: Absence,
) -> IRStatus {
    let Some(def) = test.get_operand(ctx).defining_op() else {
        return IRStatus::Unchanged;
    };
    let def = Operation::get_op_dyn(def, ctx);
    let matches = if let Some(absence) = literal_absence(&*def) {
        absence == expected
    } else if def.is::<WrapOp>() {
        false
    } else {
        return IRStatus::Unchanged;
    };
    let constant = crate::constants::integer_constant(ctx, 1, u64::from(matches));
    rewriter.insert_op(ctx, &constant);
    rewriter.replace_operation(ctx, test.get_operation(), constant.get_operation());
    IRStatus::Changed
}

#[op_interface_impl]
impl CanonicalizeInterface for IsNullOp {
    fn canonicalize(&self, ctx: &mut Context, rewriter: &mut dyn Rewriter) -> IRStatus {
        fold_test(ctx, rewriter, self, Absence::Null)
    }
}

#[op_interface_impl]
impl CanonicalizeInterface for IsUndefinedOp {
    fn canonicalize(&self, ctx: &mut Context, rewriter: &mut dyn Rewriter) -> IRStatus {
        fold_test(ctx, rewriter, self, Absence::Undefined)
    }
}

fn forward_wrapped(
    ctx: &mut Context,
    rewriter: &mut dyn Rewriter,
    op: &(impl OneOpdInterface + OneResultInterface),
) -> IRStatus {
    let Some(inner) = wrapped(ctx, op.get_operand(ctx)) else {
        return IRStatus::Unchanged;
    };
    forward(ctx, rewriter, op, inner)
}

#[op_interface_impl]
impl CanonicalizeInterface for ToNumberOp {
    fn canonicalize(&self, ctx: &mut Context, rewriter: &mut dyn Rewriter) -> IRStatus {
        forward_wrapped(ctx, rewriter, self)
    }
}

#[op_interface_impl]
impl CanonicalizeInterface for ToStringOp {
    fn canonicalize(&self, ctx: &mut Context, rewriter: &mut dyn Rewriter) -> IRStatus {
        forward_wrapped(ctx, rewriter, self)
    }
}

#[op_interface_impl]
impl CanonicalizeInterface for UnwrapOp {
    fn canonicalize(&self, ctx: &mut Context, rewriter: &mut dyn Rewriter) -> IRStatus {
        if caught(ctx, self.get_operation()).is_some() {
            return IRStatus::Unchanged;
        }
        forward_wrapped(ctx, rewriter, self)
    }
}

#[op_interface_impl]
impl CanonicalizeInterface for ConcatOp {
    fn canonicalize(&self, ctx: &mut Context, rewriter: &mut dyn Rewriter) -> IRStatus {
        // Only strings have no observable allocation identity.
        if !self.result_type(ctx).deref(ctx).is::<StringType>() {
            return IRStatus::Unchanged;
        }
        let single = {
            let op = self.get_operation().deref(ctx);
            let mut kept = op.operands().filter(|value| {
                !value
                    .defining_op()
                    .and_then(|def| Operation::get_op::<StringConstOp>(def, ctx))
                    .and_then(|constant| constant.get_attr_perry_string_value(ctx))
                    .is_some_and(|text| text.as_str().is_empty())
            });
            let (Some(single), None) = (kept.next(), kept.next()) else {
                return IRStatus::Unchanged;
            };
            single
        };
        forward(ctx, rewriter, self, single)
    }
}

impl NumericCastOp {
    fn exact_integer(&self, ctx: &Context) -> Option<(Value, TypedHandle<IntegerType>)> {
        let input = self.get_operand(ctx);
        let source = crate::typed::<IntegerType>(ctx, input.get_type(ctx))?;
        let width = source.deref(ctx).width();
        let result = self.result_type(ctx).deref(ctx);
        (result.is::<FP64Type>() && width <= 32 || result.is::<BigIntType>() && width == 64)
            .then_some((input, source))
    }

    fn bypass(&self, ctx: &Context, target: TypeHandle) -> Option<Value> {
        if self.result_type(ctx).deref(ctx).is::<NumericType>() {
            let input = self.get_operand(ctx);
            return (crate::optional_value(ctx, input.get_type(ctx)).is_none()
                && crate::optional_value(ctx, target).is_none())
            .then_some(input);
        }
        let (input, source) = self.exact_integer(ctx)?;
        let target = crate::typed::<IntegerType>(ctx, target)?.deref(ctx);
        let source = source.deref(ctx);
        // Negative floats saturate to zero on conversion to u64, while integers wrap.
        if target.width() == 64
            && target.is_unsigned()
            && source.width() <= 32
            && !source.is_unsigned()
        {
            return None;
        }
        Some(input)
    }
}

impl CompareOp {
    fn type_test(&self, ctx: &Context) -> Option<(Value, perry_abi::json::TypeOf)> {
        if !matches!(
            self.kind(ctx),
            crate::CompareKind::Eq | crate::CompareKind::Ne
        ) {
            return None;
        }
        let op = self.get_operation().deref(ctx);
        let lhs = op.get_operand(0).defining_op()?;
        let rhs = op.get_operand(1).defining_op()?;
        for (call, literal) in [(lhs, rhs), (rhs, lhs)] {
            if crate::intrinsics::intrinsic_of(ctx, call) == Some(crate::Intrinsic::JsonTypeOf) {
                let string = Operation::get_op::<StringConstOp>(literal, ctx)?;
                let text = string.get_attr_perry_string_value(ctx)?;
                let tag = perry_abi::json::TypeOf::from_text(text.as_str())?;
                return Some((call.deref(ctx).get_operand(0), tag));
            }
        }
        None
    }
}

#[op_interface_impl]
impl CanonicalizeInterface for CompareOp {
    fn canonicalize(&self, ctx: &mut Context, rewriter: &mut dyn Rewriter) -> IRStatus {
        let op = self.get_operation();
        if let Some((input, tag)) = self.type_test(ctx) {
            let (query, value) = crate::ValueIntrinsic::JsonTypeTag.build(ctx, vec![input]);
            let constant = crate::integer_constant(ctx, 32, tag as u64);
            rewriter.set_insertion_point_before_operation(op);
            rewriter.insert_operation(ctx, query.get_operation());
            rewriter.insert_operation(ctx, constant.get_operation());
            Operation::replace_operand(op, ctx, 0, value);
            Operation::replace_operand(op, ctx, 1, constant.get_result(ctx));
            rewriter.notify_operation_modified(ctx, op);
            return IRStatus::Changed;
        }
        let integer = |index| {
            let def = op.deref(ctx).get_operand(index).defining_op()?;
            Operation::get_op::<NumericCastOp>(def, ctx)?.exact_integer(ctx)
        };
        let Some((lhs, left)) = integer(0) else {
            return IRStatus::Unchanged;
        };
        let Some((rhs, right)) = integer(1) else {
            return IRStatus::Unchanged;
        };
        if left != right {
            return IRStatus::Unchanged;
        }
        Operation::replace_operand(op, ctx, 0, lhs);
        Operation::replace_operand(op, ctx, 1, rhs);
        rewriter.notify_operation_modified(ctx, op);
        IRStatus::Changed
    }
}

#[op_interface_impl]
impl CanonicalizeInterface for NumericCastOp {
    fn canonicalize(&self, ctx: &mut Context, rewriter: &mut dyn Rewriter) -> IRStatus {
        let operand = self.get_operand(ctx);
        let target = self.result_type(ctx);
        if operand.get_type(ctx) == target {
            return forward(ctx, rewriter, self, operand);
        }
        let Some(input) = operand
            .defining_op()
            .and_then(|op| Operation::get_op::<Self>(op, ctx))
            .and_then(|cast| cast.bypass(ctx, target))
        else {
            return IRStatus::Unchanged;
        };
        if input.get_type(ctx) == target {
            return forward(ctx, rewriter, self, input);
        }
        Operation::replace_operand(self.get_operation(), ctx, 0, input);
        rewriter.notify_operation_modified(ctx, self.get_operation());
        IRStatus::Changed
    }
}
