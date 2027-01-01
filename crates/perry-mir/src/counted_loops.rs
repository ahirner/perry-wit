//! Recognize zero-based unit-stride loops that append consecutive elements or only count.
//! With a strict upper bound that is a 32-bit integer or converted from one, unit increments are exact.
//! Each counter exits at max(0, bound), provided its representation can hold the trip count.
use crate::{
    ArrayLenOp, ArrayNewOp, ArrayPushOp, ArraySetOp, BinaryKind, BinaryOp, BrOp, CompareKind,
    CompareOp, CondBrOp, Integer, Intrinsic, IntrinsicOp, NumericCastOp, StringLenOp,
    integers::MirInteger,
};
use perry_abi::{
    join::Monotone as _,
    layout::{numeric::Interval, range::Range},
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::FPDoubleAttr,
        op_interfaces::{BranchOpInterface, OneResultInterface},
        ops::ConstantOp,
        types::{FP64Type, IntegerType, Signedness},
    },
    context::{Context, Ptr},
    irbuild::{
        IRStatus,
        inserter::Inserter,
        listener::DummyListener,
        rewriter::{IRRewriter, Rewriter},
    },
    linked_list::ContainsLinkedList,
    op::Op,
    operation::Operation,
    opts::dce::has_side_effects,
    r#type::Typed,
    utils::table::HSet,
    value::Value,
};

fn literal(ctx: &Context, value: Value) -> Option<u64> {
    let op = Operation::get_op::<ConstantOp>(value.defining_op()?, ctx)?;
    let attr = op.get_attr_builtin_constant_value(ctx)?;
    let value = crate::attrs::Integral::of(ctx, &**attr)?.literal()?;
    let exact = Interval::point(value).is_subset_of(Interval::CONSECUTIVE_DOUBLES);
    value.try_into().ok().filter(|_| exact)
}

fn without_exact_cast(ctx: &Context, value: Value) -> Value {
    value
        .defining_op()
        .and_then(|op| Operation::get_op::<NumericCastOp>(op, ctx)?.exact_integer(ctx))
        .map_or(value, |(input, _)| input)
}

struct EmptyLoop {
    branch: CondBrOp,
    header: Ptr<BasicBlock>,
    comparison: Ptr<Operation>,
    bound: Value,
    nonnegative: bool,
}

enum CountedLoop {
    Append(Ptr<Operation>),
    Empty(EmptyLoop),
}

impl CountedLoop {
    fn recognize(ctx: &Context, op: Ptr<Operation>) -> Option<Self> {
        let branch = Operation::get_op::<CondBrOp>(op, ctx)?;
        let header = op.deref(ctx).get_parent_block()?;
        let body = op.deref(ctx).get_successor(0);
        let exit = op.deref(ctx).get_successor(1);
        let latch = body.deref(ctx).get_terminator(ctx)?;
        if header
            .deref(ctx)
            .get_parent_region()?
            .deref(ctx)
            .get_entry_block()
            == Some(header)
            || body == header
            || exit == header
            || exit == body
            || body.uses(ctx).len() != 1
            || !Operation::is_op::<BrOp>(latch, ctx)
            || latch.deref(ctx).get_successor(0) != header
        {
            return None;
        }
        let incoming = header.uses(ctx);
        let [a, b] = incoming.as_slice() else {
            return None;
        };
        let entry = if a.user_op() == latch {
            b.user_op()
        } else {
            a.user_op()
        };
        if !Operation::is_op::<BrOp>(entry, ctx) {
            return None;
        }

        let comparison = branch.get_operand_condition(ctx).defining_op()?;
        let test = Operation::get_op::<CompareOp>(comparison, ctx)?;
        let compared = comparison.deref(ctx).get_operand(0);
        let index = without_exact_cast(ctx, compared);
        let bound = comparison.deref(ctx).get_operand(1);
        let index_pos = header.deref(ctx).arguments().position(|arg| arg == index)?;
        if test.kind(ctx) != CompareKind::Lt
            || comparison.deref(ctx).get_parent_block() != Some(header)
            || !(bound.get_type(ctx).deref(ctx).is::<FP64Type>()
                || Integer::from_type(ctx, bound.get_type(ctx))
                    .is_some_and(|integer| integer.bits() <= 32))
        {
            return None;
        }
        let increments = |position, counter| {
            let next = latch.deref(ctx).get_operand(position).defining_op()?;
            let add = Operation::get_op::<BinaryOp>(next, ctx)?;
            (add.kind(ctx) == BinaryKind::Add
                && next.deref(ctx).get_parent_block() == Some(body)
                && next.deref(ctx).get_operand(0) == counter
                && literal(ctx, next.deref(ctx).get_operand(1)) == Some(1)
                && literal(ctx, entry.deref(ctx).get_operand(position)) == Some(0))
            .then_some(())
        };
        let counts_to = |limit: u64| {
            let trips = Range::Bounds(Interval::up_to(limit.into()));
            trips.is_subset_of(Range::Bounds(perry_abi::layout::array::dense_lengths()))
                && Integer::from_type(ctx, index.get_type(ctx)).is_none_or(|int| trips.fits(int))
        };
        if literal(ctx, bound).is_some_and(counts_to) {
            increments(index_pos, index)?;
            let store = body.deref(ctx).iter(ctx).find(|&item| {
                Operation::is_op::<ArraySetOp>(item, ctx)
                    && without_exact_cast(ctx, item.deref(ctx).get_operand(1)) == index
            })?;
            let array = store.deref(ctx).get_operand(0);
            let allocation = array.defining_op()?;
            let preheader = entry.deref(ctx).get_parent_block()?;
            // The array is fresh on entry and cannot escape or change length before the next store.
            if Operation::is_op::<ArrayNewOp>(allocation, ctx)
                && allocation.deref(ctx).get_num_operands() == 0
                && allocation.deref(ctx).get_parent_block() == Some(preheader)
                && array.uses(ctx).iter().all(|use_| {
                    let user = use_.user_op();
                    user == store
                        || user.deref(ctx).get_parent_block().is_some_and(|block| {
                            block != preheader && block != header && block != body
                        })
                })
                && store.deref(ctx).get_operand(2) != array
            {
                return Some(Self::Append(store));
            }
        }
        let cast = bound.defining_op()?;
        Operation::get_op::<NumericCastOp>(cast, ctx)?;
        let input = cast.deref(ctx).get_operand(0);
        let input_ty = input.get_type(ctx).deref(ctx);
        let integer = input_ty.downcast_ref::<IntegerType>()?;
        if integer.width() > 32 {
            return None;
        }
        let unsigned = Integer::from_type(ctx, bound.get_type(ctx))
            .map_or(integer.signedness() == Signedness::Unsigned, |int| {
                !int.signed()
            });
        let length = input
            .defining_op()
            .filter(|&def| crate::is_any::<(ArrayLenOp, StringLenOp)>(ctx, def));
        if input.get_parent_block(ctx) == Some(header) && length.is_none() {
            return None;
        }
        if header.deref(ctx).iter(ctx).any(|item| {
            ![op, comparison, cast].contains(&item)
                && Some(item) != length
                && Some(item) != compared.defining_op()
        }) {
            return None;
        }
        for (i, arg) in header.deref(ctx).arguments().enumerate() {
            let ty = arg.get_type(ctx).deref(ctx);
            if !ty.is::<FP64Type>()
                && !ty.downcast_ref::<IntegerType>().is_some_and(|ty| {
                    ty.width() == 64
                        || (ty.width() == 32
                            && (!unsigned || ty.signedness() == Signedness::Unsigned))
                })
            {
                return None;
            }
            increments(i, arg)?;
        }
        if body
            .deref(ctx)
            .iter(ctx)
            .any(|item| item != latch && has_side_effects(item, ctx))
        {
            return None;
        }
        Some(Self::Empty(EmptyLoop {
            branch,
            header,
            comparison,
            bound,
            nonnegative: unsigned || length.is_some(),
        }))
    }
}

pub(super) fn fold(root: Ptr<Operation>, ctx: &mut Context) -> IRStatus {
    let mut candidates = Vec::new();
    for block in root.deref(ctx).get_region(0).iter(ctx) {
        if let Some(term) = block.deref(ctx).get_terminator(ctx)
            && Operation::is_op::<CondBrOp>(term, ctx)
        {
            candidates.push((block, term));
        }
    }
    if candidates.is_empty() {
        return IRStatus::Unchanged;
    }
    let mut erased = HSet::new();
    let mut rewriter = IRRewriter::<DummyListener>::default();
    let mut status = IRStatus::Unchanged;
    for (block, op) in candidates {
        if erased.contains(&block) {
            continue;
        }
        let Some(count) = CountedLoop::recognize(ctx, op) else {
            continue;
        };
        status = IRStatus::Changed;
        let count = match count {
            CountedLoop::Append(store) => {
                let (array, value) = (
                    store.deref(ctx).get_operand(0),
                    store.deref(ctx).get_operand(2),
                );
                let push = ArrayPushOp::new(ctx, array, value);
                rewriter.set_insertion_point_before_operation(store);
                rewriter.insert_op(ctx, &push);
                crate::exceptions::clear_caught(ctx, store);
                rewriter.replace_operation(ctx, store, push.get_operation());
                continue;
            }
            CountedLoop::Empty(count) => count,
        };
        rewriter.set_insertion_point_before_operation(count.comparison);
        let trips = if count.nonnegative {
            count.bound
        } else {
            let ty = count.bound.get_type(ctx);
            let zero = match Integer::from_type(ctx, ty) {
                Some(integer) => integer.constant(ctx, 0),
                None => ConstantOp::new(ctx, Box::new(FPDoubleAttr::from(0.0))),
            };
            rewriter.insert_op(ctx, &zero);
            let inputs = vec![zero.get_result(ctx), count.bound];
            let max = IntrinsicOp::new(ctx, Intrinsic::MathMax, inputs);
            rewriter.insert_op(ctx, &max);
            let trips = max.get_operation().deref(ctx).get_result(0);
            trips.set_type(ctx, ty);
            trips
        };
        let compared = count.comparison.deref(ctx).get_operand(0);
        if let Some(cast) = compared.defining_op() {
            rewriter.replace_value_uses_with(ctx, compared, trips);
            rewriter.erase_operation(ctx, cast);
        }
        let counters: Vec<_> = count.header.deref(ctx).arguments().collect();
        for arg in counters {
            let ty = arg.get_type(ctx);
            let value = if ty == trips.get_type(ctx) {
                trips
            } else {
                let cast = NumericCastOp::new(ctx, trips, ty);
                rewriter.insert_op(ctx, &cast);
                cast.get_result(ctx)
            };
            rewriter.replace_value_uses_with(ctx, arg, value);
        }
        let body = op.deref(ctx).get_successor(0);
        let exit = op.deref(ctx).get_successor(1);
        let branch = BrOp::new(ctx, exit, count.branch.successor_operands(ctx, 1));
        rewriter.set_insertion_point_before_operation(op);
        rewriter.insert_op(ctx, &branch);
        rewriter.replace_operation(ctx, op, branch.get_operation());
        erased.insert(body);
        rewriter.erase_block(ctx, body);
    }
    status
}
