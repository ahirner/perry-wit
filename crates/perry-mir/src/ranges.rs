//! Integer range analysis for eliding bounds checks on proven in-bounds accesses.
//!
//! The shared numeric analysis supplies non-negative integer ranges, including widened
//! loop-carried counts. This pass retains object bounds and buffer-detachment legality.
//!
//! A conditional branch on `i < length(a)` (or `length(a) > i`, or the negations on the false
//! edge) with a non-negative integer `i` proves `0 <= i < length(a)` in the blocks dominated
//! by that edge's target when the target has a single predecessor. On every path to such a
//! block, the last execution of the target follows the last definition of `i`, so the proof
//! holds for the current value of `i`. Within those blocks, `a[i]` rewrites to an unchecked
//! element access under these conditions:
//!
//! - Arrays retain a proven index when every operation between the length read and the element
//!   access cannot shrink the array, using converged mutation and object-identity facts for calls.
//! - A `Uint8Array` shrinks to length 0 only when its buffer is transferred during a BYOB read,
//!   which requires a call or an `await`. The proof holds when the path between the length read
//!   and the element read is free of calls, awaits, and BYOB reads.
//!
//! Without a length comparison, an index is in bounds when its integral range lies below the
//! array's minimum length, or within the constructor or subview extent of a view that stays
//! attached. Dominating comparisons of integral operands narrow those ranges, also through
//! `+`, `-`, `*` and numeric casts.
//!
//! The unchecked read's result is wrapped back into `T | undefined`, and `fold` subsequently
//! eliminates redundant `undefined` tests and coercions on the wrapped value.
//! Proven stores cannot append or throw and need no allocation safe point.
//!
//! Strings are immutable, so `s.charAt(i)` under a proof of `i < s.length` rewrites to
//! `string_char_at_index`.
use crate::{
    aggregates::functions,
    calls::{AsyncCallOp, AwaitOp, CallOp},
    collections::{
        ArrayAtOp, ArrayGetOp, ArrayIsDenseOp, ArrayLenOp, ArrayPresentOp, ArraySetOp,
        ArrayStoreOp, StringLenOp,
    },
    facts::guards::GuardedFacts,
    intrinsics::{Intrinsic, IntrinsicOp, intrinsic_of as intrinsic},
    optional::WrapOp,
    scalar::NumericCastOp,
    types::ArrayType,
};
use pliron::{
    builtin::{
        op_interfaces::{OneOpdInterface, OneResultInterface},
        ops::FuncOp,
        types::{FP64Type, IntegerType, Signedness},
    },
    context::{Context, Ptr},
    graph::dominance::DomInfo,
    irbuild::IRStatus,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{Typed, TypedHandle},
    value::Value,
};

mod bytes;

/// Facts and indexed accesses match by kind and object.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Object {
    Array,
    Bytes,
    String,
}

impl Object {
    fn length_read(self, ctx: &Context, value: Value) -> Option<Ptr<Operation>> {
        let op = value.defining_op()?;
        if self == Self::Bytes {
            return (intrinsic(ctx, op) == Some(Intrinsic::BytesLength)).then_some(op);
        }
        let cast = Operation::get_op::<NumericCastOp>(op, ctx)?;
        if !value.get_type(ctx).deref(ctx).is::<FP64Type>() {
            return None;
        }
        let read = cast.get_operand(ctx).defining_op()?;
        match self {
            Self::Array if Operation::is_op::<ArrayLenOp>(read, ctx) => Some(read),
            Self::String if Operation::is_op::<StringLenOp>(read, ctx) => Some(read),
            _ => None,
        }
    }
}

/// Operations during which a view may be detached: calls, awaits and BYOB reads.
fn may_detach(ctx: &Context, op: Ptr<Operation>) -> bool {
    crate::is_any::<(
        crate::ForeignOp,
        crate::ResourceOp,
        CallOp,
        AsyncCallOp,
        AwaitOp,
    )>(ctx, op)
        || intrinsic(ctx, op) == Some(Intrinsic::ReaderReadByob)
}

enum Proof {
    Length(u32),
    True,
    InBounds(Object),
}

pub(crate) struct Bounds {
    rewrites: Vec<(Ptr<Operation>, Proof)>,
    retry: bool,
}

/// A length guard can consult operations in any callee. Finish all proofs before erasing any of them.
pub(crate) fn prove_bounds(
    root: Ptr<Operation>,
    ctx: &Context,
    numeric: &crate::facts::ProgramFacts,
    dominance: &mut DomInfo,
) -> Result<Bounds> {
    let mut proved_store = false;
    let mut deferred_read = false;
    let mut rewrites = Vec::new();
    for function in functions(root, ctx) {
        let mut intervals = GuardedFacts::new(ctx, numeric, &function);
        for (block, op) in crate::block_operations(ctx, &function) {
            if let Some(length) = Operation::get_op::<ArrayLenOp>(op, ctx) {
                if let Some((min, max)) = numeric.array_length(&function, length.get_operand(ctx))
                    && min == max
                {
                    rewrites.push((op, Proof::Length(min)));
                }
                continue;
            }
            if Operation::is_op::<ArrayIsDenseOp>(op, ctx) {
                if numeric.array_is_dense(ctx, op.deref(ctx).get_operand(0)) {
                    rewrites.push((op, Proof::True));
                }
                continue;
            }
            let kind = if crate::is_any::<(ArrayGetOp, ArrayPresentOp, ArraySetOp)>(ctx, op) {
                Object::Array
            } else if intrinsic(ctx, op) == Some(Intrinsic::BytesGet) {
                Object::Bytes
            } else if matches!(
                intrinsic(ctx, op),
                Some(Intrinsic::StringCharAt | Intrinsic::StringIndex)
            ) {
                Object::String
            } else {
                continue;
            };
            let (object, index) = {
                let operation = op.deref(ctx);
                (operation.get_operand(0), operation.get_operand(1))
            };
            if crate::is_any::<(ArrayGetOp, ArrayPresentOp)>(ctx, op) {
                if !numeric.array_is_dense(ctx, object) {
                    deferred_read = true;
                    continue;
                }
                let array = TypedHandle::<ArrayType>::from_handle(object.get_type(ctx), ctx)?;
                let element = array.deref(ctx).element();
                if Operation::is_op::<ArrayGetOp>(op, ctx)
                    && crate::optional::optional_value(ctx, element).is_some()
                {
                    continue;
                }
            }
            let index_bounds = if kind != Object::String {
                intervals.at(dominance, op, index)
            } else {
                None
            };
            let count = numeric.is_count(ctx, &function, index);
            if !count && !index_bounds.is_some_and(|(lower, _)| lower >= 0) {
                continue;
            }
            let proven = (kind == Object::Array
                && index_bounds.is_some_and(|(lower, upper)| {
                    lower >= 0
                        && numeric
                            .array_length(&function, object)
                            .is_some_and(|(length, _)| upper < i128::from(length))
                }))
                || (kind == Object::Bytes
                    && index_bounds.is_some_and(|(lower, upper)| {
                        lower >= 0
                            && bytes::extent(ctx, numeric, object, op, 32)
                                .is_some_and(|(length, _)| upper < length)
                    }))
                || (count
                    && intervals
                        .orders_at(dominance, block, index)
                        .filter(|order| order.strict && order.smaller == index)
                        .filter_map(|order| kind.length_read(ctx, order.larger))
                        .any(|read| {
                            read.deref(ctx).get_operand(0) == object
                                && stable_length(ctx, numeric, &function, kind, read, op)
                        }));
            if proven {
                proved_store |= Operation::is_op::<ArraySetOp>(op, ctx);
                let proof = if Operation::is_op::<ArrayPresentOp>(op, ctx) {
                    Proof::True
                } else {
                    Proof::InBounds(kind)
                };
                rewrites.push((op, proof));
            }
        }
    }
    Ok(Bounds {
        rewrites,
        retry: proved_store && deferred_read,
    })
}

impl Bounds {
    pub(crate) fn apply(self, ctx: &mut Context) -> Result<(IRStatus, bool)> {
        let changed = !self.rewrites.is_empty();
        for (op, proof) in self.rewrites {
            let (bits, value) = match proof {
                Proof::Length(length) => (32, u64::from(length)),
                Proof::True => (1, 1),
                Proof::InBounds(kind) => {
                    unchecked(ctx, op, kind)?;
                    continue;
                }
            };
            let constant = crate::constants::integer_constant(ctx, bits, value).get_operation();
            constant.insert_before(ctx, op);
            let result = op.deref(ctx).get_result(0);
            let replacement = constant.deref(ctx).get_result(0);
            result.replace_all_uses_with(ctx, &replacement);
            Operation::erase(op, ctx);
        }
        Ok((changed.into(), self.retry))
    }
}

/// Array shrinking and byte detachment invalidate the length observed by a branch.
fn stable_length(
    ctx: &Context,
    numeric: &crate::facts::ProgramFacts,
    function: &FuncOp,
    kind: Object,
    read: Ptr<Operation>,
    consumer: Ptr<Operation>,
) -> bool {
    if kind == Object::String {
        return true;
    }
    let mut array_invalidated = (kind == Object::Array)
        .then(|| numeric.array_length_invalidation(ctx, function, read.deref(ctx).get_operand(0)));
    crate::facts::paths::preserves(ctx, read, consumer, (), |op, ()| {
        let invalidated = array_invalidated
            .as_mut()
            .map_or_else(|| may_detach(ctx, op), |invalidates| invalidates(op));
        (!invalidated).then_some(())
    })
}

/// Replace an access, preserving the checked read's optional result type.
fn unchecked(ctx: &mut Context, op: Ptr<Operation>, kind: Object) -> Result<()> {
    let object = op.deref(ctx).get_operand(0);
    let index = op.deref(ctx).get_operand(1);
    let target = IntegerType::get(ctx, 32, Signedness::Unsigned).into();
    let convert = NumericCastOp::new(ctx, index, target).get_operation();
    convert.insert_before(ctx, op);
    let index = convert.deref(ctx).get_result(0);
    if Operation::get_op::<ArraySetOp>(op, ctx).is_some() {
        let value = op.deref(ctx).get_operand(2);
        let store = ArrayStoreOp::new(ctx, object, index, value).get_operation();
        store.insert_before(ctx, op);
        crate::exceptions::clear_caught(ctx, op);
        Operation::erase(op, ctx);
        return Ok(());
    }
    let read_intrinsic = |ctx: &mut Context, intrinsic| {
        IntrinsicOp::new(ctx, intrinsic, vec![object, index]).get_operation()
    };
    let read = match kind {
        Object::Array => ArrayAtOp::new(ctx, object, index)?.get_operation(),
        Object::Bytes => read_intrinsic(ctx, Intrinsic::BytesAt),
        Object::String => read_intrinsic(ctx, Intrinsic::StringCharAtIndex),
    };
    read.insert_before(ctx, op);
    let result = op.deref(ctx).get_result(0);
    let mut value = read.deref(ctx).get_result(0);
    if crate::optional::optional_value(ctx, result.get_type(ctx)).is_some() {
        let wrap = WrapOp::new(ctx, value);
        wrap.get_operation().insert_before(ctx, op);
        value = wrap.get_result(ctx);
    }
    result.replace_all_uses_with(ctx, &value);
    Operation::erase(op, ctx);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use pliron::{
        builtin::{
            attributes::IntegerAttr,
            ops::ConstantOp,
            types::{IntegerType, Signedness},
        },
        utils::apint::{APInt, bw},
    };

    #[test]
    fn converted_integer_constant_is_not_a_length() {
        let ctx = &mut Context::new();
        let ty = IntegerType::get(ctx, 32, Signedness::Signless);
        let attr = IntegerAttr::new(ty, APInt::from_u64(3, bw(32)));
        let integer = ConstantOp::new(ctx, Box::new(attr)).get_result(ctx);
        let number = NumericCastOp::new(ctx, integer, FP64Type::get(ctx).into()).get_result(ctx);
        assert!(Object::Array.length_read(ctx, number).is_none());
    }
}
