//! Integer range analysis for eliding bounds checks on proven in-bounds accesses.
//!
//! An access is in bounds when its index is integral, not negative and below the length of the
//! object. The shared numeric analysis and dominating comparisons supply the range of the index.
//! The upper bound holds in one of two ways:
//!
//! - The range lies below the array's minimum length, or within the constructor or subview
//!   extent of a view that stays attached.
//! - Every path back from the access reaches a read of the length that bounds the index, either
//!   as its origin or through a comparison such as `i < length(a)`, and no operation on the way
//!   shrinks the object. Arrays use converged mutation and object-identity facts for calls. A
//!   `Uint8Array` shrinks to length 0 when its buffer is transferred during a call, an `await`
//!   or a BYOB read. Strings are immutable.
//!
//! The unchecked read's result is wrapped back into `T | undefined`, and `fold` subsequently
//! eliminates redundant `undefined` tests and coercions on the wrapped value.
//! Proven stores cannot append or throw and need no allocation safe point.
//!
//! A proven `s.charAt(i)` rewrites to `string_char_at_index`.
use crate::{
    ArrayKeys, Range,
    aggregates::functions,
    calls::{AsyncCallOp, AwaitOp, CallOp},
    collections::{
        ArrayAtOp, ArrayGetOp, ArrayIsDenseOp, ArrayLenOp, ArrayPresentOp, ArraySetOp,
        ArrayStoreOp, StringLenOp,
    },
    facts::guards::{GuardedFacts, values_from_predecessors},
    intrinsics::{Intrinsic, IntrinsicOp, intrinsic_of as intrinsic},
    optional::WrapOp,
    scalar::NumericCastOp,
    types::ArrayType,
};
use pliron::{
    builtin::{
        attributes::UnitAttr,
        op_interfaces::{OneOpdInterface, OneResultInterface},
        ops::FuncOp,
        types::{IntegerType, Signedness},
    },
    context::{Context, Ptr},
    graph::dominance::DomInfo,
    linked_list::{ContainsLinkedList, LinkedList},
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{Typed, TypedHandle},
    utils::table::HMap,
    value::Value,
};

mod bytes;
mod slack;
use slack::Slack;

/// Facts and indexed accesses match by kind and object.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Object {
    Array,
    Bytes,
    String,
}

impl Object {
    fn is_length_of(self, ctx: &Context, op: Ptr<Operation>, object: Value) -> bool {
        let reads = match self {
            Self::Array => Operation::is_op::<ArrayLenOp>(op, ctx),
            Self::Bytes => intrinsic(ctx, op) == Some(Intrinsic::BytesLength),
            Self::String => Operation::is_op::<StringLenOp>(op, ctx),
        };
        reads && op.deref(ctx).get_operand(0) == object
    }
}

/// Operations during which a view may be detached: calls, awaits, transfers and BYOB reads.
fn may_detach(ctx: &Context, op: Ptr<Operation>) -> bool {
    crate::is_any::<(
        crate::ForeignOp,
        crate::ResourceOp,
        CallOp,
        AsyncCallOp,
        AwaitOp,
    )>(ctx, op)
        || matches!(
            intrinsic(ctx, op),
            Some(Intrinsic::ReaderReadByob | Intrinsic::BufferTransfer)
        )
}

enum Proof {
    Length(u32),
    True,
    InBounds(Object),
    Keys(ArraySetOp, ArrayKeys),
}

pub(crate) struct Bounds {
    rewrites: Vec<(FuncOp, Ptr<Operation>, Proof)>,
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
        let mut intervals = None;
        for (_, op) in crate::block_operations(ctx, &function) {
            if let Some(length) = Operation::get_op::<ArrayLenOp>(op, ctx) {
                if let Some((min, max)) = numeric.array_length(&function, length.get_operand(ctx))
                    && min == max
                {
                    rewrites.push((function, op, Proof::Length(min)));
                }
                continue;
            }
            if Operation::is_op::<ArrayIsDenseOp>(op, ctx) {
                if numeric.array_is_dense(ctx, op.deref(ctx).get_operand(0)) {
                    rewrites.push((function, op, Proof::True));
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
            let intervals =
                intervals.get_or_insert_with(|| GuardedFacts::new(ctx, numeric, &function));
            let bounds = intervals.at(dominance, op, index);
            let proven = bounds
                .filter(|bounds| bounds.lower >= 0)
                .is_some_and(|bounds| {
                    let minimum = match kind {
                        Object::Array => numeric
                            .array_length(&function, object)
                            .map(|(length, _)| i128::from(length)),
                        Object::Bytes => {
                            bytes::extent(ctx, numeric, object, op, 32).map(|extent| extent.lower)
                        }
                        Object::String => None,
                    };
                    minimum.is_some_and(|length| bounds.upper < length)
                        || stays_below_length(ctx, intervals, &function, kind, op, [object, index])
                });
            if proven {
                proved_store |= Operation::is_op::<ArraySetOp>(op, ctx);
                let proof = if Operation::is_op::<ArrayPresentOp>(op, ctx) {
                    Proof::True
                } else {
                    Proof::InBounds(kind)
                };
                rewrites.push((function, op, proof));
            } else if let Some(store) = Operation::get_op::<ArraySetOp>(op, ctx)
                && let Some(bounds) = bounds
                && let keys = ArrayKeys::within(Range::Bounds(bounds))
                && keys < store.keys(ctx)
            {
                rewrites.push((function, op, Proof::Keys(store, keys)));
            }
        }
    }
    Ok(Bounds {
        rewrites,
        retry: proved_store && deferred_read,
    })
}

impl Bounds {
    pub(crate) fn apply(self, ctx: &mut crate::pipeline::Edits) -> Result<bool> {
        for (function, op, proof) in self.rewrites {
            let ctx = ctx.edit(function);
            let (bits, value) = match proof {
                Proof::Length(length) => (32, u64::from(length)),
                Proof::True => (1, 1),
                Proof::InBounds(kind) => {
                    unchecked(ctx, op, kind)?;
                    continue;
                }
                Proof::Keys(store, keys) => {
                    if keys == ArrayKeys::Elements {
                        crate::exceptions::clear_caught(ctx, op);
                    }
                    store.set_attr_perry_array_keys(ctx, keys);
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
        Ok(self.retry)
    }
}

fn through_casts(ctx: &Context, mut value: Value) -> Value {
    while let Some(op) = value.defining_op()
        && Operation::is_op::<NumericCastOp>(op, ctx)
    {
        value = op.deref(ctx).get_operand(0);
    }
    value
}

fn stays_below_length(
    ctx: &Context,
    guards: &GuardedFacts,
    function: &FuncOp,
    kind: Object,
    consumer: Ptr<Operation>,
    [object, index]: [Value; 2],
) -> bool {
    let mut shrinks_array = (kind == Object::Array).then(|| {
        guards
            .facts
            .array_length_invalidation(ctx, function, object)
    });
    let mut may_shrink = |op| match &mut shrinks_array {
        Some(shrinks) => shrinks(op),
        None => kind == Object::Bytes && may_detach(ctx, op),
    };
    let Some(block) = consumer.deref(ctx).get_parent_block() else {
        return false;
    };
    let mut required = HMap::<_, Slack>::new();
    let mut pending = vec![(block, consumer.deref(ctx).get_prev(), index, Slack::below())];
    'paths: while let Some((block, mut cursor, mut index, mut slack)) = pending.pop() {
        while let Some(op) = cursor {
            if index.defining_op() == Some(op) {
                if kind.is_length_of(ctx, op, object) {
                    if slack.admits_length() {
                        continue 'paths;
                    }
                    return false;
                }
                let Some(claim) = guards
                    .rise_above_first_operand(op)
                    .and_then(|rise| slack.before_rise(rise))
                else {
                    return false;
                };
                index = op.deref(ctx).get_operand(0);
                slack = claim;
            }
            if object.defining_op() == Some(op) || may_shrink(op) {
                return false;
            }
            cursor = op.deref(ctx).get_prev();
        }
        match required.get(&(block, index)) {
            Some(&proven) if proven.implies(slack) => continue,
            Some(_) => return false,
            None => required.insert((block, index), slack),
        };
        if object.defining_block() == Some(block) {
            return false;
        }
        let Some(edges) =
            values_from_predecessors(ctx, block, index).filter(|edges| !edges.is_empty())
        else {
            return false;
        };
        for (from, index) in edges {
            let guard = guards.orders_into(block, index).find(|order| {
                through_casts(ctx, order.larger)
                    .defining_op()
                    .is_some_and(|op| kind.is_length_of(ctx, op, object))
            });
            let (index, slack) = match guard {
                Some(order) => match slack.before_order(order.strict) {
                    Some(claim) => (order.larger, claim),
                    None => return false,
                },
                None => (index, slack),
            };
            pending.push((from, from.deref(ctx).get_tail(), index, slack));
        }
    }
    true
}

/// Replace an access, preserving the checked read's optional result type.
fn unchecked(ctx: &mut Context, op: Ptr<Operation>, kind: Object) -> Result<()> {
    let object = op.deref(ctx).get_operand(0);
    let index = op.deref(ctx).get_operand(1);
    let target = IntegerType::get(ctx, 32, Signedness::Signed).into();
    let convert = NumericCastOp::new(ctx, index, target);
    convert.set_attr_perry_proven_index(ctx, UnitAttr::new());
    convert.get_operation().insert_before(ctx, op);
    let index = convert.get_result(ctx);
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
