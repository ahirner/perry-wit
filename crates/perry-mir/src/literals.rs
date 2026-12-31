//! Exact numeric literals and the buffer sizes they justify.
use crate::{
    Intrinsic,
    attrs::{Integral, number_literal},
    contracts::OperationKind,
    integers::BigIntConstOp,
};
use pliron::{
    builtin::{attributes::IntegerAttr, ops::ConstantOp},
    context::{Context, Ptr},
    operation::Operation,
};

pub(crate) fn const_parsed_int(ctx: &Context, op: Ptr<Operation>) -> Option<f64> {
    use perry_abi::number::parse_integer;
    if !Operation::is_op::<crate::IntrinsicOp>(op, ctx)
        || OperationKind::classify(ctx, op) != OperationKind::Intrinsic(Intrinsic::ParseInt)
    {
        return None;
    }
    let operation = op.deref(ctx);
    let string = operation.get_operand(0).defining_op()?;
    let string = Operation::get_op::<crate::collections::StringConstOp>(string, ctx)?;
    let text = string.get_attr_perry_string_value(ctx)?;
    let radix = number_literal(ctx, operation.get_operand(1).defining_op()?)?;
    Some(parse_integer(text.as_ref(), radix))
}

pub(crate) fn integral(ctx: &Context, op: Ptr<Operation>) -> Option<Integral> {
    if let Some(parsed) = const_parsed_int(ctx, op) {
        return Integral::of_number(parsed);
    }
    if let Some(constant) = Operation::get_op::<BigIntConstOp>(op, ctx) {
        return Some(Integral::Literal(constant.magnitude(ctx)? as i128));
    }
    let attr = Operation::get_op::<ConstantOp>(op, ctx)?.get_attr_builtin_constant_value(ctx)?;
    match Integral::of(ctx, &**attr)? {
        Integral::Literal(value) if attr.is::<IntegerAttr>() => Some(Integral::Bound(value)),
        integral => Some(integral),
    }
}

pub(crate) fn literal(ctx: &Context, op: Ptr<Operation>) -> Option<u64> {
    match integral(ctx, op)? {
        Integral::Literal(value) => Some(value as u64),
        Integral::Bound(_) => None,
    }
}

pub(crate) fn bounded_buffer(intrinsic: Intrinsic, ctx: &Context, op: Ptr<Operation>) -> bool {
    use perry_abi::layout::string::StringUnit;
    let length = |index| {
        op.deref(ctx)
            .get_operand(index)
            .defining_op()
            .and_then(|length| literal(ctx, length))
    };
    match intrinsic {
        Intrinsic::BytesNew => length(0)
            .and_then(|n| perry_abi::layout::typed_array_bytes(n, 1))
            .is_some(),
        Intrinsic::StringPadStart | Intrinsic::StringPadEnd => length(1).is_some_and(|n| {
            StringUnit::Bytes.extend(0, n, 4).is_some()
                && StringUnit::Utf16.extend(0, n, 2).is_some()
        }),
        _ => false,
    }
}

pub(crate) fn throws_at(intrinsic: Intrinsic, ctx: &Context, op: Ptr<Operation>) -> bool {
    intrinsic.throws() && !bounded_buffer(intrinsic, ctx, op)
}
