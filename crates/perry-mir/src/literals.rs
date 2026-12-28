//! Numeric constants and static bounds on allocation sizes.
use crate::{
    attrs::{Integral, NumericConstant, constant},
    integers::BigIntConstOp,
    intrinsics::Intrinsic,
    semantics::OperationKind,
};
use pliron::{
    builtin::{attributes::IntegerAttr, ops::ConstantOp},
    context::{Context, Ptr},
    operation::Operation,
};
pub(super) fn const_parsed_int(ctx: &Context, op: Ptr<Operation>) -> Option<NumericConstant> {
    use perry_abi::number::{Number, parse_integer};
    if OperationKind::classify(ctx, op) != OperationKind::Intrinsic(Intrinsic::ParseInt) {
        return None;
    }
    let operation = op.deref(ctx);
    let string = operation.get_operand(0).defining_op()?;
    let string = Operation::get_op::<crate::collections::StringConstOp>(string, ctx)?;
    let text = string.get_attr_perry_string_value(ctx)?;
    let radix = constant(ctx, operation.get_operand(1).defining_op()?)?;
    Some(match parse_integer(text.as_ref(), radix.number()) {
        Number::Signed(value) => NumericConstant::Signed(value),
        Number::Unsigned(value) => NumericConstant::Unsigned(value),
        Number::Float(value) => NumericConstant::Float(value.to_bits()),
    })
}

pub(super) fn integral(ctx: &Context, op: Ptr<Operation>) -> Option<Integral> {
    if let Some(parsed) = const_parsed_int(ctx, op) {
        return parsed.integer().map(Integral::Literal);
    }
    if let Some(constant) = Operation::get_op::<BigIntConstOp>(op, ctx) {
        return Some(Integral::Literal(constant.magnitude(ctx)? as i128));
    }
    let attr = Operation::get_op::<ConstantOp>(op, ctx)?.get_attr_builtin_constant_value(ctx)?;
    let number = NumericConstant::of(ctx, &**attr)?;
    if attr.is::<IntegerAttr>() {
        number.integer().map(Integral::Bound)
    } else {
        number.integral()
    }
}

pub(crate) fn literal(ctx: &Context, op: Ptr<Operation>) -> Option<u64> {
    match integral(ctx, op)? {
        Integral::Literal(value) => Some(value as u64),
        Integral::Bound(_) => None,
    }
}

pub(crate) fn bounded_buffer(service: Intrinsic, ctx: &Context, op: Ptr<Operation>) -> bool {
    use perry_abi::layout::string::StringUnit;
    let length = |index| {
        op.deref(ctx)
            .get_operand(index)
            .defining_op()
            .and_then(|length| literal(ctx, length))
    };
    match service {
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

pub(crate) fn throws_at(service: Intrinsic, ctx: &Context, op: Ptr<Operation>) -> bool {
    service.throws() && !bounded_buffer(service, ctx, op)
}
