//! Optional values: the `undefined` and `null` sentinels of each representation, absence
//! tests and the optional ops.
use crate::{
    emit::Body,
    value::{exceptions, sentinel},
};
use perry_abi::layout::descriptor::Absent;
use perry_mir::{
    Absence, AggregateViewOp, ErrorKind, IsAbsentOp, OptionalCastOp, ToNumberOp, ToStringOp,
    UnwrapOp, WrapOp, absence, stored_absence,
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};

/// Lower an optional-value operation, returning `false` for other operations.
pub(crate) fn optional_op(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
) -> Result<bool> {
    if let Some(kind) = stored_absence(ctx, op) {
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let value = sentinel::absent_value(body, ctx, ty, kind)?;
        body.define(ctx, op, value);
        return Ok(true);
    }
    if perry_mir::is_any::<(WrapOp, AggregateViewOp, OptionalCastOp, UnwrapOp)>(ctx, op) {
        let mir = op.deref(ctx).get_operand(0);
        let value = body.mapped(ctx, mir)?;
        if Operation::is_op::<OptionalCastOp>(op, ctx) {
            let target = op.deref(ctx).get_result(0).get_type(ctx);
            check_optional_cast(body, ctx, value, mir.get_type(ctx), target)?;
        } else if Operation::is_op::<UnwrapOp>(op, ctx) && perry_mir::may_throw(ctx, op) {
            let absent =
                sentinel::absence_test(body, ctx, value, mir.get_type(ctx), Absence::Both)?;
            exceptions::throw_if(body, ctx, absent, ErrorKind::TypeError);
        }
        body.define(ctx, op, value);
        return Ok(true);
    }
    if let Some(test) = Operation::get_op::<IsAbsentOp>(op, ctx) {
        let mir = op.deref(ctx).get_operand(0);
        let value = body.mapped(ctx, mir)?;
        let result = sentinel::absence_test(body, ctx, value, mir.get_type(ctx), test.states(ctx))?;
        body.define(ctx, op, result);
        return Ok(true);
    }
    let text = Operation::is_op::<ToStringOp>(op, ctx);
    if text || Operation::is_op::<ToNumberOp>(op, ctx) {
        let mir = op.deref(ctx).get_operand(0);
        let value = body.mapped(ctx, mir)?;
        let ty = mir.get_type(ctx);
        let mut result = value;
        if let Some(states) = absence(ctx, ty) {
            for &marker in states.sentinels() {
                let matched = sentinel::is_sentinel(body, ctx, value, ty, marker)?;
                let converted = if text {
                    let address = body.state.data.string(marker.text());
                    body.cursor.i32_const(ctx, address as i32)
                } else {
                    body.cursor.f64_const(ctx, marker.number())
                };
                result = body.cursor.select(ctx, matched, converted, result);
            }
        }
        body.define(ctx, op, result);
        return Ok(true);
    }
    Ok(false)
}

pub(crate) fn read_slot(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    value: Value,
) -> Result<Value> {
    if !perry_mir::admits_undefined(ctx, ty) {
        return Ok(value);
    }
    let omitted = sentinel::is_sentinel(body, ctx, value, ty, Absent::Omitted)?;
    let undefined = sentinel::absent_value(body, ctx, ty, Absent::Undefined)?;
    Ok(body.cursor.select(ctx, omitted, undefined, value))
}

/// Throw a `TypeError` when `value` holds an absence `source` admits but `target` does
/// not. Both types share a representation, so the value itself is reused unchanged.
pub(crate) fn check_optional_cast(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
    source: TypeHandle,
    target: TypeHandle,
) -> Result<()> {
    let from = absence(ctx, source)
        .ok_or_else(|| Diagnostic::internal("optional cast from a non-optional type"))?;
    let to = absence(ctx, target)
        .ok_or_else(|| Diagnostic::internal("optional cast to a non-optional type"))?;
    if let Some(rejected) = from.refine(to, false) {
        let test = sentinel::absence_test(body, ctx, value, source, rejected)?;
        exceptions::throw_if(body, ctx, test, ErrorKind::TypeError);
    }
    Ok(())
}
