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
    context::Ptr,
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};

/// Lower an optional-value operation, returning `false` for other operations.
pub(crate) fn optional_op(body: &mut Body<'_, '_>, op: Ptr<Operation>) -> Result<bool> {
    if let Some(kind) = stored_absence(body.ctx, op) {
        let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        let value = sentinel::absent_value(body, ty, kind)?;
        body.define(op, value);
        return Ok(true);
    }
    if perry_mir::is_any::<(WrapOp, AggregateViewOp, OptionalCastOp, UnwrapOp)>(body.ctx, op) {
        let mir = op.deref(body.ctx).get_operand(0);
        let value = body.mapped(mir)?;
        if Operation::is_op::<OptionalCastOp>(op, body.ctx) {
            let target = op.deref(body.ctx).get_result(0).get_type(body.ctx);
            check_optional_cast(body, value, mir.get_type(body.ctx), target)?;
        } else if Operation::is_op::<UnwrapOp>(op, body.ctx) && perry_mir::may_throw(body.ctx, op) {
            let absent =
                sentinel::absence_test(body, value, mir.get_type(body.ctx), Absence::Both)?;
            exceptions::throw_if(body, absent, ErrorKind::TypeError);
        }
        body.define(op, value);
        return Ok(true);
    }
    if let Some(test) = Operation::get_op::<IsAbsentOp>(op, body.ctx) {
        let mir = op.deref(body.ctx).get_operand(0);
        let value = body.mapped(mir)?;
        let result =
            sentinel::absence_test(body, value, mir.get_type(body.ctx), test.states(body.ctx))?;
        body.define(op, result);
        return Ok(true);
    }
    let text = Operation::is_op::<ToStringOp>(op, body.ctx);
    if text || Operation::is_op::<ToNumberOp>(op, body.ctx) {
        let mir = op.deref(body.ctx).get_operand(0);
        let value = body.mapped(mir)?;
        let ty = mir.get_type(body.ctx);
        let mut result = value;
        if let Some(states) = absence(body.ctx, ty) {
            for &marker in states.sentinels() {
                let matched = sentinel::is_sentinel(body, value, ty, marker)?;
                let converted = if text {
                    let address = body.state.data.string(marker.text());
                    body.i32_const(address as i32)
                } else {
                    body.f64_const(marker.number())
                };
                result = body.select(matched, converted, result);
            }
        }
        body.define(op, result);
        return Ok(true);
    }
    Ok(false)
}

pub(crate) fn read_slot(body: &mut Body<'_, '_>, ty: TypeHandle, value: Value) -> Result<Value> {
    if !perry_mir::admits_undefined(body.ctx, ty) {
        return Ok(value);
    }
    let omitted = sentinel::is_sentinel(body, value, ty, Absent::Omitted)?;
    let undefined = sentinel::absent_value(body, ty, Absent::Undefined)?;
    Ok(body.select(omitted, undefined, value))
}

/// Throw a `TypeError` when `value` holds an absence `source` admits but `target` does
/// not. Both types share a representation, so the value itself is reused unchanged.
pub(crate) fn check_optional_cast(
    body: &mut Body<'_, '_>,
    value: Value,
    source: TypeHandle,
    target: TypeHandle,
) -> Result<()> {
    let from = absence(body.ctx, source)
        .ok_or_else(|| Diagnostic::internal("optional cast from a non-optional type"))?;
    let to = absence(body.ctx, target)
        .ok_or_else(|| Diagnostic::internal("optional cast to a non-optional type"))?;
    if let Some(rejected) = from.refine(to, false) {
        let test = sentinel::absence_test(body, value, source, rejected)?;
        exceptions::throw_if(body, test, ErrorKind::TypeError);
    }
    Ok(())
}
