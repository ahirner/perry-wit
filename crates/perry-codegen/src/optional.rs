//! Optional values: the `undefined` and `null` sentinels of each representation, absence
//! tests and the optional ops.
use crate::{body::Body, repr::Carriers};
use perry_abi::layout::{descriptor::Absent, numeric};
use perry_mir::{
    Absence, AggregateViewOp, ErrorKind, IsAbsentOp, OptionalCastOp, PlironResultExt, ToNumberOp,
    ToStringOp, UnwrapOp, WrapOp, absence,
    movement::{Control, Machine, Operation as Movement, Payload, Write},
    stored_absence,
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
    if let Some(map) = Operation::get_op::<perry_mir::OptionalMapOp>(op, ctx) {
        let v = op.deref(ctx).get_operand(0);
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let result = map_value(body, ctx, v, ty, map.payload(ctx))?;
        body.define_value(ctx, op, result);
        return Ok(true);
    }
    if let Some(kind) = stored_absence(ctx, op) {
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let value = crate::sentinel::absent_value(&mut body.cursor, ctx, ty, kind)?;
        body.define_value(ctx, op, value);
        return Ok(true);
    }
    if perry_mir::is_any::<(WrapOp, AggregateViewOp, OptionalCastOp, UnwrapOp)>(ctx, op) {
        let mir = op.deref(ctx).get_operand(0);
        let value = body.mapped_value(ctx, mir)?;
        if Operation::is_op::<OptionalCastOp>(op, ctx) {
            let target = op.deref(ctx).get_result(0).get_type(ctx);
            check_optional_cast(body, ctx, value, mir.get_type(ctx), target)?;
        } else if Operation::is_op::<UnwrapOp>(op, ctx) && perry_mir::may_throw(ctx, op) {
            let absent = crate::sentinel::absence_test(
                &mut body.cursor,
                ctx,
                value,
                mir.get_type(ctx),
                Absence::Both,
            )?;
            crate::exceptions::throw_if(body, ctx, absent, ErrorKind::TypeError);
        }
        body.define_value(ctx, op, value);
        return Ok(true);
    }
    if let Some(test) = Operation::get_op::<IsAbsentOp>(op, ctx) {
        let mir = op.deref(ctx).get_operand(0);
        let value = body.mapped_value(ctx, mir)?;
        let result = crate::sentinel::absence_test(
            &mut body.cursor,
            ctx,
            value,
            mir.get_type(ctx),
            test.states(ctx),
        )?;
        body.define(ctx, op, result);
        return Ok(true);
    }
    let text = Operation::is_op::<ToStringOp>(op, ctx);
    if text || Operation::is_op::<ToNumberOp>(op, ctx) {
        let mir = op.deref(ctx).get_operand(0);
        let value = body.mapped_value(ctx, mir)?;
        let ty = mir.get_type(ctx);
        let mut result = value;
        if let Some(states) = absence(ctx, ty) {
            for &marker in states.sentinels() {
                let matched =
                    crate::sentinel::is_sentinel(&mut body.cursor, ctx, value, ty, marker)?;
                let converted = if text {
                    let address = body.state.data.string(marker.text());
                    Carriers::Scalar(body.cursor.i32_const(ctx, address as i32))
                } else {
                    let n = marker.number();
                    match value {
                        Carriers::Scalar(_) => Carriers::Scalar(body.cursor.f64_const(ctx, n)),
                        Carriers::Numeric { .. } => Carriers::Numeric {
                            tag: body.cursor.i32_const(ctx, numeric::FLOAT),
                            payload: body.cursor.i64_const(ctx, n.to_bits()),
                        },
                    }
                };
                result = crate::slots::select_carriers(
                    &mut body.cursor,
                    ctx,
                    matched,
                    converted,
                    result,
                )?;
            }
        }
        body.define_value(ctx, op, result);
        return Ok(true);
    }
    Ok(false)
}

/// Throw a `TypeError` when `value` holds an absence `source` admits but `target` does
/// not. Both types share a representation, so the value itself is reused unchanged.
pub(crate) fn check_optional_cast(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Carriers<Value>,
    source: TypeHandle,
    target: TypeHandle,
) -> Result<()> {
    let from = absence(ctx, source)
        .ok_or_else(|| Diagnostic::internal("optional cast from a non-optional type"))?;
    let to = absence(ctx, target)
        .ok_or_else(|| Diagnostic::internal("optional cast to a non-optional type"))?;
    if let Some(rejected) = from.refine(to, false) {
        let test = crate::sentinel::absence_test(&mut body.cursor, ctx, value, source, rejected)?;
        crate::exceptions::throw_if(body, ctx, test, ErrorKind::TypeError);
    }
    Ok(())
}

fn map_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    v: Value,
    target: TypeHandle,
    payload: Payload,
) -> Result<Carriers<Value>> {
    let source = v.get_type(ctx);
    let value = body.mapped_value(ctx, v)?;
    let states =
        absence(ctx, source).ok_or_else(|| Diagnostic::internal("mapping a required value"))?;
    let outputs = crate::values::carriers(ctx, target)?;
    let join = body.cursor.new_block(ctx, outputs.iter().collect());
    let from = perry_mir::present_type(ctx, source);
    let into = perry_mir::present_type(ctx, target);
    let writer = Mapping {
        body,
        ctx,
        source,
        join,
        outputs,
    };
    payload.emit_optional(writer, Ok(value), states, from, into, target)
}

struct Mapping<'a, 's, 'e> {
    body: &'a mut Body<'s, 'e>,
    ctx: &'a mut Context,
    source: TypeHandle,
    join: Ptr<pliron::basic_block::BasicBlock>,
    outputs: Carriers<TypeHandle>,
}

impl Control for Mapping<'_, '_, '_> {
    fn guard(
        &mut self,
        v: Self::Value,
        test: Absent,
        translated: Absent,
        target: TypeHandle,
    ) -> Self::Value {
        let v = v?;
        let cursor = &mut self.body.cursor;
        let test = crate::sentinel::is_sentinel(cursor, self.ctx, v, self.source, test)?;
        let marker = crate::sentinel::absent_value(cursor, self.ctx, target, translated)?;
        cursor.br_if(self.ctx, test, (self.join, marker.iter().collect()));
        Ok(v)
    }

    fn close(self, v: Self::Value, _target: TypeHandle, present: bool) -> Self::Value {
        let v = v?;
        let cursor = &mut self.body.cursor;
        if present {
            cursor.br(self.ctx, self.join, v.iter().collect());
        } else {
            cursor.trap(self.ctx);
        }
        cursor.block = self.join;
        let mut i = 0;
        Ok(self.outputs.map(|_| {
            let v = self.join.deref(self.ctx).get_argument(i);
            i += 1;
            v
        }))
    }
}

impl Machine for Mapping<'_, '_, '_> {
    type Table = Context;
}

impl Write for Mapping<'_, '_, '_> {
    type Value = Result<Carriers<Value>>;
    fn layouts(&self) -> &Context {
        self.ctx
    }

    fn apply(&mut self, op: Movement, v: Self::Value) -> Self::Value {
        let v = v?;
        let body = &mut *self.body;
        let ctx = &mut *self.ctx;
        let from = perry_mir::present_type(ctx, self.source);
        match op {
            Movement::Apply(Payload::View, _) | Movement::Extend(_) | Movement::Wrap(_) => Ok(v),
            Movement::Apply(Payload::Number, t) | Movement::Integer(t) => {
                crate::numeric::cast_value(body, ctx, v, from, t)
            }
            Movement::Apply(Payload::Boxed, _) => {
                crate::json::encode(body, ctx, from, v, crate::runtime::Runtime::StdJsonBox)
                    .map(Carriers::Scalar)
            }
            Movement::Apply(Payload::Inject { case: i, .. }, t) => {
                let (tag, payload) =
                    perry_mir::variant_layout(ctx, t).to_diag(ctx)?.cases()[i].clone();
                let ty = payload.ok_or_else(|| Diagnostic::internal("empty union arm"))?;
                Ok(Carriers::Scalar(crate::variants::variant_new(
                    body,
                    ctx,
                    &tag,
                    Some((ty, v.scalar()?)),
                )?))
            }
            Movement::Apply(Payload::Empty | Payload::Keep, _)
            | Movement::Open(..)
            | Movement::Map(_) => Err(Diagnostic::internal("invalid optional payload movement")),
        }
    }
}
