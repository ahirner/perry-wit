use crate::{emit::Body, value::numeric};
use perry_mir::{CompareKind, Intrinsic};
use perry_wit_diagnostics::Result;
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_wasm::attrs::NumOpcode;

pub(crate) fn bitwise_intrinsic(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    intrinsic: Intrinsic,
) -> Result<Option<Value>> {
    let Some((operator, domain)) = intrinsic.word_operator() else {
        return Ok(None);
    };
    let integer_ty: TypeHandle = perry_mir::integer_type(ctx, domain).into();
    let mut args = Vec::with_capacity(2);
    let count = op.deref(ctx).get_num_operands();
    for index in 0..count {
        args.push(numeric::cast_operand(body, ctx, op, index, integer_ty)?);
    }
    if intrinsic == Intrinsic::BitNot {
        args.push(body.cursor.i32_const(ctx, -1));
    }
    // Wasm shifts mask their count to five bits, as JavaScript requires.
    let bits = body
        .cursor
        .num(ctx, super::register_opcode(operator, domain), args);
    let result_ty = op.deref(ctx).get_result(0).get_type(ctx);
    Ok(Some(numeric::numeric_cast(
        body, ctx, bits, integer_ty, result_ty,
    )?))
}

pub(crate) fn numeric_intrinsic(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    intrinsic: Intrinsic,
) -> Result<Option<Value>> {
    let opcode = match intrinsic {
        Intrinsic::MathFloor => Some(NumOpcode::F64Floor),
        Intrinsic::MathCeil => Some(NumOpcode::F64Ceil),
        Intrinsic::MathTrunc => Some(NumOpcode::F64Trunc),
        Intrinsic::MathAbs => Some(NumOpcode::F64Abs),
        Intrinsic::MathMin => Some(NumOpcode::F64Min),
        Intrinsic::MathMax => Some(NumOpcode::F64Max),
        Intrinsic::MathRound => None,
        _ => return Ok(None),
    };
    let ty = op.deref(ctx).get_result(0).get_type(ctx);
    let lhs = op.deref(ctx).get_operand(0);
    let value = body.mapped(ctx, lhs)?;
    let extremum = matches!(intrinsic, Intrinsic::MathMin | Intrinsic::MathMax);
    if let Some(domain) = perry_mir::integer_domain(ctx, ty) {
        return Ok(Some(
            if intrinsic == Intrinsic::MathAbs && domain.signed() {
                let zero = body.cursor.zero(ctx, value.get_type(ctx));
                let negative =
                    numeric::scalar_comparison(body, ctx, CompareKind::Lt, ty, value, zero)?;
                let magnitude = numeric::apply_integer_sign(body, ctx, value, negative);
                numeric::normalize_integer(body, ctx, magnitude, domain)
            } else if extremum {
                let rhs = body.operand(ctx, op, 1)?;
                let less = numeric::scalar_comparison(body, ctx, CompareKind::Lt, ty, value, rhs)?;
                let (a, b) = if intrinsic == Intrinsic::MathMin {
                    (value, rhs)
                } else {
                    (rhs, value)
                };
                body.cursor.select(ctx, less, a, b)
            } else {
                value
            },
        ));
    }
    Ok(Some(match opcode {
        Some(opcode) => {
            let operands = if extremum {
                vec![value, body.operand(ctx, op, 1)?]
            } else {
                vec![value]
            };
            body.cursor.num(ctx, opcode, operands)
        }
        None => round_half_up(body, ctx, value),
    }))
}

/// ECMAScript rounds halves toward positive infinity while preserving the sign of zero.
fn round_half_up(body: &mut Body<'_, '_>, ctx: &mut Context, value: Value) -> Value {
    let floor = body.cursor.num(ctx, NumOpcode::F64Floor, vec![value]);
    let fraction = body.cursor.num(ctx, NumOpcode::F64Sub, vec![value, floor]);
    let half = body.cursor.f64_const(ctx, 0.5);
    let up = body.cursor.num(ctx, NumOpcode::F64Ge, vec![fraction, half]);
    let one = body.cursor.f64_const(ctx, 1.0);
    let next = body.cursor.num(ctx, NumOpcode::F64Add, vec![floor, one]);
    let rounded = body.cursor.select(ctx, up, next, floor);
    body.cursor
        .num(ctx, NumOpcode::F64Copysign, vec![rounded, value])
}
