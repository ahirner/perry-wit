//! Scalar and tagged Math share operation selection and integer interpretation.
use crate::builder::Cursor;
use crate::runtime::Runtime;
use crate::{body::Body, repr::Carriers};
use perry_abi::layout::numeric::Integer;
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
) -> Result<Option<Carriers<Value>>> {
    let opcode = match intrinsic {
        Intrinsic::MathImul => NumOpcode::I32Mul,
        Intrinsic::BitAnd => NumOpcode::I32And,
        Intrinsic::BitOr => NumOpcode::I32Or,
        Intrinsic::BitXor | Intrinsic::BitNot => NumOpcode::I32Xor,
        Intrinsic::ShiftLeft => NumOpcode::I32Shl,
        Intrinsic::ShiftRight => NumOpcode::I32ShrS,
        Intrinsic::ShiftRightUnsigned => NumOpcode::I32ShrU,
        _ => return Ok(None),
    };
    let domain = if intrinsic == Intrinsic::ShiftRightUnsigned {
        Integer::U32
    } else {
        Integer::I32
    };
    let integer_ty: TypeHandle = perry_mir::integer_type(ctx, domain).into();
    let mut args = Vec::with_capacity(2);
    let count = op.deref(ctx).get_num_operands();
    for index in 0..count {
        args.push(crate::numeric::cast_operand(body, ctx, op, index, integer_ty)?.scalar()?);
    }
    if intrinsic == Intrinsic::BitNot {
        args.push(body.cursor.i32_const(ctx, -1));
    }
    // Wasm shifts mask their count to five bits, as JavaScript requires.
    let bits = body.cursor.num(ctx, opcode, args);
    let result_ty = op.deref(ctx).get_result(0).get_type(ctx);
    Ok(Some(crate::numeric::cast_value(
        body,
        ctx,
        Carriers::Scalar(bits),
        integer_ty,
        result_ty,
    )?))
}

pub(crate) fn numeric_intrinsic(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    intrinsic: Intrinsic,
) -> Result<Option<Carriers<Value>>> {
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
    let value = body.mapped_value(ctx, lhs)?;
    let extremum = matches!(intrinsic, Intrinsic::MathMin | Intrinsic::MathMax);
    let (float, tagged) = match value {
        Carriers::Scalar(value) => {
            if let Some(domain) = perry_mir::integer_domain(ctx, ty) {
                let result = if intrinsic == Intrinsic::MathAbs && domain.signed() {
                    let zero = body.cursor.zero(ctx, value.get_type(ctx));
                    let negative = crate::numeric::scalar_comparison(
                        &mut body.cursor,
                        ctx,
                        CompareKind::Lt,
                        ty,
                        value,
                        zero,
                    )?;
                    let magnitude =
                        crate::numeric::apply_integer_sign(&mut body.cursor, ctx, value, negative);
                    crate::numeric::normalize_integer(&mut body.cursor, ctx, magnitude, domain)
                } else if extremum {
                    let rhs = body.operand(ctx, op, 1)?;
                    let less = crate::numeric::scalar_comparison(
                        &mut body.cursor,
                        ctx,
                        CompareKind::Lt,
                        ty,
                        value,
                        rhs,
                    )?;
                    let (a, b) = if intrinsic == Intrinsic::MathMin {
                        (value, rhs)
                    } else {
                        (rhs, value)
                    };
                    body.cursor.select(ctx, less, a, b)
                } else {
                    value
                };
                return Ok(Some(Carriers::Scalar(result)));
            }
            (value, None)
        }
        Carriers::Numeric { tag, payload } => {
            if extremum {
                let rhs = op.deref(ctx).get_operand(1);
                let (rt, rp) = body.mapped_value(ctx, rhs)?.numeric()?;
                let min = body
                    .cursor
                    .i32_const(ctx, i32::from(intrinsic == Intrinsic::MathMin));
                return Ok(Some(crate::numeric::tagged_call(
                    body,
                    ctx,
                    Runtime::NumberExtremum,
                    vec![tag, payload, rt, rp, min],
                )));
            }
            if intrinsic == Intrinsic::MathAbs {
                return Ok(Some(crate::numeric::tagged_call(
                    body,
                    ctx,
                    Runtime::NumberAbs,
                    vec![tag, payload],
                )));
            }
            let float = body
                .cursor
                .num(ctx, NumOpcode::F64ReinterpretI64, vec![payload]);
            (float, Some((tag, payload)))
        }
    };
    let float = match opcode {
        Some(opcode) => {
            let operands = if extremum {
                vec![float, body.operand(ctx, op, 1)?]
            } else {
                vec![float]
            };
            body.cursor.num(ctx, opcode, operands)
        }
        None => round_half_up(&mut body.cursor, ctx, float),
    };
    let Some((tag, payload)) = tagged else {
        return Ok(Some(Carriers::Scalar(float)));
    };
    let float_bits = body
        .cursor
        .num(ctx, NumOpcode::I64ReinterpretF64, vec![float]);
    let is_float = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![tag]);
    Ok(Some(Carriers::Numeric {
        tag,
        payload: body.cursor.select(ctx, is_float, float_bits, payload),
    }))
}

/// ECMAScript rounds halves toward positive infinity while preserving the sign of zero.
fn round_half_up(cursor: &mut Cursor, ctx: &mut Context, value: Value) -> Value {
    let floor = cursor.num(ctx, NumOpcode::F64Floor, vec![value]);
    let fraction = cursor.num(ctx, NumOpcode::F64Sub, vec![value, floor]);
    let half = cursor.f64_const(ctx, 0.5);
    let up = cursor.num(ctx, NumOpcode::F64Ge, vec![fraction, half]);
    let one = cursor.f64_const(ctx, 1.0);
    let next = cursor.num(ctx, NumOpcode::F64Add, vec![floor, one]);
    let rounded = cursor.select(ctx, up, next, floor);
    cursor.num(ctx, NumOpcode::F64Copysign, vec![rounded, value])
}
