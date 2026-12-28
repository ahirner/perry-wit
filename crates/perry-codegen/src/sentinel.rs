//! Absence values and tests in the chosen physical representation.
use crate::builder::Cursor;
use crate::repr::{Carriers, repr};
use perry_abi::layout::descriptor::{Absent, Sentinel};
use perry_mir::{Absence, absence};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{context::Context, r#type::TypeHandle, value::Value};
use pliron_wasm::attrs::NumOpcode;

fn sentinel(ctx: &Context, ty: TypeHandle, kind: Absent) -> Result<Sentinel> {
    kind.bits(repr(ctx, ty)?)
        .ok_or_else(|| Diagnostic::internal("optional fixed-width integer has no representation"))
}

pub(crate) fn absent_value(
    cursor: &mut Cursor,
    ctx: &mut Context,
    ty: TypeHandle,
    kind: Absent,
) -> Result<Carriers<Value>> {
    Ok(match sentinel(ctx, ty, kind)? {
        Sentinel::Tag(tag) => Carriers::Numeric {
            tag: cursor.i32_const(ctx, tag),
            payload: cursor.i64_const(ctx, 0),
        },
        Sentinel::FloatBits(bits) => {
            let bits = cursor.i64_const(ctx, bits);
            Carriers::Scalar(cursor.num(ctx, NumOpcode::F64ReinterpretI64, vec![bits]))
        }
        Sentinel::Word(word) => Carriers::Scalar(cursor.i32_const(ctx, word)),
    })
}

/// Omitted properties compare as undefined.
pub(crate) fn absence_test(
    cursor: &mut Cursor,
    ctx: &mut Context,
    value: impl Into<Carriers<Value>>,
    ty: TypeHandle,
    states: Absence,
) -> Result<Value> {
    let Some(test) = absence(ctx, ty).and_then(|a| a.refine(states, true)) else {
        return Ok(cursor.i32_const(ctx, 0));
    };
    let value = value.into();
    let (&first, rest) = test
        .sentinels()
        .split_first()
        .expect("nonempty absence states");
    let mut matched = is_sentinel(cursor, ctx, value, ty, first)?;
    for &marker in rest {
        let other = is_sentinel(cursor, ctx, value, ty, marker)?;
        matched = cursor.num(ctx, NumOpcode::I32Or, vec![matched, other]);
    }
    Ok(matched)
}

pub(crate) fn undefined(cursor: &mut Cursor, ctx: &mut Context, ty: TypeHandle) -> Result<Value> {
    absent_value(cursor, ctx, ty, Absent::Undefined)?.scalar()
}

pub(crate) fn is_sentinel(
    cursor: &mut Cursor,
    ctx: &mut Context,
    value: Carriers<Value>,
    ty: TypeHandle,
    kind: Absent,
) -> Result<Value> {
    let value = match value {
        Carriers::Numeric { tag, .. } => tag,
        Carriers::Scalar(value) => value,
    };
    Ok(match sentinel(ctx, ty, kind)? {
        Sentinel::FloatBits(bits) => {
            let value = cursor.num(ctx, NumOpcode::I64ReinterpretF64, vec![value]);
            let sentinel = cursor.i64_const(ctx, bits);
            cursor.num(ctx, NumOpcode::I64Eq, vec![value, sentinel])
        }
        Sentinel::Word(word) | Sentinel::Tag(word) => {
            let sentinel = cursor.i32_const(ctx, word);
            cursor.num(ctx, NumOpcode::I32Eq, vec![value, sentinel])
        }
    })
}
