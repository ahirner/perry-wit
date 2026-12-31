//! Represent and test absence in a Wasm value.

use crate::{emit::Body, repr::repr};
use perry_abi::layout::descriptor::{Absent, Sentinel};
use perry_mir::{Absence, absence};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{context::Context, r#type::TypeHandle, value::Value};
use pliron_wasm::attrs::NumOpcode;

pub(crate) fn sentinel(ctx: &Context, ty: TypeHandle, kind: Absent) -> Result<Sentinel> {
    kind.bits(repr(ctx, ty)?)
        .ok_or_else(|| Diagnostic::internal("optional fixed-width integer has no representation"))
}

pub(crate) fn absent_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    kind: Absent,
) -> Result<Value> {
    Ok(match sentinel(ctx, ty, kind)? {
        Sentinel::FloatBits(bits) => {
            let bits = body.cursor.i64_const(ctx, bits);
            body.cursor
                .num(ctx, NumOpcode::F64ReinterpretI64, vec![bits])
        }
        Sentinel::Word(word) => body.cursor.i32_const(ctx, word),
    })
}

/// Omitted properties compare as undefined.
pub(crate) fn absence_test(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
    ty: TypeHandle,
    states: Absence,
) -> Result<Value> {
    let tested = absence(ctx, ty).and_then(|a| a.refine(states, true));
    let mut matched = None;
    for &marker in tested.map_or(&[][..], Absence::sentinels) {
        let other = is_sentinel(body, ctx, value, ty, marker)?;
        matched = Some(match matched {
            Some(matched) => body.cursor.num(ctx, NumOpcode::I32Or, vec![matched, other]),
            None => other,
        });
    }
    Ok(matched.unwrap_or_else(|| body.cursor.i32_const(ctx, 0)))
}

pub(crate) fn undefined(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
) -> Result<Value> {
    absent_value(body, ctx, ty, Absent::Undefined)
}

pub(crate) fn is_sentinel(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    value: Value,
    ty: TypeHandle,
    kind: Absent,
) -> Result<Value> {
    Ok(match sentinel(ctx, ty, kind)? {
        Sentinel::FloatBits(bits) => {
            let value = body
                .cursor
                .num(ctx, NumOpcode::I64ReinterpretF64, vec![value]);
            let sentinel = body.cursor.i64_const(ctx, bits);
            body.cursor
                .num(ctx, NumOpcode::I64Eq, vec![value, sentinel])
        }
        Sentinel::Word(word) => {
            let sentinel = body.cursor.i32_const(ctx, word);
            body.cursor
                .num(ctx, NumOpcode::I32Eq, vec![value, sentinel])
        }
    })
}
