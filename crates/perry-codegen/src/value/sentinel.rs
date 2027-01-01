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

pub(crate) fn absent_value(body: &mut Body<'_, '_>, ty: TypeHandle, kind: Absent) -> Result<Value> {
    Ok(match sentinel(body.ctx, ty, kind)? {
        Sentinel::FloatBits(bits) => {
            let bits = body.i64_const(bits);
            body.num(NumOpcode::F64ReinterpretI64, vec![bits])
        }
        Sentinel::Word(word) => body.i32_const(word),
    })
}

/// Omitted properties compare as undefined.
pub(crate) fn absence_test(
    body: &mut Body<'_, '_>,
    value: Value,
    ty: TypeHandle,
    states: Absence,
) -> Result<Value> {
    let tested = absence(body.ctx, ty).and_then(|a| a.refine(states, true));
    let mut matched = None;
    for &marker in tested.map_or(&[][..], Absence::sentinels) {
        let other = is_sentinel(body, value, ty, marker)?;
        matched = Some(match matched {
            Some(matched) => body.num(NumOpcode::I32Or, vec![matched, other]),
            None => other,
        });
    }
    Ok(matched.unwrap_or_else(|| body.i32_const(0)))
}

pub(crate) fn undefined(body: &mut Body<'_, '_>, ty: TypeHandle) -> Result<Value> {
    absent_value(body, ty, Absent::Undefined)
}

pub(crate) fn is_sentinel(
    body: &mut Body<'_, '_>,
    value: Value,
    ty: TypeHandle,
    kind: Absent,
) -> Result<Value> {
    Ok(match sentinel(body.ctx, ty, kind)? {
        Sentinel::FloatBits(bits) => {
            let value = body.num(NumOpcode::I64ReinterpretF64, vec![value]);
            let sentinel = body.i64_const(bits);
            body.num(NumOpcode::I64Eq, vec![value, sentinel])
        }
        Sentinel::Word(word) => {
            let sentinel = body.i32_const(word);
            body.num(NumOpcode::I32Eq, vec![value, sentinel])
        }
    })
}
