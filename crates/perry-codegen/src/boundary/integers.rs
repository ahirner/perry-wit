//! Exact 64-bit integer lifting and lowering across the canonical ABI boundary.
use super::*;
use crate::value::numeric;
use perry_abi::layout::bigint;

pub(super) fn lower_integer(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    signed: bool,
    mir: TypeHandle,
    value: Value,
) -> Result<Value> {
    ensure_diag!(
        mir.deref(ctx).is::<perry_mir::BigIntType>(),
        codes::CONTRACT_MISMATCH,
        "WIT 64-bit integers require TypeScript bigint"
    );
    let magnitude = body
        .cursor
        .load(ctx, MemKind::I64, value, bigint::MAGNITUDE);
    let negative = body.cursor.load(ctx, MemKind::I32, value, bigint::NEGATIVE);
    let invalid = if signed {
        let max_positive = body.cursor.i64_const(ctx, i64::MAX as u64);
        let max_negative = body.cursor.i64_const(ctx, i64::MIN as u64);
        let limit = body
            .cursor
            .select(ctx, negative, max_negative, max_positive);
        body.cursor
            .num(ctx, NumOpcode::I64GtU, vec![magnitude, limit])
    } else {
        negative
    };
    let extra_len = body
        .cursor
        .load(ctx, MemKind::I32, value, bigint::EXTRA_LEN);
    let invalid = body
        .cursor
        .num(ctx, NumOpcode::I32Or, vec![invalid, extra_len]);
    // An invalid canonical value cannot cross the boundary. Compiled bigint arithmetic
    // remains outside the transport domain, so overflow is never silently truncated.
    trap_if(body, ctx, invalid);
    Ok(numeric::apply_integer_sign(body, ctx, magnitude, negative))
}

/// Trap when a 64-bit `raw` value crosses to the other signedness with its top bit set:
/// that value is out of range either way, so a register-held bigint is checked like a heap one.
pub(super) fn check_integer_signedness(body: &mut Body<'_, '_>, ctx: &mut Context, raw: Value) {
    let zero = body.cursor.i64_const(ctx, 0);
    let outside = body.cursor.num(ctx, NumOpcode::I64LtS, vec![raw, zero]);
    trap_if(body, ctx, outside);
}

/// Continue only when `condition` is false; otherwise trap.
pub(super) fn trap_if(body: &mut Body<'_, '_>, ctx: &mut Context, condition: Value) {
    let valid = body.cursor.enter_if(ctx, condition);
    body.cursor.trap(ctx);
    body.cursor.block = valid;
}
