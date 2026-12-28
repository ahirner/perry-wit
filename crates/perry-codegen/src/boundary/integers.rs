//! Exact 64-bit integer lifting and lowering across the canonical ABI boundary.
use super::*;
use crate::builder::Cursor;
use perry_abi::layout::bigint;

pub(super) fn lower_integer(
    cursor: &mut Cursor,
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
    let magnitude = cursor.load(ctx, MemKind::I64, value, bigint::MAGNITUDE);
    let negative = cursor.load(ctx, MemKind::I32, value, bigint::NEGATIVE);
    let invalid = if signed {
        let max_positive = cursor.i64_const(ctx, i64::MAX as u64);
        let max_negative = cursor.i64_const(ctx, i64::MIN as u64);
        let limit = cursor.select(ctx, negative, max_negative, max_positive);
        cursor.num(ctx, NumOpcode::I64GtU, vec![magnitude, limit])
    } else {
        negative
    };
    let extra_len = cursor.load(ctx, MemKind::I32, value, bigint::EXTRA_LEN);
    let invalid = cursor.num(ctx, NumOpcode::I32Or, vec![invalid, extra_len]);
    // An invalid canonical value cannot cross the boundary. Compiled bigint arithmetic
    // remains outside the transport domain, so overflow is never silently truncated.
    trap_if(cursor, ctx, invalid);
    Ok(crate::numeric::apply_integer_sign(
        cursor, ctx, magnitude, negative,
    ))
}

/// Trap when a 64-bit `raw` value crosses to the other signedness with its top bit set:
/// that value is out of range either way, so a register-held bigint is checked like a heap one.
pub(super) fn check_integer_signedness(cursor: &mut Cursor, ctx: &mut Context, raw: Value) {
    let zero = cursor.i64_const(ctx, 0);
    let outside = cursor.num(ctx, NumOpcode::I64LtS, vec![raw, zero]);
    trap_if(cursor, ctx, outside);
}

/// Continue only when `condition` is false; otherwise trap.
pub(super) fn trap_if(cursor: &mut Cursor, ctx: &mut Context, condition: Value) {
    let valid = cursor.enter_if(ctx, condition);
    cursor.trap(ctx);
    cursor.block = valid;
}
