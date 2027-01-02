//! Exact 64-bit integer lifting and lowering across the canonical ABI boundary.
use super::*;
use crate::value::numeric;
use perry_abi::layout::bigint;

pub(super) fn lower_integer(
    body: &mut Body<'_, '_>,
    signed: bool,
    mir: TypeHandle,
    value: Value,
) -> Result<Value> {
    ensure_diag!(
        mir.deref(body.ctx).is::<perry_mir::BigIntType>(),
        codes::CONTRACT_MISMATCH,
        "WIT 64-bit integers require TypeScript bigint"
    );
    let magnitude = body.load(MemKind::I64, value, bigint::MAGNITUDE);
    let negative = body.load(MemKind::I32, value, bigint::NEGATIVE);
    let invalid = if signed {
        let max_positive = body.i64_const(i64::MAX as u64);
        let max_negative = body.i64_const(i64::MIN as u64);
        let limit = body.select(negative, max_negative, max_positive);
        body.num(NumOpcode::I64GtU, vec![magnitude, limit])
    } else {
        negative
    };
    let extra_len = body.load(MemKind::I32, value, bigint::EXTRA_LEN);
    let invalid = body.num(NumOpcode::I32Or, vec![invalid, extra_len]);
    // An invalid canonical value cannot cross the boundary. Compiled bigint arithmetic
    // remains outside the transport domain, so overflow is never silently truncated.
    trap_if(body, invalid);
    Ok(numeric::apply_integer_sign(body, magnitude, negative))
}

/// Trap when a 64-bit `raw` value crosses to the other signedness with its top bit set:
/// that value is out of range either way, so a register-held bigint is checked like a heap one.
pub(super) fn check_integer_signedness(body: &mut Body<'_, '_>, raw: Value) {
    let zero = body.i64_const(0);
    let outside = body.num(NumOpcode::I64LtS, vec![raw, zero]);
    trap_if(body, outside);
}

/// Continue only when `condition` is false; otherwise trap.
pub(crate) fn trap_if(body: &mut Body<'_, '_>, condition: Value) {
    let valid = body.enter_if(condition);
    body.trap();
    body.block = valid;
}
