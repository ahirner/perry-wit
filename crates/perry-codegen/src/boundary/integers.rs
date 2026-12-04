//! Exact 64-bit integer lifting and lowering across the canonical ABI boundary.
use super::*;
use perry_abi::layout::bigint;

impl FunctionLowering<'_, '_> {
    pub(crate) fn lift_integer(
        &mut self,
        ctx: &mut Context,
        signed: bool,
        mir: TypeHandle,
        raw: Value,
    ) -> Result<Value> {
        ensure_diag!(
            mir.deref(ctx).is::<perry_mir::BigIntType>(),
            codes::CONTRACT_MISMATCH,
            "WIT 64-bit integers require TypeScript bigint; use Number(value) for an explicit lossy conversion"
        );
        let zero = self.i64_const(ctx, 0);
        let negative = if signed {
            self.num(ctx, NumOpcode::I64LtS, vec![raw, zero])
        } else {
            self.i32_const(ctx, 0)
        };
        let inverted = self.num(ctx, NumOpcode::I64Sub, vec![zero, raw]);
        let magnitude = self.select(ctx, negative, inverted, raw);
        let size = self.i32_const(ctx, bigint::SIZE as i32);
        let value = self.alloc(ctx, size);
        self.store(ctx, MemKind::I64, value, bigint::MAGNITUDE, magnitude);
        self.store(ctx, MemKind::I32, value, bigint::NEGATIVE, negative);
        let extra_len = self.i32_const(ctx, 0);
        self.store(ctx, MemKind::I32, value, bigint::EXTRA_LEN, extra_len);
        Ok(value)
    }

    pub(super) fn lower_integer(
        &mut self,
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
        let magnitude = self.load(ctx, MemKind::I64, value, bigint::MAGNITUDE);
        let negative = self.load(ctx, MemKind::I32, value, bigint::NEGATIVE);
        let invalid = if signed {
            let max_positive = self.i64_const(ctx, i64::MAX as u64);
            let max_negative = self.i64_const(ctx, i64::MIN as u64);
            let limit = self.select(ctx, negative, max_negative, max_positive);
            self.num(ctx, NumOpcode::I64GtU, vec![magnitude, limit])
        } else {
            negative
        };
        let extra_len = self.load(ctx, MemKind::I32, value, bigint::EXTRA_LEN);
        let invalid = self.num(ctx, NumOpcode::I32Or, vec![invalid, extra_len]);
        // An invalid canonical value cannot cross the boundary. Compiled bigint arithmetic
        // remains outside the transport domain, so overflow is never silently truncated.
        self.trap_if(ctx, invalid);
        let zero = self.i64_const(ctx, 0);
        let inverted = self.num(ctx, NumOpcode::I64Sub, vec![zero, magnitude]);
        Ok(self.select(ctx, negative, inverted, magnitude))
    }

    /// Trap when a 64-bit `raw` value crosses to the other signedness with its top bit set:
    /// that value is out of range either way, so a register-held bigint is checked like a heap one.
    pub(super) fn check_integer_signedness(&mut self, ctx: &mut Context, raw: Value) {
        let zero = self.i64_const(ctx, 0);
        let outside = self.num(ctx, NumOpcode::I64LtS, vec![raw, zero]);
        self.trap_if(ctx, outside);
    }

    /// Continue only when `condition` is false; otherwise trap.
    pub(super) fn trap_if(&mut self, ctx: &mut Context, condition: Value) {
        let valid = self.enter_if(ctx, condition);
        self.trap(ctx);
        self.block = valid;
    }
}
