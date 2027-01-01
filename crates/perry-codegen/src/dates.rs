//! Boxed UTC dates and their calendar helper calls.
use crate::{FunctionLowering, builder::exactly, runtime::Runtime};
use perry_mir::Intrinsic;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::bail_internal;
use pliron::{context::Context, value::Value};
use pliron_wasm::attrs::{MemKind, NumOpcode};

impl FunctionLowering<'_, '_> {
    /// Lower a `Date` intrinsic operating on boxed `f64` time values.
    pub(super) fn date_intrinsic(
        &mut self,
        ctx: &mut Context,
        intrinsic: Intrinsic,
        args: Vec<Value>,
    ) -> Result<Value> {
        Ok(match intrinsic {
            Intrinsic::DateFromTime => {
                // TimeClip: NaN beyond ±8.64e15 ms, else the integer part, without -0.
                let [t] = exactly(args)?;
                let magnitude = self.num(ctx, NumOpcode::F64Abs, vec![t]);
                let limit = self.f64_const(ctx, 8.64e15);
                let valid = self.num(ctx, NumOpcode::F64Le, vec![magnitude, limit]);
                let truncated = self.num(ctx, NumOpcode::F64Trunc, vec![t]);
                let zero = self.f64_const(ctx, 0.0);
                let clipped = self.num(ctx, NumOpcode::F64Add, vec![truncated, zero]);
                let nan = self.f64_const(ctx, f64::NAN);
                let time = self.select(ctx, valid, clipped, nan);
                let size = self.i32_const(ctx, 8);
                let date = self.alloc(ctx, size);
                self.store(ctx, MemKind::F64, date, 0, time);
                date
            }
            Intrinsic::DateTime => {
                let [date] = exactly(args)?;
                self.load(ctx, MemKind::F64, date, 0)
            }
            Intrinsic::DateParse => {
                let [text] = exactly(args)?;
                let data = self.load(ctx, MemKind::I32, text, perry_abi::layout::string::DATA);
                let len = self.load(ctx, MemKind::I32, text, perry_abi::layout::string::LEN);
                let out = self.numeric_result_slot(ctx);
                let packed = self.runtime(ctx, Runtime::TimeDateParse, vec![data, len, out]);
                self.check_time_status(
                    ctx,
                    packed,
                    "Unsupported legacy Date string format; use an ISO date or date-time string",
                );
                self.load(ctx, MemKind::F64, out, 0)
            }
            Intrinsic::DatePart => {
                let [date, part] = exactly(args)?;
                let time = self.load(ctx, MemKind::F64, date, 0);
                let part = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![part]);
                self.runtime(ctx, Runtime::TimeDatePart, vec![time, part])
            }
            Intrinsic::DateSet => {
                let [date, part, count, a, b, c, d] = exactly(args)?;
                let time = self.load(ctx, MemKind::F64, date, 0);
                let part = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![part]);
                let count = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![count]);
                let values = vec![time, part, count, a, b, c, d];
                let updated = self.runtime(ctx, Runtime::TimeDateSet, values);
                self.store(ctx, MemKind::F64, date, 0, updated);
                updated
            }
            other => bail_internal!("{other:?} is not a date intrinsic"),
        })
    }
}
