//! Boxed UTC dates and their calendar helper calls.
use super::temporal;
use crate::emit::{Body, builder::exactly, memory, runtime::Runtime};
use perry_mir::Intrinsic;
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{context::Context, value::Value};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// Lower a `Date` intrinsic operating on boxed `f64` time values.
pub(crate) fn date_intrinsic(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    intrinsic: Intrinsic,
    args: Vec<Value>,
) -> Result<Value> {
    Ok(match intrinsic {
        Intrinsic::DateFromTime => {
            // TimeClip: NaN beyond ±8.64e15 ms, else the integer part, without -0.
            let [t] = exactly(args)?;
            let magnitude = body.cursor.num(ctx, NumOpcode::F64Abs, vec![t]);
            let limit = body.cursor.f64_const(ctx, 8.64e15);
            let valid = body
                .cursor
                .num(ctx, NumOpcode::F64Le, vec![magnitude, limit]);
            let truncated = body.cursor.num(ctx, NumOpcode::F64Trunc, vec![t]);
            let zero = body.cursor.f64_const(ctx, 0.0);
            let clipped = body
                .cursor
                .num(ctx, NumOpcode::F64Add, vec![truncated, zero]);
            let nan = body.cursor.f64_const(ctx, f64::NAN);
            let time = body.cursor.select(ctx, valid, clipped, nan);
            let size = body.cursor.i32_const(ctx, 8);
            let date = memory::alloc(body, ctx, size);
            body.cursor.store(ctx, MemKind::F64, date, 0, time);
            date
        }
        Intrinsic::DateTime => {
            let [date] = exactly(args)?;
            body.cursor.load(ctx, MemKind::F64, date, 0)
        }
        Intrinsic::DateParse => {
            let [text] = exactly(args)?;
            let data = body
                .cursor
                .load(ctx, MemKind::I32, text, perry_abi::layout::string::DATA);
            let len = body
                .cursor
                .load(ctx, MemKind::I32, text, perry_abi::layout::string::LEN);
            let out = body.numeric_result_slot(ctx);
            let packed = body.runtime(ctx, Runtime::TimeDateParse, vec![data, len, out]);
            temporal::check_time_status(
                body,
                ctx,
                packed,
                "Unsupported legacy Date string format; use an ISO date or date-time string",
            );
            body.cursor.load(ctx, MemKind::F64, out, 0)
        }
        Intrinsic::DatePart => {
            let [date, part] = exactly(args)?;
            let time = body.cursor.load(ctx, MemKind::F64, date, 0);
            let part = body.cursor.num(ctx, NumOpcode::I32TruncSatF64U, vec![part]);
            body.runtime(ctx, Runtime::TimeDatePart, vec![time, part])
        }
        Intrinsic::DateSet => {
            let [date, part, count, a, b, c, d] = exactly(args)?;
            let time = body.cursor.load(ctx, MemKind::F64, date, 0);
            let part = body.cursor.num(ctx, NumOpcode::I32TruncSatF64U, vec![part]);
            let count = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![count]);
            let values = vec![time, part, count, a, b, c, d];
            let updated = body.runtime(ctx, Runtime::TimeDateSet, values);
            body.cursor.store(ctx, MemKind::F64, date, 0, updated);
            updated
        }
        other => bail_internal!("{other:?} is not a date intrinsic"),
    })
}
