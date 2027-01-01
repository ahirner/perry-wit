//! Boxed UTC dates and their calendar helper calls.
use super::temporal;
use crate::emit::{Body, exactly, memory, runtime::Runtime};
use perry_mir::Intrinsic;
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::value::Value;
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// Lower a `Date` intrinsic operating on boxed `f64` time values.
pub(crate) fn date_intrinsic(
    body: &mut Body<'_, '_>,
    intrinsic: Intrinsic,
    args: Vec<Value>,
) -> Result<Value> {
    Ok(match intrinsic {
        Intrinsic::DateFromTime => {
            // TimeClip: NaN beyond ±8.64e15 ms, else the integer part, without -0.
            let [t] = exactly(args)?;
            let magnitude = body.num(NumOpcode::F64Abs, vec![t]);
            let limit = body.f64_const(8.64e15);
            let valid = body.num(NumOpcode::F64Le, vec![magnitude, limit]);
            let truncated = body.num(NumOpcode::F64Trunc, vec![t]);
            let zero = body.f64_const(0.0);
            let clipped = body.num(NumOpcode::F64Add, vec![truncated, zero]);
            let nan = body.f64_const(f64::NAN);
            let time = body.select(valid, clipped, nan);
            let size = body.i32_const(8);
            let date = memory::alloc(body, size);
            body.store(MemKind::F64, date, 0, time);
            date
        }
        Intrinsic::DateTime => {
            let [date] = exactly(args)?;
            body.load(MemKind::F64, date, 0)
        }
        Intrinsic::DateParse => {
            let [text] = exactly(args)?;
            let data = body.load(MemKind::I32, text, perry_abi::layout::string::DATA);
            let len = body.load(MemKind::I32, text, perry_abi::layout::string::LEN);
            let out = body.numeric_result_slot();
            let packed = body.runtime(Runtime::TimeDateParse, vec![data, len, out]);
            temporal::check_time_status(
                body,
                packed,
                "Unsupported legacy Date string format; use an ISO date or date-time string",
            );
            body.load(MemKind::F64, out, 0)
        }
        Intrinsic::DatePart => {
            let [date, part] = exactly(args)?;
            let time = body.load(MemKind::F64, date, 0);
            let part = body.num(NumOpcode::I32TruncSatF64U, vec![part]);
            body.runtime(Runtime::TimeDatePart, vec![time, part])
        }
        Intrinsic::DateSet => {
            let [date, part, count, a, b, c, d] = exactly(args)?;
            let time = body.load(MemKind::F64, date, 0);
            let part = body.num(NumOpcode::I32TruncSatF64U, vec![part]);
            let count = body.num(NumOpcode::I32TruncSatF64U, vec![count]);
            let values = vec![time, part, count, a, b, c, d];
            let updated = body.runtime(Runtime::TimeDateSet, values);
            body.store(MemKind::F64, date, 0, updated);
            updated
        }
        other => bail_internal!("{other:?} is not a date intrinsic"),
    })
}
