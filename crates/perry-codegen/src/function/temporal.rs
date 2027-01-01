//! Temporal codec calls with opaque collectible payloads.
use crate::{
    emit::{Body, exactly, memory, runtime, runtime::Runtime},
    value::exceptions,
};
use perry_mir::Intrinsic;
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::value::Value;
use pliron_wasm::attrs::{MemKind, NumOpcode};

enum TimeOutput {
    Value,
    Text,
}

/// A string's UTF-8 bytes: `[data, len]`.
fn string_parts(body: &mut Body<'_, '_>, string: Value) -> Vec<Value> {
    use perry_abi::layout::string::{DATA, LEN};
    let data = body.load(MemKind::I32, string, DATA);
    let len = body.load(MemKind::I32, string, LEN);
    vec![data, len]
}

/// Call a `perry-time` codec that writes into `capacity` new opaque bytes (passed
/// after `args`, with the capacity for text results) and returns `status << 32 | length`.
/// Throws `RangeError` on failure and returns the buffer and written length on success.
fn time_codec(
    body: &mut Body<'_, '_>,
    function: Runtime<runtime::W>,
    mut args: Vec<Value>,
    output: TimeOutput,
    message: &str,
) -> (Value, Value) {
    let capacity = match output {
        TimeOutput::Value => 16,
        TimeOutput::Text => 48,
    };
    let size = body.i32_const(capacity);
    let out = memory::alloc(body, size);
    args.push(out);
    if matches!(output, TimeOutput::Text) {
        args.push(size);
    }
    let packed = body.runtime(function, args);
    check_time_status(body, packed, message);
    let len = body.num(NumOpcode::I32WrapI64, vec![packed]);
    (out, len)
}

pub(crate) fn check_time_status(body: &mut Body<'_, '_>, packed: Value, message: &str) {
    let thirty_two = body.i64_const(32);
    let status = body.num(NumOpcode::I64ShrU, vec![packed, thirty_two]);
    let status = body.num(NumOpcode::I32WrapI64, vec![status]);
    let done = body.enter_if(status);
    let message = body.state.data.string(message);
    let message = body.i64_const(u64::from(message));
    let kind = body.i32_const(perry_abi::layout::exception::RANGE_ERROR as i32);
    let tag = body.i32_const(perry_abi::layout::exception::TAG_STRING as i32);
    let exception = body.runtime(Runtime::ExceptionNew, vec![kind, tag, message]);
    let status = body.runtime(Runtime::ExceptionRaise, vec![exception]);
    let (target, throw_args) = exceptions::throw_target(body, status);
    body.br(target, throw_args);
    body.block = done;
}

fn time_scalar(
    body: &mut Body<'_, '_>,
    function: Runtime<runtime::W>,
    mut args: Vec<Value>,
) -> Value {
    let out = body.numeric_result_slot();
    args.push(out);
    let packed = body.runtime(function, args);
    check_time_status(body, packed, "Invalid time value for Temporal");
    body.load(MemKind::F64, out, 0)
}

/// A new 16-byte `Temporal` value from a codec (`signature` ends with the output).
fn time_value(body: &mut Body<'_, '_>, function: Runtime<runtime::W>, args: Vec<Value>) -> Value {
    let message = "Invalid time value for Temporal";
    let (value, _) = time_codec(body, function, args, TimeOutput::Value, message);
    value
}

/// The ISO string of a `Temporal` value (at most 40 bytes: a six-digit signed year and
/// nanoseconds).
fn time_string(body: &mut Body<'_, '_>, function: Runtime<runtime::W>, args: Vec<Value>) -> Value {
    let message = "Invalid time value for Temporal";
    let (out, len) = time_codec(body, function, args, TimeOutput::Text, message);
    body.runtime(Runtime::StringAdopt, vec![out, len])
}

pub(crate) fn temporal_intrinsic(
    body: &mut Body<'_, '_>,
    intrinsic: Intrinsic,
    args: Vec<Value>,
) -> Result<Value> {
    Ok(match intrinsic {
        Intrinsic::NowInstant => {
            body.state
                .needs_import(crate::SYSTEM_CLOCK, "Temporal.Now.instant()")?;
            time_value(body, Runtime::TimeNowInstant, args)
        }
        Intrinsic::NowTimeZoneId => {
            if body.state.can_import(crate::TIMEZONE) {
                body.runtime(Runtime::TimeNowZoneId, vec![])
            } else {
                let utc = body.state.data.string("UTC");
                body.i32_const(utc as i32)
            }
        }
        Intrinsic::NowPlainDate
        | Intrinsic::NowPlainDateTime
        | Intrinsic::NowPlainDateInZone
        | Intrinsic::NowPlainDateTimeInZone => {
            body.state
                .needs_import(crate::SYSTEM_CLOCK, "Temporal.Now")?;
            let date_only = matches!(
                intrinsic,
                Intrinsic::NowPlainDate | Intrinsic::NowPlainDateInZone
            );
            let date_only = body.i32_const(i32::from(date_only));
            let host_zone = body.state.can_import(crate::TIMEZONE);
            match (args.first().copied(), host_zone) {
                (None, true) => time_value(body, Runtime::TimeNowPlainLocal, vec![date_only]),
                (zone, _) => {
                    let zone = zone.unwrap_or_else(|| {
                        let utc = body.state.data.string("UTC");
                        body.i32_const(utc as i32)
                    });
                    let mut args = string_parts(body, zone);
                    args.push(date_only);
                    let function = if host_zone {
                        Runtime::TimeNowPlainInHostZone
                    } else {
                        Runtime::TimeNowPlainInZone
                    };
                    let message = "Invalid time zone identifier";
                    let (value, _) = time_codec(body, function, args, TimeOutput::Value, message);
                    value
                }
            }
        }
        Intrinsic::InstantFromMs => time_value(body, Runtime::TimeInstantFromMs, args),
        Intrinsic::InstantFrom => {
            let [text] = exactly(args)?;
            let args = string_parts(body, text);
            time_value(body, Runtime::TimeInstantParse, args)
        }
        Intrinsic::PlainDateFrom => {
            let [text] = exactly(args)?;
            let args = string_parts(body, text);
            time_value(body, Runtime::TimePlainDateParse, args)
        }
        Intrinsic::PlainDateFromFields => {
            let [year, month, day, constrain] = exactly(args)?;
            let constrain = body.num(NumOpcode::I32TruncSatF64U, vec![constrain]);
            let args = vec![year, month, day, constrain];
            time_value(body, Runtime::TimePlainDateFromFields, args)
        }
        Intrinsic::PlainDateTimeFromFields => {
            let [fields @ .., constrain] = exactly::<10>(args)?;
            let constrain = body.num(NumOpcode::I32TruncSatF64U, vec![constrain]);
            let args = fields.into_iter().chain([constrain]).collect();
            time_value(body, Runtime::TimePlainDateTimeFromFields, args)
        }
        Intrinsic::PlainDateTimeFrom => {
            let [text] = exactly(args)?;
            let args = string_parts(body, text);
            time_value(body, Runtime::TimePlainParse, args)
        }
        Intrinsic::PlainDateAddDays | Intrinsic::PlainDateTimeAddDays => {
            time_value(body, Runtime::TimePlainAddDays, args)
        }
        Intrinsic::PlainDateAddCalendar | Intrinsic::PlainDateTimeAddCalendar => {
            let [date, years, months, weeks, days, constrain] = exactly(args)?;
            let constrain = body.num(NumOpcode::I32TruncSatF64U, vec![constrain]);
            let args = vec![date, years, months, weeks, days, constrain];
            time_value(body, Runtime::TimePlainAddCalendar, args)
        }
        Intrinsic::PlainDateEpochDays => {
            let [date] = exactly(args)?;
            let day = body.load(MemKind::I32, date, 0);
            body.num(NumOpcode::F64ConvertI32S, vec![day])
        }
        Intrinsic::PlainDateUntilPart => {
            let [start, end, unit, part] = exactly(args)?;
            let unit = body.num(NumOpcode::I32TruncSatF64U, vec![unit]);
            let part = body.num(NumOpcode::I32TruncSatF64U, vec![part]);
            let args = vec![start, end, unit, part];
            time_scalar(body, Runtime::TimePlainUntilPart, args)
        }
        Intrinsic::InstantMs => time_scalar(body, Runtime::TimeInstantMs, args),
        Intrinsic::PlainDatePart | Intrinsic::PlainDateTimePart => {
            let [date, part] = exactly(args)?;
            let part = body.num(NumOpcode::I32TruncSatF64U, vec![part]);
            time_scalar(body, Runtime::TimePlainPart, vec![date, part])
        }
        Intrinsic::InstantString => time_string(body, Runtime::TimeInstantFormat, args),
        Intrinsic::PlainDateString => time_string(body, Runtime::TimePlainDateFormat, args),
        Intrinsic::PlainDateTimeString => time_string(body, Runtime::TimePlainFormat, args),
        _ => bail_internal!("not a Temporal intrinsic: {intrinsic:?}"),
    })
}
