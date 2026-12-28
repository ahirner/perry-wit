//! Temporal codec calls with opaque collectible payloads.
use crate::builder::Cursor;
use crate::{body::Body, runtime::Runtime};
use perry_mir::Intrinsic;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::bail_internal;
use pliron::{context::Context, value::Value};
use pliron_wasm::attrs::{MemKind, NumOpcode};

enum TimeOutput {
    Value,
    Text,
}

/// A string's UTF-8 bytes: `[data, len]`.
fn string_parts(cursor: &mut Cursor, ctx: &mut Context, string: Value) -> Vec<Value> {
    use perry_abi::layout::string::{DATA, LEN};
    let data = cursor.load(ctx, MemKind::I32, string, DATA);
    let len = cursor.load(ctx, MemKind::I32, string, LEN);
    vec![data, len]
}

/// Call a `perry-time` codec that writes into `capacity` new opaque bytes (passed
/// after `args`, with the capacity for text results) and returns `status << 32 | length`.
/// Throws `RangeError` on failure and returns the buffer and written length on success.
fn time_codec(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    function: Runtime,
    mut args: Vec<Value>,
    output: TimeOutput,
    message: &str,
) -> (Value, Value) {
    let capacity = match output {
        TimeOutput::Value => 16,
        TimeOutput::Text => 48,
    };
    let size = body.cursor.i32_const(ctx, capacity);
    let out = crate::memory::alloc(body, ctx, size);
    args.push(out);
    if matches!(output, TimeOutput::Text) {
        args.push(size);
    }
    let packed = body.runtime(ctx, function, args);
    check_time_status(body, ctx, packed, message);
    let len = body.cursor.num(ctx, NumOpcode::I32WrapI64, vec![packed]);
    (out, len)
}

pub(crate) fn check_time_status(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    packed: Value,
    message: &str,
) {
    let thirty_two = body.cursor.i64_const(ctx, 32);
    let status = body
        .cursor
        .num(ctx, NumOpcode::I64ShrU, vec![packed, thirty_two]);
    let status = body.cursor.num(ctx, NumOpcode::I32WrapI64, vec![status]);
    let done = body.cursor.enter_if(ctx, status);
    let message = body.state.data.string(message);
    let message = body.cursor.i64_const(ctx, u64::from(message));
    let kind = body
        .cursor
        .i32_const(ctx, perry_abi::layout::exception::RANGE_ERROR as i32);
    let tag = body
        .cursor
        .i32_const(ctx, perry_abi::layout::exception::TAG_STRING as i32);
    let exception = body.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
    let status = body.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
    let (target, throw_args) = crate::exceptions::throw_target(body, ctx, status);
    body.cursor.br(ctx, target, throw_args);
    body.cursor.block = done;
}

fn time_scalar(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    function: Runtime,
    mut args: Vec<Value>,
) -> Value {
    let out = body.numeric_result_slot(ctx);
    args.push(out);
    let packed = body.runtime(ctx, function, args);
    check_time_status(body, ctx, packed, "Invalid time value for Temporal");
    body.cursor.load(ctx, MemKind::F64, out, 0)
}

/// A new 16-byte `Temporal` value from a codec (`signature` ends with the output).
fn time_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    function: Runtime,
    args: Vec<Value>,
) -> Value {
    let message = "Invalid time value for Temporal";
    time_codec(body, ctx, function, args, TimeOutput::Value, message).0
}

/// The ISO string of a `Temporal` value (at most 40 bytes: a six-digit signed year and
/// nanoseconds).
fn time_string(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    function: Runtime,
    value: Value,
) -> Value {
    let message = "Invalid time value for Temporal";
    let (out, len) = time_codec(body, ctx, function, vec![value], TimeOutput::Text, message);
    body.runtime(ctx, Runtime::StringAdopt, vec![out, len])
}

pub(crate) fn temporal_intrinsic(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    intrinsic: Intrinsic,
    args: Vec<Value>,
) -> Result<Value> {
    Ok(match intrinsic {
        Intrinsic::NowInstant => {
            body.state
                .needs_import(crate::SYSTEM_CLOCK, "Temporal.Now.instant()")?;
            time_value(body, ctx, Runtime::TimeNowInstant, args)
        }
        Intrinsic::NowTimeZoneId => {
            if body.state.can_import(crate::TIMEZONE) {
                body.runtime(ctx, Runtime::TimeNowZoneId, vec![])
            } else {
                let utc = body.state.data.string("UTC");
                body.cursor.i32_const(ctx, utc as i32)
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
            let date_only = body.cursor.i32_const(ctx, i32::from(date_only));
            let host_zone = body.state.can_import(crate::TIMEZONE);
            match (args.first().copied(), host_zone) {
                (None, true) => time_value(body, ctx, Runtime::TimeNowPlainLocal, vec![date_only]),
                (zone, _) => {
                    let zone = zone.unwrap_or_else(|| {
                        let utc = body.state.data.string("UTC");
                        body.cursor.i32_const(ctx, utc as i32)
                    });
                    let mut args = string_parts(&mut body.cursor, ctx, zone);
                    args.push(date_only);
                    let function = if host_zone {
                        Runtime::TimeNowPlainInHostZone
                    } else {
                        Runtime::TimeNowPlainInZone
                    };
                    let message = "Invalid time zone identifier";
                    time_codec(body, ctx, function, args, TimeOutput::Value, message).0
                }
            }
        }
        Intrinsic::InstantFromMs => time_value(body, ctx, Runtime::TimeInstantFromMs, args),
        Intrinsic::InstantFrom => {
            let args = string_parts(&mut body.cursor, ctx, args[0]);
            time_value(body, ctx, Runtime::TimeInstantParse, args)
        }
        Intrinsic::PlainDateFrom => {
            let args = string_parts(&mut body.cursor, ctx, args[0]);
            time_value(body, ctx, Runtime::TimePlainDateParse, args)
        }
        Intrinsic::PlainDateFromFields => {
            let constrain = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![args[3]]);
            time_value(
                body,
                ctx,
                Runtime::TimePlainDateFromFields,
                vec![args[0], args[1], args[2], constrain],
            )
        }
        Intrinsic::PlainDateTimeFromFields => {
            let mut args = args;
            args[9] = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![args[9]]);
            time_value(body, ctx, Runtime::TimePlainDateTimeFromFields, args)
        }
        Intrinsic::PlainDateTimeFrom => {
            let args = string_parts(&mut body.cursor, ctx, args[0]);
            time_value(body, ctx, Runtime::TimePlainParse, args)
        }
        Intrinsic::PlainDateAddDays | Intrinsic::PlainDateTimeAddDays => {
            time_value(body, ctx, Runtime::TimePlainAddDays, args)
        }
        Intrinsic::PlainDateAddCalendar | Intrinsic::PlainDateTimeAddCalendar => {
            let constrain = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![args[5]]);
            time_value(
                body,
                ctx,
                Runtime::TimePlainAddCalendar,
                vec![args[0], args[1], args[2], args[3], args[4], constrain],
            )
        }
        Intrinsic::PlainDateEpochDays => {
            let day = body.cursor.load(ctx, MemKind::I32, args[0], 0);
            body.cursor.num(ctx, NumOpcode::F64ConvertI32S, vec![day])
        }
        Intrinsic::PlainDateUntilPart => {
            let unit = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![args[2]]);
            let part = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![args[3]]);
            time_scalar(
                body,
                ctx,
                Runtime::TimePlainUntilPart,
                vec![args[0], args[1], unit, part],
            )
        }
        Intrinsic::InstantMs => time_scalar(body, ctx, Runtime::TimeInstantMs, args),
        Intrinsic::PlainDatePart | Intrinsic::PlainDateTimePart => {
            let part = body
                .cursor
                .num(ctx, NumOpcode::I32TruncSatF64U, vec![args[1]]);
            time_scalar(body, ctx, Runtime::TimePlainPart, vec![args[0], part])
        }
        Intrinsic::InstantString => time_string(body, ctx, Runtime::TimeInstantFormat, args[0]),
        Intrinsic::PlainDateString => time_string(body, ctx, Runtime::TimePlainDateFormat, args[0]),
        Intrinsic::PlainDateTimeString => time_string(body, ctx, Runtime::TimePlainFormat, args[0]),
        _ => bail_internal!("not a Temporal intrinsic: {intrinsic:?}"),
    })
}
