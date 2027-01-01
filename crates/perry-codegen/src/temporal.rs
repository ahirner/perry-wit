//! Temporal codec calls with opaque collectible payloads.
use crate::{FunctionLowering, builder::exactly, runtime::Runtime};
use perry_mir::Intrinsic;
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::bail_internal;
use pliron::{context::Context, value::Value};
use pliron_wasm::attrs::{MemKind, NumOpcode};

enum TimeOutput {
    Value,
    Text,
}

impl FunctionLowering<'_, '_> {
    /// A string's UTF-8 bytes: `[data, len]`.
    fn string_parts(&mut self, ctx: &mut Context, string: Value) -> Vec<Value> {
        use perry_abi::layout::string::{DATA, LEN};
        let data = self.load(ctx, MemKind::I32, string, DATA);
        let len = self.load(ctx, MemKind::I32, string, LEN);
        vec![data, len]
    }

    /// Call a `perry-time` codec that writes into `capacity` new opaque bytes (passed
    /// after `args`, with the capacity for text results) and returns `status << 32 | length`.
    /// Throws `RangeError` on failure and returns the buffer and written length on success.
    fn time_codec(
        &mut self,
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
        let size = self.i32_const(ctx, capacity);
        let out = self.alloc(ctx, size);
        args.push(out);
        if matches!(output, TimeOutput::Text) {
            args.push(size);
        }
        let packed = self.runtime(ctx, function, args);
        self.check_time_status(ctx, packed, message);
        let len = self.num(ctx, NumOpcode::I32WrapI64, vec![packed]);
        (out, len)
    }

    pub(super) fn check_time_status(&mut self, ctx: &mut Context, packed: Value, message: &str) {
        let thirty_two = self.i64_const(ctx, 32);
        let status = self.num(ctx, NumOpcode::I64ShrU, vec![packed, thirty_two]);
        let status = self.num(ctx, NumOpcode::I32WrapI64, vec![status]);
        let done = self.enter_if(ctx, status);
        let message = self.state.data.string(message);
        let message = self.i64_const(ctx, u64::from(message));
        let kind = self.i32_const(ctx, perry_abi::layout::exception::RANGE_ERROR as i32);
        let tag = self.i32_const(ctx, perry_abi::layout::exception::TAG_STRING as i32);
        let exception = self.runtime(ctx, Runtime::ExceptionNew, vec![kind, tag, message]);
        let status = self.runtime(ctx, Runtime::ExceptionRaise, vec![exception]);
        let (target, throw_args) = self.throw_target(ctx, status);
        self.br(ctx, target, throw_args);
        self.block = done;
    }

    fn time_scalar(&mut self, ctx: &mut Context, function: Runtime, mut args: Vec<Value>) -> Value {
        let out = self.numeric_result_slot(ctx);
        args.push(out);
        let packed = self.runtime(ctx, function, args);
        self.check_time_status(ctx, packed, "Invalid time value for Temporal");
        self.load(ctx, MemKind::F64, out, 0)
    }

    /// A new 16-byte `Temporal` value from a codec (`signature` ends with the output).
    fn time_value(&mut self, ctx: &mut Context, function: Runtime, args: Vec<Value>) -> Value {
        let message = "Invalid time value for Temporal";
        let (value, _) = self.time_codec(ctx, function, args, TimeOutput::Value, message);
        value
    }

    /// The ISO string of a `Temporal` value (at most 40 bytes: a six-digit signed year and
    /// nanoseconds).
    fn time_string(&mut self, ctx: &mut Context, function: Runtime, args: Vec<Value>) -> Value {
        let message = "Invalid time value for Temporal";
        let (out, len) = self.time_codec(ctx, function, args, TimeOutput::Text, message);
        self.runtime(ctx, Runtime::StringAdopt, vec![out, len])
    }

    pub(super) fn temporal_intrinsic(
        &mut self,
        ctx: &mut Context,
        intrinsic: Intrinsic,
        args: Vec<Value>,
    ) -> Result<Value> {
        Ok(match intrinsic {
            Intrinsic::NowInstant => {
                self.needs_import(crate::SYSTEM_CLOCK, "Temporal.Now.instant()")?;
                self.time_value(ctx, Runtime::TimeNowInstant, args)
            }
            Intrinsic::NowTimeZoneId => {
                if self.state.can_import(crate::TIMEZONE) {
                    self.runtime(ctx, Runtime::TimeNowZoneId, vec![])
                } else {
                    let utc = self.state.data.string("UTC");
                    self.i32_const(ctx, utc as i32)
                }
            }
            Intrinsic::NowPlainDate
            | Intrinsic::NowPlainDateTime
            | Intrinsic::NowPlainDateInZone
            | Intrinsic::NowPlainDateTimeInZone => {
                self.needs_import(crate::SYSTEM_CLOCK, "Temporal.Now")?;
                let date_only = matches!(
                    intrinsic,
                    Intrinsic::NowPlainDate | Intrinsic::NowPlainDateInZone
                );
                let date_only = self.i32_const(ctx, i32::from(date_only));
                let host_zone = self.state.can_import(crate::TIMEZONE);
                match (args.first().copied(), host_zone) {
                    (None, true) => {
                        self.time_value(ctx, Runtime::TimeNowPlainLocal, vec![date_only])
                    }
                    (zone, _) => {
                        let zone = zone.unwrap_or_else(|| {
                            let utc = self.state.data.string("UTC");
                            self.i32_const(ctx, utc as i32)
                        });
                        let mut args = self.string_parts(ctx, zone);
                        args.push(date_only);
                        let function = if host_zone {
                            Runtime::TimeNowPlainInHostZone
                        } else {
                            Runtime::TimeNowPlainInZone
                        };
                        let message = "Invalid time zone identifier";
                        let (value, _) =
                            self.time_codec(ctx, function, args, TimeOutput::Value, message);
                        value
                    }
                }
            }
            Intrinsic::InstantFromMs => self.time_value(ctx, Runtime::TimeInstantFromMs, args),
            Intrinsic::InstantFrom => {
                let [text] = exactly(args)?;
                let args = self.string_parts(ctx, text);
                self.time_value(ctx, Runtime::TimeInstantParse, args)
            }
            Intrinsic::PlainDateFrom => {
                let [text] = exactly(args)?;
                let args = self.string_parts(ctx, text);
                self.time_value(ctx, Runtime::TimePlainDateParse, args)
            }
            Intrinsic::PlainDateFromFields => {
                let [year, month, day, constrain] = exactly(args)?;
                let constrain = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![constrain]);
                let args = vec![year, month, day, constrain];
                self.time_value(ctx, Runtime::TimePlainDateFromFields, args)
            }
            Intrinsic::PlainDateTimeFromFields => {
                let [fields @ .., constrain] = exactly::<10>(args)?;
                let constrain = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![constrain]);
                let args = fields.into_iter().chain([constrain]).collect();
                self.time_value(ctx, Runtime::TimePlainDateTimeFromFields, args)
            }
            Intrinsic::PlainDateTimeFrom => {
                let [text] = exactly(args)?;
                let args = self.string_parts(ctx, text);
                self.time_value(ctx, Runtime::TimePlainParse, args)
            }
            Intrinsic::PlainDateAddDays | Intrinsic::PlainDateTimeAddDays => {
                self.time_value(ctx, Runtime::TimePlainAddDays, args)
            }
            Intrinsic::PlainDateAddCalendar | Intrinsic::PlainDateTimeAddCalendar => {
                let [date, years, months, weeks, days, constrain] = exactly(args)?;
                let constrain = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![constrain]);
                let args = vec![date, years, months, weeks, days, constrain];
                self.time_value(ctx, Runtime::TimePlainAddCalendar, args)
            }
            Intrinsic::PlainDateEpochDays => {
                let [date] = exactly(args)?;
                let day = self.load(ctx, MemKind::I32, date, 0);
                self.num(ctx, NumOpcode::F64ConvertI32S, vec![day])
            }
            Intrinsic::PlainDateUntilPart => {
                let [start, end, unit, part] = exactly(args)?;
                let unit = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![unit]);
                let part = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![part]);
                let args = vec![start, end, unit, part];
                self.time_scalar(ctx, Runtime::TimePlainUntilPart, args)
            }
            Intrinsic::InstantMs => self.time_scalar(ctx, Runtime::TimeInstantMs, args),
            Intrinsic::PlainDatePart | Intrinsic::PlainDateTimePart => {
                let [date, part] = exactly(args)?;
                let part = self.num(ctx, NumOpcode::I32TruncSatF64U, vec![part]);
                self.time_scalar(ctx, Runtime::TimePlainPart, vec![date, part])
            }
            Intrinsic::InstantString => self.time_string(ctx, Runtime::TimeInstantFormat, args),
            Intrinsic::PlainDateString => self.time_string(ctx, Runtime::TimePlainDateFormat, args),
            Intrinsic::PlainDateTimeString => self.time_string(ctx, Runtime::TimePlainFormat, args),
            _ => bail_internal!("not a Temporal intrinsic: {intrinsic:?}"),
        })
    }
}
