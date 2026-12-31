//! Runtime and host intrinsic lowering.
use super::{dates, temporal};
use crate::{
    emit::{
        Body, exactly, memory,
        runtime::{Helper, Runtime, W},
    },
    repr::{Repr, repr},
    value::{exceptions, json, numeric, sentinel, strings},
};
use perry_mir::{Intrinsic, absence};
use perry_wit_diagnostics::{Result, internal};
use pliron::{context::Ptr, operation::Operation, r#type::Typed, value::Value};
use pliron_wasm::attrs::{MemKind, NumOpcode};

pub(crate) fn intrinsic(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    intrinsic: Intrinsic,
) -> Result<()> {
    if let Some(value) = numeric::math::bitwise_intrinsic(body, op, intrinsic)? {
        body.define(op, value);
        return Ok(());
    }
    if let Some(value) = numeric::math::numeric_intrinsic(body, op, intrinsic)? {
        body.define(op, value);
        return Ok(());
    }
    if matches!(
        intrinsic,
        Intrinsic::TypedArrayBytes | Intrinsic::BytesByteInput | Intrinsic::UrlSearchParams
    ) {
        let view = body.operand(op, 0)?;
        body.define(op, view);
        return Ok(());
    }
    let args = body.operands(op)?;
    let value = match intrinsic {
        Intrinsic::RegexMatch => {
            let pattern = op.deref(body.ctx).get_operand(1);
            let global = body
                .state
                .program_facts
                .regex_shape(body.ctx, pattern)
                .global;
            let helper = match global {
                Some(true) => Runtime::StdRegexMatchGlobal,
                Some(false) => Runtime::StdRegexExec,
                None => Runtime::StdRegexMatch,
            };
            Some(body.runtime(helper, args))
        }
        Intrinsic::ModuleInitialize => Some(memory::initialization_promise(body)?),
        Intrinsic::PrintOut | Intrinsic::PrintErr => {
            let (interface, fd) = if intrinsic == Intrinsic::PrintOut {
                ("wasi:cli/stdout@0.3.0", 0)
            } else {
                ("wasi:cli/stderr@0.3.0", 1)
            };
            body.state.needs_import(interface, "console output")?;
            body.state.uses_io = true;
            let fd = body.i32_const(fd);
            let newline = body.i32_const(1);
            let [text] = exactly(args)?;
            body.runtime_void(Runtime::Print, vec![fd, text, newline]);
            None
        }
        Intrinsic::NumberToString => {
            let [number] = exactly(args)?;
            let size = body.i32_const(40);
            let data = memory::alloc(body, size);
            let len = body.runtime(Runtime::NumberFormat, vec![number, data]);
            Some(body.runtime(Runtime::StringAdopt, vec![data, len]))
        }
        Intrinsic::MathSign => {
            let [x] = exactly(args)?;
            let zero = body.f64_const(0.0);
            let positive = body.num(NumOpcode::F64Gt, vec![x, zero]);
            let negative = body.num(NumOpcode::F64Lt, vec![x, zero]);
            let one = body.f64_const(1.0);
            let minus_one = body.f64_const(-1.0);
            let nonpositive = body.select(negative, minus_one, x);
            Some(body.select(positive, one, nonpositive))
        }
        Intrinsic::MathSqrt => Some(body.num(NumOpcode::F64Sqrt, args)),
        Intrinsic::BytesAt => {
            let [bytes, index] = exactly(args)?;
            let data = body.load(MemKind::I32, bytes, perry_abi::BYTES_DATA as u32);
            let address = body.num(NumOpcode::I32Add, vec![data, index]);
            let byte = body.load(MemKind::I32U8, address, 0);
            let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
            let source =
                perry_mir::integer_type(body.ctx, perry_abi::layout::numeric::Integer::U8).into();
            Some(numeric::numeric_cast(body, byte, source, ty)?)
        }
        Intrinsic::NumberIsNaN => {
            let [x] = exactly(args)?;
            Some(body.num(NumOpcode::F64Ne, vec![x, x]))
        }
        Intrinsic::NumberIsFinite => {
            let [x] = exactly(args)?;
            Some(f64_is_finite(body, x))
        }
        Intrinsic::NumberIsInteger => {
            let [x] = exactly(args)?;
            let finite = f64_is_finite(body, x);
            Some(f64_is_integral(body, x, finite))
        }
        Intrinsic::NumberIsSafeInteger => {
            let [x] = exactly(args)?;
            let magnitude = body.num(NumOpcode::F64Abs, vec![x]);
            let max_safe = body.f64_const(9_007_199_254_740_991.0);
            let safe = body.num(NumOpcode::F64Le, vec![magnitude, max_safe]);
            Some(f64_is_integral(body, x, safe))
        }
        Intrinsic::DateFromTime
        | Intrinsic::DateTime
        | Intrinsic::DateParse
        | Intrinsic::DatePart
        | Intrinsic::DateSet => Some(dates::date_intrinsic(body, intrinsic, args)?),
        // Encoders carry no state: each one is the static "utf-8" string's address.
        Intrinsic::EncoderNew => {
            let encoding = body.state.data.string("utf-8");
            Some(body.i32_const(encoding as i32))
        }
        Intrinsic::DecoderFatal | Intrinsic::DecoderIgnoreBom => {
            let offset = if intrinsic == Intrinsic::DecoderFatal {
                0
            } else {
                4
            };
            let [decoder] = exactly(args)?;
            Some(body.load(MemKind::I32, decoder, offset))
        }
        Intrinsic::StringLower | Intrinsic::StringUpper => {
            use perry_abi::layout::string::{DATA, LEN};
            let [string] = exactly(args)?;
            let data = body.load(MemKind::I32, string, DATA);
            let len = body.load(MemKind::I32, string, LEN);
            let upper = body.i32_const(i32::from(intrinsic == Intrinsic::StringUpper));
            let zero = body.i32_const(0);
            let measured = body.runtime(Runtime::StrCaseConvert, vec![data, len, zero, upper]);
            let bytes = body.num(NumOpcode::I32WrapI64, vec![measured]);
            let i32 = crate::repr::i32_type(body.ctx);
            let done = body.new_block(vec![i32]);
            body.br_unless(bytes, (done, vec![string]));
            let out = memory::alloc(body, bytes);
            body.runtime(Runtime::StrCaseConvert, vec![data, len, out, upper]);
            let shift = body.i64_const(32);
            let scalars = body.num(NumOpcode::I64ShrU, vec![measured, shift]);
            let scalars = body.num(NumOpcode::I32WrapI64, vec![scalars]);
            let text = body.runtime(Runtime::StringAdoptCounted, vec![out, bytes, scalars]);
            Some(body.join_value(done, text))
        }
        Intrinsic::StringCharAtIndex | Intrinsic::StringScalarAtIndex => {
            let representation = if intrinsic == Intrinsic::StringCharAtIndex {
                strings::Character::String
            } else {
                strings::Character::Scalar
            };
            let [string, index] = exactly(args)?;
            Some(strings::char_at_index(body, string, index, representation))
        }
        Intrinsic::StringCharAt | Intrinsic::StringScalarAt => {
            let representation = if intrinsic == Intrinsic::StringCharAt {
                strings::Character::String
            } else {
                strings::Character::Scalar
            };
            let [string, index] = exactly(args)?;
            Some(strings::char_at(body, string, index, representation))
        }
        Intrinsic::StringTryAppend | Intrinsic::StringScalarTryAppend => {
            let representation = if intrinsic == Intrinsic::StringTryAppend {
                strings::Character::String
            } else {
                strings::Character::Scalar
            };
            let [string, tail] = exactly(args)?;
            Some(strings::try_string_append(
                body,
                string,
                tail,
                representation,
            ))
        }
        Intrinsic::StringScalarLength => {
            let [scalar] = exactly(args)?;
            let zero = body.i32_const(0);
            Some(body.num(NumOpcode::I32GeS, vec![scalar, zero]))
        }
        Intrinsic::JsonSpread
            if op
                .deref(body.ctx)
                .get_operand(0)
                .get_type(body.ctx)
                .deref(body.ctx)
                .is::<perry_mir::ArrayType>() =>
        {
            body.runtime_void(Runtime::StdArrayCopyProperties, args);
            None
        }
        Intrinsic::JsonSpread => {
            let [target, source] = exactly(args)?;
            let target_ty = op.deref(body.ctx).get_operand(0).get_type(body.ctx);
            let source_ty = op.deref(body.ctx).get_operand(1).get_type(body.ctx);
            let (table, count) = json::json_field_table(body, target_ty)?;
            let (source_table, source_count) = json::json_field_table(body, source_ty)?;
            let table = body.i32_const(table as i32);
            let count = body.i32_const(count as i32);
            let source_table = body.i32_const(source_table as i32);
            let source_count = body.i32_const(source_count as i32);
            body.runtime_void(
                Runtime::StdJsonRecordSpread,
                vec![target, source, table, count, source_table, source_count],
            );
            None
        }
        Intrinsic::JsonParse => {
            let value = body.runtime(Runtime::JsonParseString, args);
            let status = body.runtime(Runtime::Status, vec![]);
            exceptions::throw_status_if(body, status, status);
            Some(value)
        }
        Intrinsic::NowInstant
        | Intrinsic::NowTimeZoneId
        | Intrinsic::NowPlainDate
        | Intrinsic::NowPlainDateTime
        | Intrinsic::NowPlainDateInZone
        | Intrinsic::NowPlainDateTimeInZone
        | Intrinsic::InstantFromMs
        | Intrinsic::InstantFrom
        | Intrinsic::PlainDateFrom
        | Intrinsic::PlainDateTimeFromFields
        | Intrinsic::PlainDateFromFields
        | Intrinsic::PlainDateTimeFrom
        | Intrinsic::PlainDateAddDays
        | Intrinsic::PlainDateAddCalendar
        | Intrinsic::PlainDateTimeAddDays
        | Intrinsic::PlainDateTimeAddCalendar
        | Intrinsic::PlainDateEpochDays
        | Intrinsic::PlainDateUntilPart
        | Intrinsic::InstantMs
        | Intrinsic::PlainDatePart
        | Intrinsic::PlainDateTimePart
        | Intrinsic::InstantString
        | Intrinsic::PlainDateString
        | Intrinsic::PlainDateTimeString => {
            Some(temporal::temporal_intrinsic(body, intrinsic, args)?)
        }
        Intrinsic::AbortAbort => {
            let message = body.state.data.string("The operation was aborted");
            let message = body.i32_const(message as i32);
            let scope_error = body
                .state
                .data
                .string("AbortSignal cancellation is limited to the current export task");
            let scope_error = body.i32_const(scope_error as i32);
            let [signal] = exactly(args)?;
            body.runtime_void(Runtime::Abort, vec![signal, message, scope_error]);
            None
        }
        Intrinsic::JsonIsUndefined => Some(body.num(NumOpcode::I32Eqz, args)),
        Intrinsic::ExceptionIs => {
            let [exception, statuses] = exactly(args)?;
            Some(exceptions::exception_in(body, exception, statuses))
        }
        Intrinsic::ExceptionSetCause => {
            let [exception, cause] = exactly(args)?;
            use perry_abi::layout::exception::{CAUSE, FLAGS, HAS_CAUSE};
            body.store(MemKind::I32, exception, CAUSE, cause);
            let flags = body.load(MemKind::I32, exception, FLAGS);
            let has_cause = body.i32_const(HAS_CAUSE as i32);
            let flags = body.num(NumOpcode::I32Or, vec![flags, has_cause]);
            body.store(MemKind::I32, exception, FLAGS, flags);
            None
        }
        // An error made without a cause holds null, the JSON `undefined`.
        Intrinsic::ExceptionCausePlain => {
            let [exception] = exactly(args)?;
            let cause = perry_abi::layout::exception::CAUSE;
            Some(body.load(MemKind::I32, exception, cause))
        }
        // The null address is the JSON `undefined`.
        Intrinsic::JsonUndefined => Some(body.i32_const(0)),
        Intrinsic::JsonNull => {
            let kind = body.i32_const(perry_abi::json::kind::NULL as i32);
            let payload = body.i32_const(0);
            Some(body.runtime(Runtime::StdJsonFromScalar, vec![kind, payload]))
        }
        Intrinsic::WritableStdout | Intrinsic::WritableStderr => {
            let (interface, fd) = if intrinsic == Intrinsic::WritableStdout {
                ("wasi:cli/stdout@0.3.0", 0)
            } else {
                ("wasi:cli/stderr@0.3.0", 1)
            };
            body.state.needs_import(interface, "Writable.toWeb")?;
            body.state.uses_io = true;
            let fd = body.i32_const(fd);
            Some(body.runtime(Runtime::WebWritableNew, vec![fd]))
        }
        Intrinsic::WriterWrite => {
            let [writer, chunk] = exactly(args)?;
            let leased = body.i32_const(i32::from(body.state.leased.contains(&op)));
            Some(body.runtime(Runtime::WebWriterWrite, vec![writer, chunk, leased]))
        }
        Intrinsic::ReaderRead => {
            let [reader] = exactly(args)?;
            body.state.uses_streams = true;
            let leased = body.i32_const(i32::from(body.state.leased.contains(&op)));
            Some(body.runtime(Runtime::WebReaderRead, vec![reader, leased]))
        }
        other => {
            if let Some((interface, what)) = other.import() {
                body.state.needs_import(interface, what)?;
            }
            match other {
                Intrinsic::Fetch => {
                    body.state.needs_import("wasi:http/types@0.3.0", "fetch")?;
                    body.state.uses_fetch = true;
                    body.state.uses_streams = true;
                }
                Intrinsic::ResponseJson | Intrinsic::RequestJson => {
                    body.state.uses_json_bodies = true;
                }
                Intrinsic::ResponseBody | Intrinsic::RequestBody | Intrinsic::ReaderReadByob => {
                    body.state.uses_streams = true;
                }
                Intrinsic::FsReadText
                | Intrinsic::FsReadBytes
                | Intrinsic::FsWriteText
                | Intrinsic::FsWriteBytes
                | Intrinsic::FsStat
                | Intrinsic::FsReaddir
                | Intrinsic::FsMkdir
                | Intrinsic::FsUnlink
                | Intrinsic::FsRmdir => {
                    body.state
                        .needs_import("wasi:filesystem/types@0.3.0", "node:fs")?;
                    body.state
                        .needs_import("wasi:filesystem/preopens@0.3.0", "node:fs")?;
                    body.state.uses_fs = true;
                }
                _ => {}
            }
            let function = Helper::for_intrinsic(other)
                .ok_or_else(|| internal!("intrinsic {} has no runtime lowering", other.name()))?;
            let mut args = args;
            if function.params().last() == Some(&W::ElementKind) {
                let operation = op.deref(body.ctx);
                let view = if function == Helper::StdTypedArrayNew {
                    operation.get_result(0)
                } else {
                    operation.get_operand(0)
                };
                let ops = perry_mir::ValueKind::of(body.ctx, view.get_type(body.ctx))
                    .and_then(perry_mir::TypedArrayOps::of)
                    .ok_or_else(|| internal!("missing typed array encoding for {intrinsic:?}"))?;
                drop(operation);
                args.push(body.i32_const(ops.element as i32));
            }
            let result = body.call_runtime(function, args);
            // Runtime results as `number | undefined` come as bits.
            result.map(|value| {
                if function.result() == Some(W::F64Bits) {
                    body.num(NumOpcode::F64ReinterpretI64, vec![value])
                } else {
                    value
                }
            })
        }
    };
    if intrinsic != Intrinsic::JsonParse && perry_mir::may_throw(body.ctx, op) {
        let status = body.runtime(Runtime::Status, vec![]);
        exceptions::throw_status_if(body, status, status);
    }
    if let Some(mut value) = value {
        let ty = op.deref(body.ctx).get_result(0).get_type(body.ctx);
        if absence(body.ctx, ty) == Some(perry_mir::Absence::Null)
            && repr(body.ctx, ty)? == Repr::Ref
        {
            // Helpers use C null pointers; compiled null has a stable distinct sentinel.
            let absent = body.num(NumOpcode::I32Eqz, vec![value]);
            let null = sentinel::absent_value(body, ty, perry_mir::Absent::Null)?;
            value = body.select(absent, null, value);
        }
        body.define(op, value);
    }
    Ok(())
}

fn f64_is_finite(body: &mut Body<'_, '_>, x: Value) -> Value {
    let abs = body.num(NumOpcode::F64Abs, vec![x]);
    let inf = body.f64_const(f64::INFINITY);
    body.num(NumOpcode::F64Lt, vec![abs, inf])
}

fn f64_is_integral(body: &mut Body<'_, '_>, x: Value, in_range: Value) -> Value {
    let trunc = body.num(NumOpcode::F64Trunc, vec![x]);
    let integral = body.num(NumOpcode::F64Eq, vec![trunc, x]);
    body.num(NumOpcode::I32And, vec![in_range, integral])
}
