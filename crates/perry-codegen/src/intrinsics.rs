//! Runtime and host intrinsic lowering.
use crate::strings;
use crate::{
    function::FunctionLowering,
    repr::{Repr, repr},
    runtime::{Runtime, W},
};
use perry_mir::{Intrinsic, absence};
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::{codes, ensure_diag, internal};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::Typed,
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

impl FunctionLowering<'_, '_> {
    pub(crate) fn needs_import(&self, interface: &str, what: &str) -> Result<()> {
        ensure_diag!(
            self.state.can_import(interface),
            codes::CONTRACT_MISMATCH,
            "{what} needs the WIT world to import {interface}"
        );
        Ok(())
    }

    pub(super) fn intrinsic(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        intrinsic: Intrinsic,
    ) -> Result<()> {
        if let Some(value) = self.bitwise_intrinsic(ctx, op, intrinsic)? {
            self.define(ctx, op, value);
            return Ok(());
        }
        if let Some(value) = self.numeric_intrinsic(ctx, op, intrinsic)? {
            self.define(ctx, op, value);
            return Ok(());
        }
        if matches!(
            intrinsic,
            Intrinsic::TypedArrayBytes | Intrinsic::BytesByteInput | Intrinsic::UrlSearchParams
        ) {
            let view = self.operand(ctx, op, 0)?;
            self.define(ctx, op, view);
            return Ok(());
        }
        let args = self.operands(ctx, op)?;
        let value = match intrinsic {
            Intrinsic::RegexMatch => {
                let pattern = op.deref(ctx).get_operand(1);
                let global = self.state.program_facts.regex_shape(ctx, pattern).global;
                let helper = match global {
                    Some(true) => Runtime::StdRegexMatchGlobal,
                    Some(false) => Runtime::StdRegexExec,
                    None => Runtime::StdRegexMatch,
                };
                Some(self.runtime(ctx, helper, args))
            }
            Intrinsic::ModuleInitialize => Some(self.initialization_promise(ctx)?),
            Intrinsic::PrintOut | Intrinsic::PrintErr => {
                let (interface, fd) = if intrinsic == Intrinsic::PrintOut {
                    ("wasi:cli/stdout@0.3.0", 0)
                } else {
                    ("wasi:cli/stderr@0.3.0", 1)
                };
                self.needs_import(interface, "console output")?;
                self.state.uses_io = true;
                let fd = self.i32_const(ctx, fd);
                let newline = self.i32_const(ctx, 1);
                self.runtime_void(ctx, Runtime::Print, vec![fd, args[0], newline]);
                None
            }
            Intrinsic::NumberToString => {
                let size = self.i32_const(ctx, 40);
                let data = self.alloc(ctx, size);
                let len = self.runtime(ctx, Runtime::NumberFormat, vec![args[0], data]);
                Some(self.runtime(ctx, Runtime::StringAdopt, vec![data, len]))
            }
            Intrinsic::MathSign => {
                let &[x] = args.as_slice() else {
                    return Err(internal!("Math.sign requires one operand"));
                };
                let zero = self.f64_const(ctx, 0.0);
                let positive = self.num(ctx, NumOpcode::F64Gt, vec![x, zero]);
                let negative = self.num(ctx, NumOpcode::F64Lt, vec![x, zero]);
                let one = self.f64_const(ctx, 1.0);
                let minus_one = self.f64_const(ctx, -1.0);
                let nonpositive = self.select(ctx, negative, minus_one, x);
                Some(self.select(ctx, positive, one, nonpositive))
            }
            Intrinsic::MathSqrt => Some(self.num(ctx, NumOpcode::F64Sqrt, args)),
            Intrinsic::BytesAt => {
                let data = self.load(ctx, MemKind::I32, args[0], perry_abi::BYTES_DATA as u32);
                let address = self.num(ctx, NumOpcode::I32Add, vec![data, args[1]]);
                let byte = self.load(ctx, MemKind::I32U8, address, 0);
                let ty = op.deref(ctx).get_result(0).get_type(ctx);
                let source =
                    perry_mir::integer_type(ctx, perry_abi::layout::numeric::Integer::U8).into();
                Some(self.numeric_cast(ctx, byte, source, ty)?)
            }
            Intrinsic::NumberIsNaN => {
                let x = args[0];
                Some(self.num(ctx, NumOpcode::F64Ne, vec![x, x]))
            }
            Intrinsic::NumberIsFinite => Some(self.f64_is_finite(ctx, args[0])),
            Intrinsic::NumberIsInteger => Some(self.f64_is_integer(ctx, args[0], false)),
            Intrinsic::NumberIsSafeInteger => Some(self.f64_is_integer(ctx, args[0], true)),
            Intrinsic::DateFromTime
            | Intrinsic::DateTime
            | Intrinsic::DateParse
            | Intrinsic::DatePart
            | Intrinsic::DateSet => Some(self.date_intrinsic(ctx, intrinsic, args)?),
            // Encoders carry no state: each one is the static "utf-8" string's address.
            Intrinsic::EncoderNew => {
                let encoding = self.state.data.string("utf-8");
                Some(self.i32_const(ctx, encoding as i32))
            }
            Intrinsic::DecoderFatal | Intrinsic::DecoderIgnoreBom => {
                let offset = if intrinsic == Intrinsic::DecoderFatal {
                    0
                } else {
                    4
                };
                Some(self.load(ctx, MemKind::I32, args[0], offset))
            }
            Intrinsic::StringLower | Intrinsic::StringUpper => {
                use perry_abi::layout::string::{DATA, LEN};
                let string = args[0];
                let data = self.load(ctx, MemKind::I32, string, DATA);
                let len = self.load(ctx, MemKind::I32, string, LEN);
                let upper = self.i32_const(ctx, i32::from(intrinsic == Intrinsic::StringUpper));
                let zero = self.i32_const(ctx, 0);
                let measured =
                    self.runtime(ctx, Runtime::StrCaseConvert, vec![data, len, zero, upper]);
                let bytes = self.num(ctx, NumOpcode::I32WrapI64, vec![measured]);
                let i32 = crate::repr::i32_type(ctx);
                let done = self.new_block(ctx, vec![i32]);
                self.br_unless(ctx, bytes, (done, vec![string]));
                let out = self.alloc(ctx, bytes);
                self.runtime(ctx, Runtime::StrCaseConvert, vec![data, len, out, upper]);
                let shift = self.i64_const(ctx, 32);
                let scalars = self.num(ctx, NumOpcode::I64ShrU, vec![measured, shift]);
                let scalars = self.num(ctx, NumOpcode::I32WrapI64, vec![scalars]);
                let text =
                    self.runtime(ctx, Runtime::StringAdoptCounted, vec![out, bytes, scalars]);
                Some(self.join_value(ctx, done, text))
            }
            Intrinsic::StringCharAtIndex | Intrinsic::StringScalarAtIndex => {
                let representation = if intrinsic == Intrinsic::StringCharAtIndex {
                    strings::Character::String
                } else {
                    strings::Character::Scalar
                };
                Some(self.char_at_index(ctx, args[0], args[1], representation))
            }
            Intrinsic::StringCharAt | Intrinsic::StringScalarAt => {
                let representation = if intrinsic == Intrinsic::StringCharAt {
                    strings::Character::String
                } else {
                    strings::Character::Scalar
                };
                Some(self.char_at(ctx, args[0], args[1], representation))
            }
            Intrinsic::StringTryAppend | Intrinsic::StringScalarTryAppend => {
                let representation = if intrinsic == Intrinsic::StringTryAppend {
                    strings::Character::String
                } else {
                    strings::Character::Scalar
                };
                Some(self.try_string_append(ctx, args[0], args[1], representation))
            }
            Intrinsic::StringScalarLength => {
                let zero = self.i32_const(ctx, 0);
                Some(self.num(ctx, NumOpcode::I32GeS, vec![args[0], zero]))
            }
            Intrinsic::JsonSpread
                if op
                    .deref(ctx)
                    .get_operand(0)
                    .get_type(ctx)
                    .deref(ctx)
                    .is::<perry_mir::ArrayType>() =>
            {
                let source = op.deref(ctx).get_operand(1);
                if self.state.program_facts.may_hold_properties(ctx, source) {
                    self.runtime_void(ctx, Runtime::StdArrayCopyProperties, args);
                }
                None
            }
            Intrinsic::JsonSpread => {
                let target_ty = op.deref(ctx).get_operand(0).get_type(ctx);
                let source_ty = op.deref(ctx).get_operand(1).get_type(ctx);
                let (table, count) = self.json_field_table(ctx, target_ty)?;
                let (source_table, source_count) = self.json_field_table(ctx, source_ty)?;
                let table = self.i32_const(ctx, table as i32);
                let count = self.i32_const(ctx, count as i32);
                let source_table = self.i32_const(ctx, source_table as i32);
                let source_count = self.i32_const(ctx, source_count as i32);
                self.runtime_void(
                    ctx,
                    Runtime::StdJsonRecordSpread,
                    vec![args[0], args[1], table, count, source_table, source_count],
                );
                None
            }
            Intrinsic::JsonParse => {
                let value = self.runtime(ctx, Runtime::JsonParseString, args);
                let status = self.runtime(ctx, Runtime::Status, vec![]);
                self.throw_status_if(ctx, status, status);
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
                Some(self.temporal_intrinsic(ctx, intrinsic, args)?)
            }
            Intrinsic::AbortAbort => {
                let message = self.state.data.string("The operation was aborted");
                let message = self.i32_const(ctx, message as i32);
                let scope_error = self
                    .state
                    .data
                    .string("AbortSignal cancellation is limited to the current export task");
                let scope_error = self.i32_const(ctx, scope_error as i32);
                self.runtime_void(ctx, Runtime::Abort, vec![args[0], message, scope_error]);
                None
            }
            Intrinsic::JsonIsUndefined => Some(self.num(ctx, NumOpcode::I32Eqz, args)),
            Intrinsic::ExceptionIs => {
                let &[exception, statuses] = args.as_slice() else {
                    return Err(internal!(
                        "an exception test takes an error and a status mask"
                    ));
                };
                Some(self.exception_in(ctx, exception, statuses))
            }
            Intrinsic::ExceptionSetCause => {
                let &[exception, cause] = args.as_slice() else {
                    return Err(internal!(
                        "setting an exception cause takes an error and its cause"
                    ));
                };
                use perry_abi::layout::exception::{CAUSE, FLAGS, HAS_CAUSE};
                self.store(ctx, MemKind::I32, exception, CAUSE, cause);
                let flags = self.load(ctx, MemKind::I32, exception, FLAGS);
                let has_cause = self.i32_const(ctx, HAS_CAUSE as i32);
                let flags = self.num(ctx, NumOpcode::I32Or, vec![flags, has_cause]);
                self.store(ctx, MemKind::I32, exception, FLAGS, flags);
                None
            }
            // An error made without a cause holds null, the JSON `undefined`.
            Intrinsic::ExceptionCausePlain => {
                let &[exception] = args.as_slice() else {
                    return Err(internal!("an error's cause read takes the error"));
                };
                let cause = perry_abi::layout::exception::CAUSE;
                Some(self.load(ctx, MemKind::I32, exception, cause))
            }
            // The null address is the JSON `undefined`.
            Intrinsic::JsonUndefined => Some(self.i32_const(ctx, 0)),
            Intrinsic::JsonNull => {
                let kind = self.i32_const(ctx, perry_abi::json::kind::NULL as i32);
                let payload = self.i32_const(ctx, 0);
                Some(self.runtime(ctx, Runtime::StdJsonFromScalar, vec![kind, payload]))
            }
            Intrinsic::WritableStdout | Intrinsic::WritableStderr => {
                let (interface, fd) = if intrinsic == Intrinsic::WritableStdout {
                    ("wasi:cli/stdout@0.3.0", 0)
                } else {
                    ("wasi:cli/stderr@0.3.0", 1)
                };
                self.needs_import(interface, "Writable.toWeb")?;
                self.state.uses_io = true;
                let fd = self.i32_const(ctx, fd);
                Some(self.runtime(ctx, Runtime::WebWritableNew, vec![fd]))
            }
            Intrinsic::WriterWrite => {
                let leased = self.i32_const(ctx, i32::from(self.state.leased.contains(&op)));
                Some(self.runtime(ctx, Runtime::WebWriterWrite, vec![args[0], args[1], leased]))
            }
            Intrinsic::ReaderRead => {
                self.state.uses_streams = true;
                let leased = self.i32_const(ctx, i32::from(self.state.leased.contains(&op)));
                Some(self.runtime(ctx, Runtime::WebReaderRead, vec![args[0], leased]))
            }
            other => {
                if let Some((interface, what)) = other.import() {
                    self.needs_import(interface, what)?;
                }
                match other {
                    Intrinsic::Fetch => {
                        self.needs_import("wasi:http/types@0.3.0", "fetch")?;
                        self.state.uses_fetch = true;
                        self.state.uses_streams = true;
                    }
                    Intrinsic::ResponseJson | Intrinsic::RequestJson => {
                        self.state.uses_json_bodies = true;
                    }
                    Intrinsic::ResponseBody
                    | Intrinsic::RequestBody
                    | Intrinsic::ReaderReadByob => {
                        self.state.uses_streams = true;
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
                        self.needs_import("wasi:filesystem/types@0.3.0", "node:fs")?;
                        self.needs_import("wasi:filesystem/preopens@0.3.0", "node:fs")?;
                        self.state.uses_fs = true;
                    }
                    _ => {}
                }
                let function = Runtime::for_intrinsic(other).ok_or_else(|| {
                    internal!("intrinsic {} has no runtime lowering", other.name())
                })?;
                let mut args = args;
                if function.params().last() == Some(&W::ElementKind) {
                    let operation = op.deref(ctx);
                    let view = if function == Runtime::StdTypedArrayNew {
                        operation.get_result(0)
                    } else {
                        operation.get_operand(0)
                    };
                    let ops = perry_mir::ValueKind::of(ctx, view.get_type(ctx))
                        .and_then(perry_mir::ValueKind::typed_array)
                        .ok_or_else(|| {
                            internal!("missing typed array encoding for {intrinsic:?}")
                        })?;
                    drop(operation);
                    args.push(self.i32_const(ctx, ops.element as i32));
                }
                let result = self.call_runtime(ctx, function, args);
                // Runtime results as `number | undefined` come as bits.
                result.map(|value| {
                    if function.result() == Some(W::F64Bits) {
                        self.num(ctx, NumOpcode::F64ReinterpretI64, vec![value])
                    } else {
                        value
                    }
                })
            }
        };
        if intrinsic != Intrinsic::JsonParse && perry_mir::may_throw(ctx, op) {
            let status = self.runtime(ctx, Runtime::Status, vec![]);
            self.throw_status_if(ctx, status, status);
        }
        if let Some(mut value) = value {
            let ty = op.deref(ctx).get_result(0).get_type(ctx);
            if absence(ctx, ty) == Some(perry_mir::Absence::Null) && repr(ctx, ty)? == Repr::Ref {
                // Helpers use C null pointers; compiled null has a stable distinct sentinel.
                let absent = self.num(ctx, NumOpcode::I32Eqz, vec![value]);
                let null = self.absent_value(ctx, ty, perry_mir::Absent::Null)?;
                value = self.select(ctx, absent, null, value);
            }
            self.define(ctx, op, value);
        }
        Ok(())
    }

    fn f64_is_finite(&mut self, ctx: &mut Context, x: Value) -> Value {
        let abs = self.num(ctx, NumOpcode::F64Abs, vec![x]);
        let inf = self.f64_const(ctx, f64::INFINITY);
        self.num(ctx, NumOpcode::F64Lt, vec![abs, inf])
    }

    fn f64_is_integer(&mut self, ctx: &mut Context, x: Value, safe: bool) -> Value {
        let in_range = if safe {
            let abs = self.num(ctx, NumOpcode::F64Abs, vec![x]);
            let max_safe = self.f64_const(ctx, 9_007_199_254_740_991.0);
            self.num(ctx, NumOpcode::F64Le, vec![abs, max_safe])
        } else {
            self.f64_is_finite(ctx, x)
        };
        let trunc = self.num(ctx, NumOpcode::F64Trunc, vec![x]);
        let integral = self.num(ctx, NumOpcode::F64Eq, vec![trunc, x]);
        self.num(ctx, NumOpcode::I32And, vec![in_range, integral])
    }
}
