//! MIR lowering of the frontend method catalog.
use super::*;
use crate::lower::array_methods::{Direction, FindResult, Mutation, Quantifier, Search, Transform};
use crate::lower::collections::{IteratorMethod, SetOperation, SetRelation};
use crate::lower::control_flow::{Holes, Input};
use perry_mir::DatePart;

mod intrinsic;
use intrinsic::{
    Argument::{Constant, Dynamic, Missing, Number, Padding, Text, Truthy},
    IntrinsicCall, Return,
};

pub(super) use crate::methods::{Call, CallReceiver, Receiver};

impl Shapes<'_> {
    pub(super) fn method_receiver(&self, ctx: &Context, value: Value) -> Result<Receiver> {
        let ty = present_type(ctx, value.get_type(ctx));
        Ok(match self.collection(ctx, ty) {
            Some(layout) if TypeHandle::from(layout.boxed) == ty => {
                Receiver::Collection(layout.view.source())
            }
            Some(_) => Receiver::Iterator,
            None if super::collections::array_view(ctx, ty).is_some() => Receiver::Iterator,
            None => Receiver::Value(kind(ctx, value)?),
        })
    }
}
/// Implements `Call::lower` from the lowering column of `crate::method_catalog`.
/// Every catalog row carries a recipe, so each `Call` variant has exactly one arm.
macro_rules! lower_calls {
    ($( $family:pat, $class:literal {
        $( $variant:ident $($name:literal)|+ $(-> $result:tt)? $preserve:ident $form:ident $(callback($callback:ident))?
            [$($argument:ident $(:$mode:ident)?),*] => $action:ident $recipe:tt, $requirement:literal;
        )*
    } )*) => {
        impl<'s> Call<'s> {
            pub(super) fn lower(
                self, b: &mut FunctionBuilder<'s, '_>, ctx: &mut Context, receiver: Value, byte_offset: Option<u32>,
            ) -> Result<Option<Value>> {
                match self { $($(
                    Call::$variant($($argument),*) => lower_calls!(@invoke (b, ctx, receiver, byte_offset) $action $recipe),
                )*)* }
            }
        }

        impl crate::methods::Method {
            /// The intrinsic call of a row whose recipe is one intrinsic over its arguments. A
            /// boxed call of the method lowers to it too.
            fn intrinsic_call(self) -> Option<IntrinsicCall> {
                match self { $($(
                    Self::$variant => lower_calls!(@boxed $action $recipe),
                )*)* }
            }
        }
    };
    (@boxed intrinsic ($intrinsic:ident)) => {
        Some(IntrinsicCall { intrinsic: Intrinsic::$intrinsic, arguments: &[], result: Return::Value })
    };
    (@boxed intrinsic ($intrinsic:ident, $args:expr, [$($argument:expr),*], $result:ident)) => {
        Some(IntrinsicCall { intrinsic: Intrinsic::$intrinsic, arguments: &[$($argument),*], result: Return::$result })
    };
    (@boxed $action:ident $recipe:tt) => { None };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) value ($method:ident($($arg:expr),*))) => {
        $b.$method($ctx, $receiver $(, $arg)*).map(Some)
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) keyed ($family:ident, $key:ident, $method:ident)) => {{
        let ty = lower_calls!(@key_type $family, $b, $ctx, $receiver);
        let key = $b.expression_with($ctx, $key, Some(ty))?;
        $b.$method($ctx, $receiver, key, ty).map(Some)
    }};
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) located ($method:ident($arg:expr))) => {
        $b.$method($ctx, $receiver, $arg, $offset).map(Some)
    };
    (@key_type Map, $b:ident, $ctx:ident, $receiver:ident) => { $b.map_types($ctx, $receiver)?.0 };
    (@key_type Set, $b:ident, $ctx:ident, $receiver:ident) => { $b.set_layout($ctx, $receiver)?.fields[0] };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) optional ($method:ident($($arg:expr),*))) => {
        $b.$method($ctx, $receiver $(, $arg)*)
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) intrinsic ($intrinsic:ident)) => {
        {
            let span = $offset.and_then(|offset| $b.shapes.locations.member_span(offset));
            let op = $b.emit_intrinsic($ctx, Intrinsic::$intrinsic, vec![$receiver], span);
            Ok(op.get_operation().deref($ctx).results().next())
        }
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident)
        intrinsic ($intrinsic:ident, $args:expr, [$($argument:expr),*], $result:ident)) => {
        IntrinsicCall { intrinsic: Intrinsic::$intrinsic, arguments: &[$($argument),*], result: Return::$result }
            .lower($b, $ctx, $receiver, $args)
    };
    (@invoke ($b:ident, $ctx:ident, $receiver:ident, $offset:ident) receiver ($args:expr)) => {{
        for arg in $args {
            $b.expression($ctx, arg)?;
        }
        Ok(Some($receiver))
    }};
}

crate::method_catalog!(lower_calls);

impl<'s> FunctionBuilder<'s, '_> {
    /// A boxed call of the catalog method `method`, which `builtin` installs, on the JSON
    /// receiver `this` with the JSON arguments `packed`: the receiver converts as the methods of
    /// its prototype convert theirs, then the call lowers as a static call of the method does.
    pub(super) fn boxed_method(
        &mut self,
        ctx: &mut Context,
        builtin: &crate::engine::boundary::Builtin,
        method: crate::methods::Method,
        this: Value,
        packed: Value,
    ) -> Result<Value> {
        use crate::engine::boundary::Home;
        let call = method
            .intrinsic_call()
            .ok_or_else(|| internal!("boxed method {method:?} has no intrinsic recipe"))?;
        let receiver = match builtin.home {
            Home::StringPrototype => {
                let nullish = self.is_nullish(ctx, this)?;
                let coercible = self.enter_case(ctx, nullish);
                let name = builtin.key.name();
                let message = format!("String.prototype.{name} called on null or undefined");
                self.raise_error(ctx, ErrorKind::TypeError, &message);
                self.switch_to(coercible);
                self.display(ctx, this)?
            }
            Home::TypedArrayPrototype => self.fit(ctx, this, BytesType::get(ctx).into())?,
            Home::ArrayBufferPrototype => {
                self.fit(ctx, this, perry_mir::ByteBufferType::get(ctx).into())?
            }
            Home::DatePrototype => self.intrinsic(ctx, Intrinsic::JsonDate, vec![this]),
            home => bail_internal!("{home:?} holds no catalog methods"),
        };
        call.lower_packed(self, ctx, receiver, this, packed)
    }

    fn map_types(&self, ctx: &Context, map: Value) -> Result<(TypeHandle, TypeHandle)> {
        self.shapes
            .key_value_types(ctx, map.get_type(ctx))
            .ok_or_else(|| diag!(codes::TYPE_MISMATCH, "method receiver must be a Map"))
    }

    pub(super) fn set_layout(
        &self,
        ctx: &Context,
        set: Value,
    ) -> Result<super::collections::CollectionLayout> {
        self.shapes
            .boxed_collection(ctx, set.get_type(ctx), crate::source::CollectionKind::Set)
            .ok_or_else(|| diag!(codes::TYPE_MISMATCH, "method receiver must be a Set"))
    }

    fn iterator_next(&mut self, ctx: &mut Context, iterator: Value) -> Result<Value> {
        let (block, record, ty) =
            self.iterate(ctx, Input::Collection(iterator), |b, ctx, item, _, _, _| {
                let value = item.into_value(b, ctx)?;
                let value = b.optional(ctx, value);
                let done = b.boolean(ctx, false);
                let ty = value.get_type(ctx);
                let record = b.shapes.mir_record(
                    ctx,
                    vec![("done".into(), done.get_type(ctx)), ("value".into(), ty)],
                )?;
                let item = b.emit_value(AllocOp::new(ctx, record, vec![done, value]), ctx);
                let block = b.result_block(ctx, record.into());
                b.emit(BrOp::new(ctx, block, vec![item]), ctx);
                Ok((block, record, ty))
            })?;
        let done = self.boolean(ctx, true);
        let absent = self.emit_value(UndefinedOp::with_type(ctx, ty), ctx);
        let item = self.emit_value(AllocOp::new(ctx, record, vec![done, absent]), ctx);
        Ok(self.finish_result(ctx, block, item))
    }

    fn map_get(&mut self, ctx: &mut Context, map: Value, key: &'s Expr) -> Result<Value> {
        let (key_type, value_type) = self.map_types(ctx, map)?;
        let key = self.expression_with(ctx, key, Some(key_type))?;
        self.kv_get(ctx, map, key, key_type, value_type)
    }

    fn map_set(
        &mut self,
        ctx: &mut Context,
        map: Value,
        key: &'s Expr,
        value: &'s Expr,
    ) -> Result<Value> {
        let (key_type, value_type) = self.map_types(ctx, map)?;
        let key = self.expression_with(ctx, key, Some(key_type))?;
        let value = self.expression_with(ctx, value, Some(value_type))?;
        self.kv_set(ctx, map, key, value)
    }

    /// `error.toString()`, which ToString of the error matches unless an own `toString` returns
    /// an object.
    fn error_to_string(&mut self, ctx: &mut Context, error: Value) -> Result<Value> {
        self.display_as(ctx, error, super::coerce::DisplayMode::StringCall)
    }

    fn utf8_encoding(&mut self, ctx: &mut Context, _codec: Value) -> Result<Value> {
        Ok(self.string(ctx, "utf-8"))
    }

    fn iso_calendar_id(&mut self, ctx: &mut Context, _date: Value) -> Result<Value> {
        Ok(self.string(ctx, "iso8601"))
    }

    fn encode(&mut self, ctx: &mut Context, _encoder: Value, args: &'s [Expr]) -> Result<Value> {
        let mut args = args.iter();
        let text = match args.next() {
            Some(text) => self.string_operand(ctx, text)?,
            None => self.string(ctx, ""),
        };
        for extra in args {
            self.expression(ctx, extra)?;
        }
        Ok(self.intrinsic(ctx, Intrinsic::TextEncode, vec![text]))
    }

    fn string_concat(&mut self, ctx: &mut Context, text: Value, args: &'s [Expr]) -> Result<Value> {
        self.concat_strings(ctx, text, Arguments::Plain(args))
    }

    pub(super) fn concat_strings(
        &mut self,
        ctx: &mut Context,
        text: Value,
        args: Arguments<'s>,
    ) -> Result<Value> {
        self.fold_arguments(ctx, args, text, |b, ctx, previous, item| {
            let text = b.display(ctx, item)?;
            Ok(b.emit_value(ConcatOp::new(ctx, previous, text), ctx))
        })
    }

    fn string_normalize(
        &mut self,
        ctx: &mut Context,
        text: Value,
        form: Option<&'s Expr>,
    ) -> Result<Option<Value>> {
        let form = match form {
            None | Some(Expr::Undefined) => self.string(ctx, "NFC"),
            Some(arg) => self.string_operand(ctx, arg)?,
        };
        Ok(self.call_intrinsic(ctx, Intrinsic::StringNormalize, vec![text, form]))
    }

    fn locale_compare(&mut self, ctx: &mut Context, text: Value, other: &'s Expr) -> Result<Value> {
        let other = self.string_operand(ctx, other)?;
        self.compare_sign(ctx, text, other)
    }

    fn string_split(
        &mut self,
        ctx: &mut Context,
        text: Value,
        source: &'s Expr,
    ) -> Result<Option<Value>> {
        let separator = self.defined_operand(ctx, source)?;
        let intrinsic = match kind(ctx, separator)? {
            Kind::String => Intrinsic::StringSplit,
            Kind::Regex => self.search_shape(ctx, source, separator)?.split(),
            _ => bail_unsupported!("string.split requires a string or literal regex separator"),
        };
        Ok(self.call_intrinsic(ctx, intrinsic, vec![text, separator]))
    }

    fn string_match(
        &mut self,
        ctx: &mut Context,
        text: Value,
        regex: &'s Expr,
    ) -> Result<Option<Value>> {
        let pattern = self.typed_operand(ctx, regex, Kind::Regex, "a literal regex")?;
        let op = match self.search_shape(ctx, regex, pattern)?.global {
            Some(true) => Intrinsic::RegexMatchGlobal,
            Some(false) => Intrinsic::RegexExec,
            None => Intrinsic::RegexMatch,
        };
        Ok(self.call_intrinsic(ctx, op, vec![text, pattern]))
    }

    fn string_search(
        &mut self,
        ctx: &mut Context,
        text: Value,
        regex: &'s Expr,
        offset: Option<u32>,
    ) -> Result<Value> {
        let regex = self.typed_operand(ctx, regex, Kind::Regex, "a literal regex")?;
        let span = offset.and_then(|offset| self.shapes.locations.call_span(offset));
        Ok(self.located_intrinsic(ctx, Intrinsic::RegexSearch, vec![text, regex], span))
    }

    fn regex_test_text(
        &mut self,
        ctx: &mut Context,
        regex: Value,
        text: &'s Expr,
        offset: Option<u32>,
    ) -> Result<Value> {
        let text = self.expression(ctx, text)?;
        let text = self.display(ctx, text)?;
        let span = offset.and_then(|offset| self.shapes.locations.call_span(offset));
        Ok(self.located_intrinsic(ctx, Intrinsic::RegexTest, vec![text, regex], span))
    }

    fn regex_exec(
        &mut self,
        ctx: &mut Context,
        regex: Value,
        text: &'s Expr,
    ) -> Result<Option<Value>> {
        let text = self.expression(ctx, text)?;
        let text = self.display(ctx, text)?;
        Ok(self.call_intrinsic(ctx, Intrinsic::RegexExec, vec![text, regex]))
    }

    fn search_params_append(
        &mut self,
        ctx: &mut Context,
        params: Value,
        name: &'s Expr,
        value: &'s Expr,
    ) -> Result<Value> {
        let name = self.string_operand(ctx, name)?;
        let value = self.string_operand(ctx, value)?;
        self.intrinsic_void(ctx, Intrinsic::UrlAppend, vec![params, name, value]);
        let ty = void_type(ctx);
        Ok(self.emit_value(UndefinedOp::with_type(ctx, ty), ctx))
    }

    fn abort_controller(&mut self, ctx: &mut Context, controller: Value) -> Result<Option<Value>> {
        self.intrinsic_void(ctx, Intrinsic::AbortAbort, vec![controller]);
        Ok(None)
    }

    fn number_to_string(
        &mut self,
        ctx: &mut Context,
        number: Value,
        radix: Option<&'s Expr>,
    ) -> Result<Option<Value>> {
        if kind(ctx, number)? == Kind::BigInt {
            let number = self.bigint_view(ctx, number);
            if matches!(radix, None | Some(Expr::Undefined)) {
                return Ok(self.call_intrinsic(ctx, Intrinsic::BigIntDisplay, vec![number]));
            }
            let radix = self.number_or(ctx, radix, 10.0)?;
            return Ok(self.call_intrinsic(ctx, Intrinsic::BigIntToString, vec![number, radix]));
        }
        let number = self.arithmetic(ctx, number)?;
        Ok(match radix {
            None | Some(Expr::Undefined) => {
                self.call_intrinsic(ctx, Intrinsic::NumberToString, vec![number])
            }
            Some(radix) => {
                let radix = self.number_operand(ctx, radix)?;
                self.call_intrinsic(ctx, Intrinsic::NumberToStringRadix, vec![number, radix])
            }
        })
    }

    fn bytes_set(
        &mut self,
        ctx: &mut Context,
        bytes: Value,
        args: &'s [Expr],
    ) -> Result<Option<Value>> {
        let source = args
            .first()
            .ok_or_else(|| Diagnostic::new(codes::TYPE_MISMATCH, "set needs a source"))?;
        let source = self.defined_operand(ctx, source)?;
        let source = match kind(ctx, source)? {
            Kind::Bytes => source,
            Kind::Array => self.intrinsic(ctx, Intrinsic::BytesFromArray, vec![source]),
            _ => bail_diag!(
                codes::TYPE_MISMATCH,
                "Uint8Array.set needs a Uint8Array or number[] source"
            ),
        };
        let offset = self.number_or(ctx, args.get(1), 0.0)?;
        for arg in args.iter().skip(2) {
            self.expression(ctx, arg)?;
        }
        self.intrinsic_void(ctx, Intrinsic::BytesSetFrom, vec![bytes, source, offset]);
        Ok(None)
    }

    fn plain_date_equals(
        &mut self,
        ctx: &mut Context,
        date: Value,
        other: &'s Expr,
    ) -> Result<Value> {
        let other = self.coerce_plain_date(ctx, other, None)?;
        let left = self.intrinsic(ctx, Intrinsic::PlainDateEpochDays, vec![date]);
        let right = self.intrinsic(ctx, Intrinsic::PlainDateEpochDays, vec![other]);
        Ok(self.compare(ctx, CompareKind::Eq, left, right))
    }

    fn plain_date_until(
        &mut self,
        ctx: &mut Context,
        date: Value,
        other: &'s Expr,
        options: Option<&'s Expr>,
    ) -> Result<Value> {
        let other = self.coerce_plain_date(ctx, other, None)?;
        self.temporal_until(ctx, date, other, options)
    }

    fn plain_date_since(
        &mut self,
        ctx: &mut Context,
        date: Value,
        other: &'s Expr,
        options: Option<&'s Expr>,
    ) -> Result<Value> {
        let other = self.coerce_plain_date(ctx, other, None)?;
        self.temporal_until(ctx, other, date, options)
    }

    fn writer_write(
        &mut self,
        ctx: &mut Context,
        writer: Value,
        chunk: &'s Expr,
    ) -> Result<Option<Value>> {
        let (chunk, _) = self.body_init(ctx, Some(chunk))?;
        let chunk = self.defined(ctx, chunk)?;
        Ok(self.call_intrinsic(ctx, Intrinsic::WriterWrite, vec![writer, chunk]))
    }

    fn readable_get_reader(
        &mut self,
        ctx: &mut Context,
        readable: Value,
        options: Option<&'s Expr>,
    ) -> Result<Option<Value>> {
        let intrinsic = if let Some(options) = options {
            let fields = self.init_fields(Some(options))?;
            ensure_unsupported!(
                fields.len() == 1
                    && fields[0].0 == "mode"
                    && matches!(fields[0].1, Expr::String(mode) if mode == "byob"),
                "getReader supports only {{mode: 'byob'}}"
            );
            Intrinsic::ReadableGetByobReader
        } else {
            Intrinsic::ReadableGetReader
        };
        Ok(self.call_intrinsic(ctx, intrinsic, vec![readable]))
    }

    fn reader_read_byob(
        &mut self,
        ctx: &mut Context,
        reader: Value,
        view: &'s Expr,
        options: Option<&'s Expr>,
    ) -> Result<Option<Value>> {
        let view = self.typed_operand(ctx, view, Kind::Bytes, "a Uint8Array")?;
        let fields = self.init_fields(options)?;
        ensure_unsupported!(
            fields.is_empty() || (fields.len() == 1 && fields[0].0 == "min"),
            "BYOB read supports only {{min}}"
        );
        let minimum = self.number_or(ctx, fields.first().map(|(_, value)| *value), 1.0)?;
        Ok(self.call_intrinsic(ctx, Intrinsic::ReaderReadByob, vec![reader, view, minimum]))
    }
}
