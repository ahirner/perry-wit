//! Value kinds and the ECMAScript conversions between typed MIR values.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum DisplayMode {
    String,
    /// The `String` function, which also converts a symbol.
    StringCall,
    Console,
}

pub(super) fn is_integer64(ctx: &Context, ty: TypeHandle) -> bool {
    ty.deref(ctx)
        .downcast_ref::<IntegerType>()
        .is_some_and(|integer| integer.width() == 64)
}

/// `ty` widened to also admit `state`: `T | undefined` from `T`, and `T | null | undefined`
/// from `T | null`.
pub(super) fn admitting(ctx: &Context, ty: TypeHandle, state: perry_mir::Absence) -> TypeHandle {
    let states = absence(ctx, ty).map_or(state, |existing| existing.join(state));
    let inner = present_type(ctx, ty);
    perry_mir::OptionalType::get_with(ctx, inner, states).into()
}

pub(super) fn result_carrier(
    ctx: &mut Context,
    solved: TypeHandle,
    operands: &[Value],
) -> TypeHandle {
    if !admits_undefined(ctx, solved)
        && !solved.deref(ctx).is::<JsonType>()
        && operands
            .iter()
            .any(|v| admits_undefined(ctx, v.get_type(ctx)))
    {
        admitting(ctx, solved, perry_mir::Absence::Undefined)
    } else {
        solved
    }
}

pub(super) use perry_mir::ValueKind as Kind;

pub(super) fn kind(ctx: &Context, value: Value) -> Result<Kind> {
    Kind::of(ctx, value.get_type(ctx))
        .ok_or_else(|| Diagnostic::unsupported("unsupported value type in expression"))
}

impl<'s> FunctionBuilder<'s, '_> {
    /// Exact integer fields and assignments expose their values as source BigInts.
    pub(super) fn bigint_view(&mut self, ctx: &mut Context, value: Value) -> Value {
        if is_integer64(ctx, value.get_type(ctx)) {
            let bigint = BigIntType::get(ctx).into();
            self.emit_value(NumericCastOp::new(ctx, value, bigint), ctx)
        } else {
            value
        }
    }

    pub(super) fn is_optional(&self, ctx: &Context, value: Value) -> bool {
        optional_value(ctx, value.get_type(ctx)).is_some()
    }

    /// ECMAScript coercion of `T | undefined` for arithmetic, ordering and concatenation:
    /// `undefined` becomes `NaN` or `"undefined"`. Other values pass through.
    pub(super) fn arithmetic(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if let Some(json) = self.json_operand(ctx, value) {
            let primitive = self.primitive_operand(ctx, json, "number")?;
            return Ok(self.intrinsic(ctx, Intrinsic::JsonToNumber, vec![primitive]));
        }
        let Some(inner) = optional_value(ctx, value.get_type(ctx)) else {
            return Ok(value);
        };
        Ok(
            if inner.deref(ctx).is::<pliron::builtin::types::FP64Type>() {
                self.emit_value(ToNumberOp::new(ctx, value), ctx)
            } else if inner.deref(ctx).is::<StringType>() {
                self.emit_value(ToStringOp::new(ctx, value), ctx)
            } else {
                value
            },
        )
    }

    /// ToPrimitive of a dynamic `value` with `hint` ("default", "number" or "string"), by the
    /// runtime module, which calls a guest `valueOf` or `toString`. In a program without function
    /// values, the native operation that takes the value converts it.
    pub(super) fn primitive_operand(
        &mut self,
        ctx: &mut Context,
        value: Value,
        hint: &str,
    ) -> Result<Value> {
        let value = match Kind::of(ctx, value.get_type(ctx)) {
            // A typed object converts through its methods, which the solver boxed.
            Some(Kind::Record) => self.box_json(ctx, value)?,
            _ if value.get_type(ctx).deref(ctx).is::<JsonType>() => value,
            _ => return Ok(value),
        };
        Ok(self.guest_primitive(ctx, value, hint)?.unwrap_or(value))
    }

    /// The primitive returned by guest conversion, when the operand's hooks are reachable.
    fn guest_primitive(
        &mut self,
        ctx: &mut Context,
        value: Value,
        hint: &str,
    ) -> Result<Option<Value>> {
        let Some(target) = self
            .runtime_target(crate::engine::solve::Runtime::ToPrimitive)
            .filter(|target| target.hooks == Some(true))
        else {
            return Ok(None);
        };
        let hint = self.string(ctx, hint);
        self.invoke_runtime(ctx, target, (&[value, hint]).into())
    }

    /// ToPropertyKey of a dynamic `key`: ToPrimitive with the string hint, then a symbol or
    /// the string of another primitive.
    pub(super) fn property_key(&mut self, ctx: &mut Context, key: Value) -> Result<Value> {
        let key = self.primitive_operand(ctx, key, "string")?;
        Ok(self.intrinsic(ctx, Intrinsic::JsonPropertyKey, vec![key]))
    }

    /// ToNumber of a boolean (1 or 0); other values pass through.
    pub(super) fn boolean_number(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if Kind::of(ctx, value.get_type(ctx)) != Some(Kind::Boolean) {
            return Ok(value);
        }
        self.choose(
            ctx,
            pliron::builtin::types::FP64Type::get(ctx).into(),
            value,
            |b, ctx| Ok(b.number(ctx, 1.0)),
            |b, ctx| Ok(b.number(ctx, 0.0)),
        )
    }

    /// Extract the defined value of `T | undefined`, throwing `TypeError` on `undefined`.
    pub(super) fn defined(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if !self.is_optional(ctx, value) {
            return Ok(value);
        }
        let op = UnwrapOp::new(ctx, value).to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }

    /// [`Self::defined`] for a property receiver; MIR rejects one that may still be `null`.
    pub(super) fn receiver(
        &mut self,
        ctx: &mut Context,
        value: Value,
        byte_offset: u32,
    ) -> Result<Value> {
        if !self.is_optional(ctx, value) {
            return Ok(value);
        }
        let locations = &self.shapes.locations;
        let op =
            UnwrapOp::receiver(ctx, value, || locations.member_span(byte_offset)).to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }

    /// Dispatch an optional value, unwrapping only on its present branch.
    pub(super) fn match_optional(
        &mut self,
        ctx: &mut Context,
        value: Value,
        target: TypeHandle,
        undefined: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        null: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        present: impl FnOnce(&mut Self, &mut Context, Value) -> Result<Value>,
    ) -> Result<Value> {
        let is_undefined = self.emit_value(IsUndefinedOp::new(ctx, value), ctx);
        self.choose(ctx, target, is_undefined, undefined, |b, ctx| {
            let is_null = b.emit_value(IsNullOp::new(ctx, value), ctx);
            b.choose(ctx, target, is_null, null, |b, ctx| {
                let defined = b.defined(ctx, value)?;
                present(b, ctx, defined)
            })
        })
    }

    /// View `value` with `undefined` excluded from its absence states (after a `!== undefined` check).
    pub(super) fn strip_undefined(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let ty = value.get_type(ctx);
        match optional_parts(ctx, ty) {
            Some((_, perry_mir::Absence::Undefined)) => self.defined(ctx, value),
            Some((inner, perry_mir::Absence::Both)) => {
                let target =
                    perry_mir::OptionalType::get_with(ctx, inner, perry_mir::Absence::Null).into();
                let is_null = self.emit_value(IsNullOp::new(ctx, value), ctx);
                self.choose(
                    ctx,
                    target,
                    is_null,
                    |b, ctx| Ok(b.emit_value(NullOp::new(ctx, target), ctx)),
                    |b, ctx| {
                        let defined = b.defined(ctx, value)?;
                        b.fit(ctx, defined, target)
                    },
                )
            }
            _ => Ok(value),
        }
    }

    /// View `value` as `T | undefined`.
    pub(super) fn optional(&mut self, ctx: &mut Context, value: Value) -> Value {
        if self.is_optional(ctx, value) {
            value
        } else {
            self.emit_value(WrapOp::new(ctx, value), ctx)
        }
    }

    /// Convert `value` to the type of a typed boundary: wrap into `T | undefined`, or unwrap
    /// (throwing `TypeError` on `undefined`) where `T` is required.
    pub(super) fn fit(
        &mut self,
        ctx: &mut Context,
        value: Value,
        target: TypeHandle,
    ) -> Result<Value> {
        let ty = value.get_type(ctx);
        if target.deref(ctx).is::<JsonType>() {
            return self.box_json(ctx, value);
        }
        let source = present_type(ctx, ty);
        let wanted = present_type(ctx, target);
        if ty != target
            && self.is_optional(ctx, value)
            && (source.deref(ctx).is::<JsonType>()
                || crate::lower::value_unions::is_value_union(ctx, ty)
                || crate::lower::value_unions::is_value_union(ctx, target)
                || perry_mir::typed::<RecordType>(ctx, source)
                    .is_some_and(|r| r.deref(ctx).is_tuple())
                    && wanted.deref(ctx).is::<ArrayType>())
        {
            let Some(states) = absence(ctx, target) else {
                let value = self.defined(ctx, value)?;
                return self.fit(ctx, value, target);
            };
            return self.match_optional(
                ctx,
                value,
                target,
                |b, ctx| {
                    if states.admits_undefined() {
                        Ok(b.emit_value(UndefinedOp::with_type(ctx, target), ctx))
                    } else {
                        let value = b.defined(ctx, value)?;
                        b.fit(ctx, value, target)
                    }
                },
                |b, ctx| {
                    if states.admits_null() {
                        Ok(b.emit_value(NullOp::new(ctx, target), ctx))
                    } else {
                        let value = b.defined(ctx, value)?;
                        b.fit(ctx, value, target)
                    }
                },
                |b, ctx, value| b.fit(ctx, value, target),
            );
        }
        if ty != target
            && crate::lower::value_unions::is_value_union(ctx, wanted)
            && let Some(tag) = perry_mir::value_tag(ctx, ty)
        {
            let payload = perry_mir::VariantType::of(ctx, wanted)
                .to_diag(ctx)?
                .case(tag)
                .flatten()
                .ok_or_else(|| {
                    Diagnostic::new(codes::TYPE_MISMATCH, "value is outside the finite union")
                })?;
            ensure_diag!(
                tag != "object" || ty == payload || perry_mir::can_widen(ctx, ty, payload),
                codes::TYPE_MISMATCH,
                "record alternatives must preserve their layout and identity"
            );
            let value = self.fit(ctx, value, payload)?;
            let boxed = self.emit_value(
                perry_mir::VariantNewOp::new(ctx, wanted, tag, Some(value)),
                ctx,
            );
            return self.fit(ctx, boxed, target);
        }
        if !crate::lower::value_unions::is_value_union(ctx, wanted)
            && crate::lower::value_unions::is_value_union(ctx, ty)
            && perry_mir::VariantType::of(ctx, present_type(ctx, ty))
                .to_diag(ctx)?
                .cases()
                .iter()
                .any(|(_, payload)| *payload == Some(wanted))
        {
            let value = self.defined(ctx, value)?;
            let payload =
                self.emit_value(perry_mir::VariantPayloadOp::new(ctx, value, wanted), ctx);
            return self.fit(ctx, payload, target);
        }
        if target.deref(ctx).is::<perry_mir::ByteInputType>() {
            let convert = if ty.deref(ctx).is::<StringType>() {
                Some(Intrinsic::StringByteInput)
            } else if ty.deref(ctx).is::<BytesType>() {
                Some(Intrinsic::BytesByteInput)
            } else {
                None
            };
            if let Some(convert) = convert {
                return Ok(self.intrinsic(ctx, convert, vec![value]));
            }
        }
        if ty.deref(ctx).is::<JsonType>() && target.deref(ctx).is::<ExceptionType>() {
            return Ok(self.intrinsic(ctx, Intrinsic::JsonToException, vec![value]));
        }
        if ty.deref(ctx).is::<JsonType>()
            && ty != target
            && perry_mir::JsonSchema::supports_descriptor(ctx, target)
        {
            return self.decode_json(ctx, value, target);
        }
        let thrown = present_type(ctx, ty);
        let wanted = present_type(ctx, target);
        if thrown.deref(ctx).is::<ExceptionType>() && thrown != wanted {
            let value = self.emit_value(perry_mir::JsonBoxOp::new(ctx, value), ctx);
            return self.fit(ctx, value, target);
        }
        if (thrown.deref(ctx).is::<BigIntType>() && is_integer64(ctx, wanted))
            || (is_integer64(ctx, thrown) && wanted.deref(ctx).is::<BigIntType>())
        {
            let defined = self.defined(ctx, value)?;
            let casted = self.emit_value(NumericCastOp::new(ctx, defined, wanted), ctx);
            return self.fit(ctx, casted, target);
        }
        let zero_sized_callable = thrown.deref(ctx).is::<FP64Type>()
            .then(|| perry_mir::typed::<RecordType>(ctx, wanted))
            .flatten()
            .filter(|rec| {
                let r = rec.deref(ctx);
                r.kind() == RecordKind::Callable
                    && matches!(r.fields().as_deref(), Ok([(_, field_ty)]) if field_ty.deref(ctx).is::<IntegerType>())
            });
        if let Some(rec) = zero_sized_callable {
            let materialize = |b: &mut Self, ctx: &mut Context| {
                let flag = b.boolean(ctx, true);
                let alloc = b.emit_value(AllocOp::new(ctx, rec, vec![flag]), ctx);
                b.fit(ctx, alloc, target)
            };
            if let Some(states) = absence(ctx, target)
                && self.is_optional(ctx, value)
            {
                return self.match_optional(
                    ctx,
                    value,
                    target,
                    |b, ctx| {
                        if states.admits_undefined() {
                            Ok(b.emit_value(UndefinedOp::with_type(ctx, target), ctx))
                        } else {
                            let _ = b.defined(ctx, value)?;
                            materialize(b, ctx)
                        }
                    },
                    |b, ctx| {
                        if states.admits_null() {
                            Ok(b.emit_value(NullOp::new(ctx, target), ctx))
                        } else {
                            let _ = b.defined(ctx, value)?;
                            materialize(b, ctx)
                        }
                    },
                    |b, ctx, _| materialize(b, ctx),
                );
            }
            let _ = self.defined(ctx, value)?;
            return materialize(self, ctx);
        }
        if ty == target {
            Ok(value)
        } else if ty.deref(ctx).is::<JsonType>() && target.deref(ctx).is::<perry_mir::DateType>() {
            // A dynamic value is a date where it has a date's time value, which `JsonDate` checks.
            Ok(self.intrinsic(ctx, Intrinsic::JsonDate, vec![value]))
        } else if wanted.deref(ctx).is::<JsonType>() && !thrown.deref(ctx).is::<JsonType>() {
            let boxed = self.box_json(ctx, value)?;
            self.fit(ctx, boxed, target)
        } else if optional_value(ctx, target) == Some(ty) {
            Ok(self.emit_value(WrapOp::with_type(ctx, value, target), ctx))
        } else if optional_value(ctx, target).is_some()
            && optional_value(ctx, target) == optional_value(ctx, ty)
        {
            Ok(self.emit_value(OptionalCastOp::new(ctx, value, target), ctx))
        } else if optional_value(ctx, ty).is_some_and(|inner| {
            inner == target
                || perry_mir::can_widen(ctx, inner, target)
                // A JSON value decodes after the `undefined` check, as a present one does: a
                // read of a `T[]` that may have holes is `T | undefined`.
                || inner.deref(ctx).is::<JsonType>()
                    && !admits_undefined(ctx, target)
                    && perry_mir::JsonSchema::supports_descriptor(ctx, target)
        }) {
            let value = self.defined(ctx, value)?;
            self.fit(ctx, value, target)
        } else if perry_mir::can_widen(ctx, ty, target) {
            Ok(self.emit_value(perry_mir::AggregateViewOp::new(ctx, value, target), ctx))
        } else {
            // A value that never materializes takes any type.
            if self.never_values.contains(&value) {
                return Ok(if admits_undefined(ctx, target) {
                    self.emit_value(UndefinedOp::with_type(ctx, target), ctx)
                } else {
                    self.emit_value(UndefOp::new(ctx, target), ctx)
                });
            }
            let source = present_type(ctx, ty);
            let wanted = present_type(ctx, target);
            if (ty == source || absence(ctx, ty) == Some(perry_mir::Absence::Undefined))
                && let Some(dst_rec) = record_projection(ctx, source, wanted)
                && (!dst_rec.deref(ctx).fields().to_diag(ctx)?.is_empty()
                    || self.shapes.class_of_type(ctx, wanted).is_some())
            {
                let source = self.defined(ctx, value)?;
                let record = self.copy_record(ctx, source, dst_rec, Self::fit)?;
                return self.fit(ctx, record, target);
            }
            // A tuple converts to the array of its elements, as positional records convert.
            if ty == source
                && let Some(tuple) = perry_mir::typed::<RecordType>(ctx, source)
                && tuple.deref(ctx).is_tuple()
                && let Some(array) = perry_mir::typed::<ArrayType>(ctx, wanted)
            {
                let element = array.deref(ctx).element();
                let names: Vec<String> = (tuple.deref(ctx).fields().to_diag(ctx)?.iter())
                    .map(|(name, _)| name.clone())
                    .collect();
                let mut items = Vec::with_capacity(names.len());
                for name in &names {
                    let item = self.record_field(ctx, value, name)?;
                    items.push(self.fit(ctx, item, element)?);
                }
                let array = self.emit_value(ArrayNewOp::new(ctx, element, items), ctx);
                return self.fit(ctx, array, target);
            }
            let actual = self.shapes.describe_type(ctx, ty);
            let expected = self.shapes.describe_type(ctx, target);
            bail_diag!(
                codes::TYPE_MISMATCH,
                "value type {actual} differs from the expected type {expected}"
            )
        }
    }

    /// Convert an export's result to its WIT type as [`Self::fit`] does, also through the
    /// elements of arrays, the fields of records and the payloads of options, choosing by the
    /// representation of each dynamic part: an array of numbers at a `Uint8Array` part converts
    /// as `new Uint8Array(array)` does, a byte view passes through, and `null`, `undefined` or a
    /// missing property at an option is the absent WIT value.
    pub(super) fn boundary_fit(
        &mut self,
        ctx: &mut Context,
        value: Value,
        target: TypeHandle,
    ) -> Result<Value> {
        let ty = value.get_type(ctx);
        let elements =
            |ty| perry_mir::typed::<ArrayType>(ctx, ty).map(|array| array.deref(ctx).element());
        if let (Some(from), Some(to)) = (elements(ty), elements(target))
            && from != to
        {
            use crate::lower::control_flow::{ArrayOutput, Holes, Input};
            let converted = self.collect_items(
                ctx,
                Input::Array(value, Holes::Dense),
                |b, ctx, item, _, _| b.boundary_fit(ctx, item, to).map(ArrayOutput::Item),
            )?;
            return self.fit(ctx, converted, target);
        }
        // An absent dynamic value is the dynamic value `undefined`, which converts as one.
        if optional_value(ctx, ty).is_some_and(|payload| payload.deref(ctx).is::<JsonType>()) {
            let boxed = self.box_json(ctx, value)?;
            return self.boundary_fit(ctx, boxed, target);
        }
        if ty.deref(ctx).is::<JsonType>() && ty != target {
            if target.deref(ctx).is::<BytesType>() {
                let array = self.intrinsic(ctx, Intrinsic::JsonIsArray, vec![value]);
                return self.choose(
                    ctx,
                    target,
                    array,
                    |b, ctx| {
                        let absent = b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
                        let bytes = vec![value, absent, absent];
                        Ok(b.intrinsic(ctx, Intrinsic::JsonBytesNew, bytes))
                    },
                    |b, ctx| b.fit(ctx, value, target),
                );
            }
            if let Some((payload, states)) = perry_mir::optional_parts(ctx, target) {
                let nullish = self.is_nullish(ctx, value)?;
                return self.choose(
                    ctx,
                    target,
                    nullish,
                    |b, ctx| {
                        Ok(if states.admits_null() {
                            b.emit_value(NullOp::new(ctx, target), ctx)
                        } else {
                            b.emit_value(UndefinedOp::with_type(ctx, target), ctx)
                        })
                    },
                    |b, ctx| {
                        let present = b.boundary_fit(ctx, value, payload)?;
                        b.fit(ctx, present, target)
                    },
                );
            }
            if let Some(parts) = self.dynamic_parts(ctx, target)? {
                let decoded = self.decode_json(ctx, value, parts)?;
                return self.boundary_fit(ctx, decoded, target);
            }
        }
        if ty != target
            && let Some(record) = record_projection(ctx, ty, target)
        {
            let record = self.copy_record(ctx, value, record, Self::boundary_fit)?;
            return self.fit(ctx, record, target);
        }
        self.fit(ctx, value, target)
    }

    /// `ty` with each `Uint8Array` part and each option in arrays, objects and tuples replaced by
    /// a dynamic value, or `None` when it has no such part. A dynamic export result decodes to
    /// this type, so that [`Self::boundary_fit`] then converts each part by its representation.
    /// The decoder admits only the absence states of its target, while an option at the
    /// boundary also takes a missing property.
    fn dynamic_parts(&mut self, ctx: &mut Context, ty: TypeHandle) -> Result<Option<TypeHandle>> {
        if ty.deref(ctx).is::<BytesType>() || optional_value(ctx, ty).is_some() {
            return Ok(Some(JsonType::get(ctx).into()));
        }
        if let Some(array) = perry_mir::typed::<ArrayType>(ctx, ty) {
            let element = array.deref(ctx).element();
            let parts = self.dynamic_parts(ctx, element)?;
            return Ok(parts.map(|element| ArrayType::get(ctx, element).into()));
        }
        let Some(record) = perry_mir::typed::<RecordType>(ctx, ty).filter(|record| {
            matches!(
                record.deref(ctx).kind(),
                RecordKind::Object | RecordKind::Tuple
            )
        }) else {
            return Ok(None);
        };
        let kind = record.deref(ctx).kind();
        let fields = record.deref(ctx).fields().to_diag(ctx)?.to_vec();
        let mut dynamic = false;
        let mut parts = Vec::with_capacity(fields.len());
        for (name, field) in fields {
            let part = self.dynamic_parts(ctx, field)?;
            dynamic |= part.is_some();
            parts.push((name, part.unwrap_or(field)));
        }
        if !dynamic {
            return Ok(None);
        }
        let record = self.shapes.records.structural(ctx, kind, parts);
        Ok(Some(record.to_diag(ctx)?.into()))
    }

    /// An expression that must be a string (`undefined` throws `TypeError`).
    pub(super) fn string_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        self.typed_operand(ctx, expr, Kind::String, "a string")
    }

    /// The message an Error constructor stores: ToString of `message`, or none, which an
    /// optional string leaves absent, when it is `undefined`.
    pub(super) fn error_message(&mut self, ctx: &mut Context, message: &'s Expr) -> Result<Value> {
        let value = self.expression(ctx, message)?;
        if Kind::of(ctx, value.get_type(ctx)) == Some(Kind::String) {
            return Ok(value);
        }
        let undefined = self.is_undefined(ctx, value)?;
        let optional = perry_mir::OptionalType::get(ctx, StringType::get(ctx).into()).into();
        self.choose(
            ctx,
            optional,
            undefined,
            |b, ctx| Ok(b.no_error_message(ctx)),
            |b, ctx| {
                let text = b.display(ctx, value)?;
                b.fit(ctx, text, optional)
            },
        )
    }

    /// An error's message as an optional string: absent when missing or undefined.
    pub(super) fn optional_error_message(
        &mut self,
        ctx: &mut Context,
        message: Option<&'s Expr>,
    ) -> Result<Value> {
        let Some(message) = message else {
            return Ok(self.no_error_message(ctx));
        };
        let value = self.error_message(ctx, message)?;
        let optional = perry_mir::OptionalType::get(ctx, StringType::get(ctx).into()).into();
        self.fit(ctx, value, optional)
    }

    /// The absent message of an Error constructed without one.
    pub(super) fn no_error_message(&mut self, ctx: &mut Context) -> Value {
        let optional = perry_mir::OptionalType::get(ctx, StringType::get(ctx).into()).into();
        self.emit_value(UndefinedOp::with_type(ctx, optional), ctx)
    }

    /// An ECMAScript number used as an array index (out-of-bounds reads yield `undefined`).
    pub(super) fn index(&mut self, ctx: &mut Context, index: &'s Expr) -> Result<Value> {
        let index = self.expression(ctx, index)?;
        self.checked_number(ctx, index, "array indices must be numbers")
    }

    /// An expression used as a number (`undefined` becomes `NaN`).
    pub(super) fn number_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let value = self.expression(ctx, expr)?;
        self.require_number(ctx, value)
    }

    pub(super) fn require_number(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        self.checked_number(ctx, value, "a number is required here")
    }

    pub(super) fn checked_number(
        &mut self,
        ctx: &mut Context,
        value: Value,
        message: &str,
    ) -> Result<Value> {
        let value = self.arithmetic(ctx, value)?;
        ensure_diag!(
            kind(ctx, value)? == Kind::Number,
            codes::TYPE_MISMATCH,
            "{message}"
        );
        Ok(value)
    }

    /// An optional numeric argument, or `default`.
    pub(super) fn number_or(
        &mut self,
        ctx: &mut Context,
        expr: Option<&'s Expr>,
        default: f64,
    ) -> Result<Value> {
        match expr {
            Some(Expr::Undefined) | None => Ok(self.number(ctx, default)),
            Some(expr) => self.number_operand(ctx, expr),
        }
    }

    pub(super) fn defined_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let value = self.expression(ctx, expr)?;
        self.defined(ctx, value)
    }

    pub(super) fn coerced_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        target: TypeHandle,
    ) -> Result<Value> {
        let value = self.expression_with(ctx, expr, Some(target))?;
        self.fit(ctx, value, target)
    }

    pub(super) fn typed_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        want: Kind,
        what: &str,
    ) -> Result<Value> {
        let value = self.defined_operand(ctx, expr)?;
        ensure_diag!(
            kind(ctx, value)? == want,
            codes::TYPE_MISMATCH,
            "{what} is required here"
        );
        Ok(value)
    }

    /// ECMAScript `ToString` of a primitive, as `console.log` and `+` display it.
    pub(super) fn display(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        self.display_as(ctx, value, DisplayMode::String)
    }

    pub(super) fn display_as(
        &mut self,
        ctx: &mut Context,
        value: Value,
        mode: DisplayMode,
    ) -> Result<Value> {
        if let Some(inner) = optional_value(ctx, value.get_type(ctx)) {
            if inner.deref(ctx).is::<StringType>() {
                return Ok(self.emit_value(ToStringOp::new(ctx, value), ctx));
            }
            let ty = StringType::get(ctx).into();
            return self.match_optional(
                ctx,
                value,
                ty,
                |b, ctx| Ok(b.string(ctx, "undefined")),
                |b, ctx| Ok(b.string(ctx, "null")),
                |b, ctx, defined| b.display_as(ctx, defined, mode),
            );
        }
        if kind(ctx, value)? == Kind::Exception && !matches!(mode, DisplayMode::Console) {
            let (cases, symbol) = self
                .shapes
                .specialization
                .exception_displays(self.frame.owner, self.runtime_site);
            return self.display_exception(ctx, value, mode, cases, symbol);
        }
        self.display_uncached(ctx, value, mode)
    }

    fn display_exception(
        &mut self,
        ctx: &mut Context,
        value: Value,
        mode: DisplayMode,
        cases: &[crate::engine::solve::ExceptionDisplay],
        symbol: bool,
    ) -> Result<Value> {
        use crate::engine::types::Idx;
        let Some((case, rest)) = cases.split_first() else {
            if self.shapes.specialization.instances.dispatcher.is_none()
                && !(symbol && self.shapes.specialization.flags.throws_symbol)
            {
                return Ok(self.intrinsic(ctx, Intrinsic::ExceptionDisplay, vec![value]));
            }
            // A boxed symbol or a guest conversion method needs the original value here.
            let view = self.intrinsic(ctx, Intrinsic::ExceptionView, vec![value]);
            let plain = self.is_undefined(ctx, view)?;
            return self.choose(
                ctx,
                StringType::get(ctx).into(),
                plain,
                |b, ctx| Ok(b.intrinsic(ctx, Intrinsic::ExceptionDisplay, vec![value])),
                |b, ctx| b.display_as(ctx, view, mode),
            );
        };
        let ty = self.shapes.resolved_binding(case.receiver)?.carrier;
        let receiver = self.emit_value(
            perry_mir::ExceptionReceiverOp::new(ctx, value, case.receiver.index() as u32, ty),
            ctx,
        );
        let absent = self.is_null(ctx, receiver)?;
        self.choose(
            ctx,
            StringType::get(ctx).into(),
            absent,
            |b, ctx| b.display_exception(ctx, value, mode, rest, symbol),
            |b, ctx| {
                let Some(call) = case.method else {
                    return Ok(b.string(ctx, "[object Object]"));
                };
                let owner = b.defined(ctx, receiver)?;
                let callee = call
                    .needs_value()
                    .then(|| b.record_field(ctx, owner, "toString"))
                    .transpose()?;
                let primitive = call.invoke(
                    b,
                    ctx,
                    callee,
                    Some(owner),
                    super::calls::CallArguments::Values(&[]),
                )?;
                match primitive {
                    Some(value) => b.display_as(ctx, value, DisplayMode::String),
                    None => Ok(b.string(ctx, "undefined")),
                }
            },
        )
    }

    fn display_uncached(
        &mut self,
        ctx: &mut Context,
        value: Value,
        mode: DisplayMode,
    ) -> Result<Value> {
        Ok(match kind(ctx, value)? {
            Kind::BigInt => {
                let value = self.bigint_view(ctx, value);
                self.intrinsic(ctx, Intrinsic::BigIntDisplay, vec![value])
            }
            Kind::String => value,
            Kind::Exception => self.intrinsic(ctx, Intrinsic::ExceptionDisplay, vec![value]),
            Kind::Number => self.intrinsic(
                ctx,
                match mode {
                    DisplayMode::String | DisplayMode::StringCall => Intrinsic::NumberToString,
                    DisplayMode::Console => Intrinsic::NumberInspect,
                },
                vec![value],
            ),
            Kind::Boolean => self.choose_string(
                ctx,
                value,
                |b, ctx| Ok(b.string(ctx, "true")),
                |b, ctx| Ok(b.string(ctx, "false")),
            )?,
            _ if !matches!(mode, DisplayMode::Console) => {
                let value = self.box_json(ctx, value)?;
                let primitive = self.guest_primitive(ctx, value, "string")?;
                let (display, args) = match (mode, primitive) {
                    (DisplayMode::StringCall, Some(p)) => {
                        (Intrinsic::JsonPrimitiveString, vec![value, p])
                    }
                    (DisplayMode::StringCall, None) => (Intrinsic::JsonString, vec![value, value]),
                    (_, Some(p)) => (Intrinsic::JsonPrimitiveDisplay, vec![p]),
                    (_, None) => (Intrinsic::JsonDisplay, vec![value]),
                };
                self.intrinsic(ctx, display, args)
            }
            // Node inspects a Temporal value, which has no own properties, by its tag.
            kind @ (Kind::Instant | Kind::PlainDate | Kind::PlainDateTime) => {
                self.string(ctx, &format!("Object [{}] {{}}", kind.label()))
            }
            _ => {
                let value = self.box_json(ctx, value)?;
                self.intrinsic(ctx, Intrinsic::JsonDisplay, vec![value])
            }
        })
    }

    /// `typeof value`, including the active case of a closed primitive union.
    pub(super) fn type_of(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if optional_value(ctx, value.get_type(ctx)).is_some() {
            let ty = StringType::get(ctx).into();
            return self.match_optional(
                ctx,
                value,
                ty,
                |b, ctx| Ok(b.string(ctx, "undefined")),
                |b, ctx| Ok(b.string(ctx, "object")),
                |b, ctx, defined| b.type_of(ctx, defined),
            );
        }
        if value.get_type(ctx).deref(ctx).is::<PromiseType>() {
            return Ok(self.string(ctx, "object"));
        }
        let name = match kind(ctx, value)? {
            Kind::ValueUnion => {
                return Ok(self.emit_value(perry_mir::VariantTagOp::new(ctx, value), ctx));
            }
            Kind::BigInt => "bigint",
            Kind::Number => "number",
            Kind::String => "string",
            Kind::Boolean => "boolean",
            Kind::Json | Kind::Exception => {
                let value = self.box_json(ctx, value)?;
                return Ok(self.intrinsic(ctx, Intrinsic::JsonTypeOf, vec![value]));
            }
            Kind::Record
                if perry_mir::typed::<RecordType>(ctx, value.get_type(ctx))
                    .is_some_and(|r| r.deref(ctx).kind() == RecordKind::Callable) =>
            {
                "function"
            }
            _ => "object",
        };
        Ok(self.string(ctx, name))
    }
}

/// A named destination record whose fields all exist in the named source record.
fn record_projection(
    ctx: &Context,
    source: TypeHandle,
    wanted: TypeHandle,
) -> Option<TypedHandle<RecordType>> {
    let src_rec = perry_mir::typed::<RecordType>(ctx, source)?;
    let dst_rec = perry_mir::typed::<RecordType>(ctx, wanted)?;
    let (src, dst) = (src_rec.deref(ctx), dst_rec.deref(ctx));
    if src.kind() == RecordKind::Callable && dst.kind() == RecordKind::Callable {
        return Some(dst_rec);
    }
    let fields = src.fields().ok()?;
    if src.is_tuple() || dst.is_tuple() {
        // Positional records convert element by element.
        let same = src.kind() == dst.kind() && fields.len() == dst.fields().ok()?.len();
        return same.then_some(dst_rec);
    }
    dst.fields()
        .ok()?
        .iter()
        .all(|(name, _)| fields.iter().any(|(source, _)| source == name))
        .then_some(dst_rec)
}

/// The settled type of `Promise<void>`: `undefined` as `number | undefined`.
pub(super) fn void_type(ctx: &Context) -> TypeHandle {
    let number = FP64Type::get(ctx).into();
    perry_mir::OptionalType::get(ctx, number).into()
}

impl Shapes<'_> {
    fn describe_type(&self, ctx: &Context, ty: TypeHandle) -> String {
        if let Some(map) = self.boxed_collection(ctx, ty, crate::source::CollectionKind::Map) {
            let [k, v] = map.fields;
            format!(
                "Map<{}, {}>",
                self.describe_type(ctx, k),
                self.describe_type(ctx, v)
            )
        } else if self
            .boxed_collection(ctx, ty, crate::source::CollectionKind::Set)
            .is_some()
        {
            "Set".into()
        } else if let Some((k, v, _)) = super::collections::dict_entry_types(ctx, ty) {
            format!(
                "Record<{}, {}>",
                self.describe_type(ctx, k),
                self.describe_type(ctx, v)
            )
        } else {
            ty.disp(ctx).to_string()
        }
    }
}
