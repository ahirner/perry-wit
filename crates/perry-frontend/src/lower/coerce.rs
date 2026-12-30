//! Value kinds and the ECMAScript conversions between typed MIR values.
use super::*;
use crate::engine::solve::Runtime;
use perry_mir::join::Monotone;

enum Primitive {
    Guest(Value),
    Builtin(Value),
}

#[derive(Clone, Copy)]
pub(super) enum DisplayMode {
    String,
    Addition,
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
pub(super) fn admitting(ctx: &Context, ty: TypeHandle, state: Absence) -> TypeHandle {
    if ty.deref(ctx).is::<JsonType>() {
        return ty;
    }
    perry_mir::OptionalType::get_with(ctx, ty, state).into()
}

pub(super) fn result_carrier(
    ctx: &mut Context,
    solved: TypeHandle,
    operands: &[Value],
) -> TypeHandle {
    if operands
        .iter()
        .any(|v| admits_undefined(ctx, v.get_type(ctx)))
    {
        admitting(ctx, solved, Absence::Undefined)
    } else {
        solved
    }
}

pub(super) use perry_mir::ValueKind as Kind;

pub(super) fn kind(ctx: &Context, value: Value) -> Result<Kind> {
    Kind::of(ctx, value.get_type(ctx))
        .ok_or_else(|| Diagnostic::unsupported("unsupported value type in expression"))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Side {
    Host,
    Guest,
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

    /// ToPrimitive of a dynamic `value` with `hint` ("default", "number" or "string"), by the
    /// runtime module, which calls a guest `valueOf` or `toString`. In a program without function
    /// values, the native operation that takes the value converts it.
    pub(super) fn primitive_operand(
        &mut self,
        ctx: &mut Context,
        value: Value,
        hint: &str,
    ) -> Result<Value> {
        let ty = present_type(ctx, value.get_type(ctx));
        let scalar = |ty| Kind::of(ctx, ty).is_none_or(|kind| kind.scalar().is_some());
        let native = match Kind::of(ctx, ty) {
            Some(Kind::ValueUnion) => (perry_mir::variant_cases(ctx, ty).to_diag(ctx)?.iter())
                .all(|(_, payload)| payload.is_none_or(scalar)),
            kind => kind.is_none_or(Kind::converts_natively),
        };
        if native {
            return Ok(value);
        }
        let value = self.box_json(ctx, value)?;
        let (Primitive::Guest(result) | Primitive::Builtin(result)) =
            self.primitive(ctx, value, hint)?;
        Ok(result)
    }

    fn primitive(&mut self, ctx: &mut Context, value: Value, hint: &str) -> Result<Primitive> {
        if let Some(target) = self.runtime_target(crate::engine::solve::Runtime::ToPrimitive) {
            let hint = self.string(ctx, hint);
            if let Some(primitive) = self.call_instance(ctx, target, &[value, hint])? {
                return Ok(Primitive::Guest(primitive));
            }
        }
        let value = self.intrinsic(ctx, Intrinsic::JsonPrimitiveValue, vec![value]);
        Ok(Primitive::Builtin(value))
    }

    /// ToPropertyKey of a dynamic `key`: ToPrimitive with the string hint, then a symbol or
    /// the string of another primitive.
    pub(super) fn property_key(&mut self, ctx: &mut Context, key: Value) -> Result<Value> {
        let key = self.primitive_operand(ctx, key, "string")?;
        Ok(self.intrinsic(ctx, Intrinsic::JsonPropertyKey, vec![key]))
    }

    /// Extract the defined value of `T | undefined`, throwing `TypeError` on `undefined`.
    pub(super) fn defined(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if !self.is_optional(ctx, value) {
            return Ok(value);
        }
        let op = UnwrapOp::new(ctx, value).to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }

    /// [`Self::defined`] for a property receiver; MIR diagnoses a possibly null TypeScript receiver.
    pub(super) fn receiver(
        &mut self,
        ctx: &mut Context,
        site: &Expr,
        value: Value,
        byte_offset: u32,
    ) -> Result<Value> {
        if !self.is_optional(ctx, value) {
            return Ok(value);
        }
        let locations = &self.shapes.locations;
        use crate::engine::types::LocalFlags;
        let plans = &self.shapes.specialization.instances;
        let asserted = if let Some((Expr::LocalGet(id), _)) = hir_compat::member(site) {
            let info = plans.local(*id)?;
            info.flags.contains(LocalFlags::NON_NULL_ASSERTION) && !info.reassigned()
        } else {
            false
        };
        let op = if locations.is_javascript(byte_offset)
            || asserted
            || plans.expressions().declares_present_receiver(site)
            || locations.asserted_receiver(byte_offset)
        {
            UnwrapOp::new(ctx, value)
        } else {
            UnwrapOp::receiver(ctx, value, || locations.member_span(byte_offset))
        }
        .to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }

    /// Convert only reachable values, unwrapping optionals on the present branch.
    pub(super) fn map_present(
        &mut self,
        ctx: &mut Context,
        value: Value,
        target: TypeHandle,
        absent: impl Fn(&mut Self, &mut Context, Absent) -> Result<Value>,
        present: impl FnOnce(&mut Self, &mut Context, Value) -> Result<Value>,
    ) -> Result<Value> {
        let ty = value.get_type(ctx);
        let Some((inner, states)) = optional_parts(ctx, ty) else {
            return if ty.deref(ctx).is::<NeverType>() {
                self.fit(ctx, value, target)
            } else {
                present(self, ctx, value)
            };
        };
        let last = |b: &mut Self, ctx: &mut Context| {
            let state = states.prefer_null();
            if inner.deref(ctx).is::<NeverType>() {
                return absent(b, ctx, state);
            }
            let test = b.emit_value(
                IsAbsentOp::new(ctx, Absence::matching(state, false), value),
                ctx,
            );
            b.choose(
                ctx,
                target,
                test,
                |b, ctx| absent(b, ctx, state),
                |b, ctx| {
                    let v = b.defined(ctx, value)?;
                    present(b, ctx, v)
                },
            )
        };
        if states != Absence::Both {
            return last(self, ctx);
        }
        let undefined = self.emit_value(IsAbsentOp::new(ctx, Absence::Undefined, value), ctx);
        self.choose(
            ctx,
            target,
            undefined,
            |b, ctx| absent(b, ctx, Absent::Undefined),
            last,
        )
    }

    pub(super) fn test_present(
        &mut self,
        ctx: &mut Context,
        value: Value,
        predicate: impl FnOnce(&mut Self, &mut Context, Value) -> Result<Value>,
    ) -> Result<Value> {
        let boolean = IntegerType::get(ctx, 1, Signedness::Signless).into();
        self.map_present(
            ctx,
            value,
            boolean,
            |b, ctx, _| Ok(b.boolean(ctx, false)),
            predicate,
        )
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
        if ty == target {
            return Ok(value);
        }
        // A value that never materializes takes any type.
        if ty.deref(ctx).is::<NeverType>() {
            return Ok(if admits_undefined(ctx, target) {
                self.emit_value(UndefinedOp::with_type(ctx, target), ctx)
            } else {
                self.emit_value(UndefOp::new(ctx, target), ctx)
            });
        }
        if target.deref(ctx).is::<JsonType>() {
            return self.box_json(ctx, value);
        }
        let source = present_type(ctx, ty);
        let wanted = present_type(ctx, target);
        if ty.deref(ctx).is::<JsonType>() && !target.deref(ctx).is::<ExceptionType>() {
            if perry_mir::JsonSchema::supports_descriptor(ctx, target) {
                return self.unbox_json(ctx, value, target);
            }
            if target.deref(ctx).is::<perry_mir::DateType>() {
                return Ok(self.intrinsic(ctx, Intrinsic::JsonDate, vec![value]));
            }
            if target.deref(ctx).is::<perry_mir::ByteInputType>() {
                let bytes = self.intrinsic(ctx, Intrinsic::JsonIsBytes, vec![value]);
                return self.choose(
                    ctx,
                    target,
                    bytes,
                    |b, ctx| b.decode_json(ctx, value, BytesType::get(ctx).into()),
                    |b, ctx| b.decode_json(ctx, value, StringType::get(ctx).into()),
                );
            }
        }
        if source == wanted {
            if target == wanted {
                return self.defined(ctx, value);
            }
            return Ok(if ty == source {
                self.emit_value(WrapOp::with_type(ctx, value, target), ctx)
            } else {
                self.emit_value(OptionalCastOp::new(ctx, value, target), ctx)
            });
        }
        if wanted.deref(ctx).is::<NeverType>() && ty == source {
            let undefined = self.absent_literal(ctx, Absent::Undefined, None)?;
            let never = self.defined(ctx, undefined)?;
            return self.fit(ctx, never, target);
        }
        if let Some(stored) = self.stored_object(ctx, value, target) {
            return Ok(stored);
        }
        if let (Some(from), Some(to)) = (
            perry_mir::typed::<RecordType>(ctx, ty),
            perry_mir::typed::<RecordType>(ctx, wanted),
        ) && from.deref(ctx).kind() == RecordKind::Callable
            && to.deref(ctx).kind() == RecordKind::Callable
        {
            let function = self.copy_record(ctx, value, to, Self::fit)?;
            return self.fit(ctx, function, target);
        }
        if wanted.deref(ctx).is::<JsonType>() {
            let boxed = self.box_json(ctx, value)?;
            return self.fit(ctx, boxed, target);
        }
        if ty != source {
            return self.fit_present(ctx, value, target, Self::fit);
        }
        if crate::lower::value_unions::is_value_union(ctx, wanted)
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
        if crate::lower::value_unions::is_value_union(ctx, ty)
            && perry_mir::projected_cases(ctx, ty, wanted).is_ok()
        {
            let payload =
                self.emit_value(perry_mir::VariantPayloadOp::new(ctx, value, wanted), ctx);
            return self.fit(ctx, payload, target);
        }
        if let Some(shared) = crate::lower::value_unions::shared_members(ctx, ty, wanted) {
            let value = self.fit(ctx, value, shared)?;
            return self.fit(ctx, value, target);
        }
        if target.deref(ctx).is::<perry_mir::ByteInputType>()
            && let Some(view) = self.byte_input(ctx, value, target)?
        {
            return Ok(view);
        }
        if target.deref(ctx).is::<ExceptionType>() {
            let payload = self.box_json(ctx, value)?;
            return Ok(self.intrinsic(ctx, Intrinsic::JsonToException, vec![payload]));
        }
        if ty.deref(ctx).is::<ExceptionType>() {
            let value = self.json_argument(ctx, value);
            return self.fit(ctx, value, target);
        }
        if (source.deref(ctx).is::<BigIntType>() && is_integer64(ctx, wanted))
            || (is_integer64(ctx, source) && wanted.deref(ctx).is::<BigIntType>())
        {
            let casted = self.emit_value(NumericCastOp::new(ctx, value, wanted), ctx);
            return self.fit(ctx, casted, target);
        }
        let actual = self.shapes.describe_type(ctx, ty);
        let expected = self.shapes.describe_type(ctx, target);
        bail_diag!(
            codes::TYPE_MISMATCH,
            "value type {actual} differs from the expected type {expected}"
        )
    }

    fn byte_input(
        &mut self,
        ctx: &mut Context,
        value: Value,
        view: TypeHandle,
    ) -> Result<Option<Value>> {
        let ty = value.get_type(ctx);
        let convert = if ty.deref(ctx).is::<StringType>() {
            Intrinsic::StringByteInput
        } else if ty.deref(ctx).is::<BytesType>() {
            Intrinsic::BytesByteInput
        } else if crate::lower::value_unions::is_value_union(ctx, ty) {
            let member = |b: &mut Self, ctx: &mut Context, member| {
                let member = b.fit(ctx, value, member)?;
                b.fit(ctx, member, view)
            };
            let tag = self.emit_value(perry_mir::VariantTagOp::new(ctx, value), ctx);
            let text = self.string(ctx, perry_mir::ValueClass::String.type_of().name());
            let is_text = self.compare(ctx, CompareKind::Eq, tag, text);
            let chosen = self.choose(
                ctx,
                view,
                is_text,
                |b, ctx| member(b, ctx, StringType::get(ctx).into()),
                |b, ctx| member(b, ctx, BytesType::get(ctx).into()),
            )?;
            return Ok(Some(chosen));
        } else {
            return Ok(None);
        };
        Ok(Some(self.intrinsic(ctx, convert, vec![value])))
    }

    fn fit_present(
        &mut self,
        ctx: &mut Context,
        value: Value,
        target: TypeHandle,
        convert: impl Fn(&mut Self, &mut Context, Value, TypeHandle) -> Result<Value>,
    ) -> Result<Value> {
        let Some(states) = absence(ctx, target) else {
            let value = self.defined(ctx, value)?;
            return convert(self, ctx, value, target);
        };
        self.map_present(
            ctx,
            value,
            target,
            |b, ctx, state| {
                if Absence::matching(state, false).is_subset_of(states) {
                    b.absent_literal(ctx, state, Some(target))
                } else {
                    let value = b.defined(ctx, value)?;
                    convert(b, ctx, value, target)
                }
            },
            |b, ctx, value| convert(b, ctx, value, target),
        )
    }

    pub(super) fn view(
        &mut self,
        ctx: &mut Context,
        value: Value,
        target: TypeHandle,
    ) -> Option<Value> {
        perry_mir::can_widen(ctx, value.get_type(ctx), target)
            .then(|| self.emit_value(perry_mir::AggregateViewOp::new(ctx, value, target), ctx))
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
        side: Side,
    ) -> Result<Value> {
        let ty = value.get_type(ctx);
        if perry_mir::can_widen(ctx, ty, target) {
            return self.fit(ctx, value, target);
        }
        let wanted = present_type(ctx, target);
        let elements =
            |ty| perry_mir::typed::<ArrayType>(ctx, ty).map(|array| array.deref(ctx).element());
        if let (Some(from), Some(to)) = (elements(ty), elements(wanted))
            && from != to
        {
            use crate::lower::control_flow::{ArrayOutput, Holes, Input};
            let converted = self.collect_items(
                ctx,
                Input::Array(value, Holes::Dense),
                |b, ctx, item, _, _| b.boundary_fit(ctx, item, to, side).map(ArrayOutput::Item),
            )?;
            return self.fit(ctx, converted, target);
        }
        let slots = |ty| {
            let record = perry_mir::typed::<RecordType>(ctx, ty)?;
            let record = record.deref(ctx);
            record
                .is_tuple()
                .then(|| record.fields().ok().map(<[_]>::to_vec))?
        };
        if let (Some(slots), Some(element)) = (slots(ty), elements(wanted)) {
            let mut items = Vec::with_capacity(slots.len());
            for (slot, _) in &slots {
                let item = self.record_field(ctx, value, slot)?;
                items.push(self.boundary_fit(ctx, item, element, side)?);
            }
            let converted = self.emit_value(ArrayNewOp::new(ctx, element, items), ctx);
            return self.fit(ctx, converted, target);
        }
        if elements(ty).is_some()
            && let Some(slots) = slots(wanted)
            && let Some(record) = perry_mir::typed::<RecordType>(ctx, wanted)
        {
            let length = self.array_length(ctx, value);
            let expected = self.number(ctx, slots.len() as f64);
            let differs = self.compare(ctx, CompareKind::Ne, length, expected);
            let message = "The array does not have the length of its tuple type";
            self.raise_if(ctx, differs, ErrorKind::TypeError, message);
            let mut items = Vec::with_capacity(slots.len());
            for (index, (_, slot)) in slots.into_iter().enumerate() {
                let index = self.number(ctx, index as f64);
                let item = self.array_value(ctx, value, index)?;
                items.push(self.boundary_fit(ctx, item, slot, side)?);
            }
            let converted = self.emit_value(AllocOp::new(ctx, record, items), ctx);
            return self.fit(ctx, converted, target);
        }
        // An absent dynamic value is the dynamic value `undefined`, which converts as one.
        if optional_value(ctx, ty).is_some_and(|payload| payload.deref(ctx).is::<JsonType>()) {
            let boxed = self.box_json(ctx, value)?;
            return self.boundary_fit(ctx, boxed, target, side);
        }
        if let (Some(from), Some(to)) = (absence(ctx, ty), absence(ctx, target))
            && !from.is_subset_of(to)
        {
            return self.map_present(
                ctx,
                value,
                target,
                |b, ctx, _| b.absent_literal(ctx, to.prefer_null(), Some(target)),
                |b, ctx, value| b.boundary_fit(ctx, value, target, side),
            );
        }
        if optional_value(ctx, ty).is_some() && present_type(ctx, ty) != wanted {
            return self.fit_present(ctx, value, target, |b, ctx, value, target| {
                b.boundary_fit(ctx, value, target, side)
            });
        }
        if ty.deref(ctx).is::<JsonType>() && ty != target {
            if target.deref(ctx).is::<BytesType>()
                || target.deref(ctx).is::<perry_mir::ByteInputType>()
            {
                let array = self.intrinsic(ctx, Intrinsic::JsonIsArray, vec![value]);
                return self.choose(
                    ctx,
                    target,
                    array,
                    |b, ctx| Ok(b.intrinsic(ctx, Intrinsic::JsonArrayBytes, vec![value])),
                    |b, ctx| b.fit(ctx, value, target),
                );
            }
            if let Some((payload, states)) = perry_mir::optional_parts(ctx, target) {
                let nullish = self.absence_match(ctx, value, Absence::Both)?;
                return self.choose(
                    ctx,
                    target,
                    nullish,
                    |b, ctx| b.absent_literal(ctx, states.prefer_null(), Some(target)),
                    |b, ctx| {
                        let present = b.boundary_fit(ctx, value, payload, side)?;
                        b.fit(ctx, present, target)
                    },
                );
            }
            if let Some(parts) = self.dynamic_parts(ctx, target)? {
                let value = self.evaluated(ctx, value)?;
                let decoded = self.decode_json(ctx, value, parts)?;
                return self.boundary_fit(ctx, decoded, target, side);
            }
            if matches!(
                Kind::of(ctx, target),
                Some(Kind::Array | Kind::Record | Kind::Variant)
            ) {
                let value = self.evaluated(ctx, value)?;
                return self.decode_json(ctx, value, target);
            }
        }
        if let (Some(from), Some(to)) = (
            perry_mir::typed::<PromiseType>(ctx, ty),
            perry_mir::typed::<PromiseType>(ctx, wanted),
        ) && from != to
        {
            let settled = to.deref(ctx).value();
            let promise = self.coerce_promise(ctx, value, settled, Adoption::Import)?;
            return self.fit(ctx, promise, target);
        }
        if side == Side::Host
            && (self.gained_field(ctx, ty, wanted) || names_entries(ctx, ty, wanted))
        {
            let boxed = self.box_json(ctx, value)?;
            return self.boundary_fit(ctx, boxed, target, side);
        }
        if ty != target
            && let Some(record) = record_projection(ctx, ty, wanted)
        {
            let kind = record.deref(ctx).kind();
            let copy = self.copy_record(ctx, value, record, |b, ctx, value, target| {
                b.boundary_fit(ctx, value, target, side)
            })?;
            if side == Side::Guest && kind == RecordKind::Object {
                self.intrinsic_void(ctx, VoidIntrinsic::JsonSpread, vec![copy, value]);
            }
            return self.fit(ctx, copy, target);
        }
        if let Some(converted) = self.boundary_alternative(ctx, value, wanted, side)? {
            return self.fit(ctx, converted, target);
        }
        if ty != wanted
            && [ty, wanted]
                .iter()
                .all(|&ty| Kind::of(ctx, ty) == Some(Kind::Variant))
        {
            let cases = perry_mir::variant_cases(ctx, ty).to_diag(ctx)?;
            let tag = self.emit_value(perry_mir::VariantTagOp::new(ctx, value), ctx);
            let converted = self.boundary_variant(ctx, value, tag, &cases, wanted, side)?;
            return self.fit(ctx, converted, target);
        }
        let kinds = [ty, wanted].map(|ty| Kind::of(ctx, ty));
        if ty != wanted
            && matches!(
                kinds,
                [_, Some(Kind::Variant)] | [Some(Kind::Variant), Some(Kind::Record)]
            )
        {
            let boxed = self.box_json(ctx, value)?;
            return self.boundary_fit(ctx, boxed, target, side);
        }
        self.fit(ctx, value, target)
    }

    fn boundary_alternative(
        &mut self,
        ctx: &mut Context,
        value: Value,
        wanted: TypeHandle,
        side: Side,
    ) -> Result<Option<Value>> {
        use crate::lower::value_unions::is_value_union;
        let ty = value.get_type(ctx);
        let (union, other) = match (is_value_union(ctx, ty), is_value_union(ctx, wanted)) {
            (true, false) => (ty, wanted),
            (false, true) => (wanted, ty),
            _ => return Ok(None),
        };
        let Some(tag) = perry_mir::value_tag(ctx, other) else {
            return Ok(None);
        };
        let payload = perry_mir::VariantType::of(ctx, union)
            .to_diag(ctx)?
            .case(tag)
            .flatten();
        let Some(payload) = payload else {
            return Ok(None);
        };
        if union == ty {
            let payload =
                self.emit_value(perry_mir::VariantPayloadOp::new(ctx, value, payload), ctx);
            return self.boundary_fit(ctx, payload, wanted, side).map(Some);
        }
        let payload = self.boundary_fit(ctx, value, payload, side)?;
        let case = perry_mir::VariantNewOp::new(ctx, wanted, tag, Some(payload));
        Ok(Some(self.emit_value(case, ctx)))
    }

    fn boundary_variant(
        &mut self,
        ctx: &mut Context,
        value: Value,
        tag: Value,
        cases: &[(String, Option<TypeHandle>)],
        target: TypeHandle,
        side: Side,
    ) -> Result<Value> {
        let Some(((name, payload), rest)) = cases.split_first() else {
            return self.fit(ctx, value, target);
        };
        let convert = |b: &mut Self, ctx: &mut Context| {
            let wanted = perry_mir::VariantType::of(ctx, target)
                .to_diag(ctx)?
                .case(name)
                .flatten();
            let payload = match (*payload, wanted) {
                (Some(payload), Some(wanted)) => {
                    let payload =
                        b.emit_value(perry_mir::VariantPayloadOp::new(ctx, value, payload), ctx);
                    Some(b.boundary_fit(ctx, payload, wanted, side)?)
                }
                _ => None,
            };
            let case = perry_mir::VariantNewOp::new(ctx, target, name, payload);
            Ok(b.emit_value(case, ctx))
        };
        if rest.is_empty() {
            return convert(self, ctx);
        }
        let name = self.string(ctx, name);
        let matches = self.compare(ctx, CompareKind::Eq, tag, name);
        self.choose(ctx, target, matches, convert, |b, ctx| {
            b.boundary_variant(ctx, value, tag, rest, target, side)
        })
    }

    fn gained_field(&self, ctx: &Context, ty: TypeHandle, wanted: TypeHandle) -> bool {
        let gained = &self.shapes.specialization.instances.generated_calls.gained;
        let [Some(own), Some(wanted)] =
            [ty, wanted].map(|ty| perry_mir::typed::<RecordType>(ctx, ty))
        else {
            return false;
        };
        let (own, wanted) = (own.deref(ctx), wanted.deref(ctx));
        !own.is_tuple()
            && (wanted.fields().into_iter().flatten())
                .any(|(name, _)| own.field(name).is_none() && gained.contains(name))
    }

    fn evaluated(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let copy = self.runtime_call(ctx, Runtime::EvaluatedData, &[value])?;
        Ok(copy.unwrap_or(value))
    }

    /// `ty` with each `Uint8Array` part and each option in arrays, objects and tuples replaced by
    /// a dynamic value, or `None` when it has no such part. A dynamic export result decodes to
    /// this type, so that [`Self::boundary_fit`] then converts each part by its representation.
    /// The decoder admits only the absence states of its target, while an option at the
    /// boundary also takes a missing property.
    fn dynamic_parts(&mut self, ctx: &mut Context, ty: TypeHandle) -> Result<Option<TypeHandle>> {
        if ty.deref(ctx).is::<BytesType>()
            || ty.deref(ctx).is::<perry_mir::ByteInputType>()
            || optional_value(ctx, ty).is_some()
        {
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
        let undefined = self.absence_match(ctx, value, Absence::Undefined)?;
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
        if let Expr::String(name) = index
            && let Some(i) = perry_mir::array_index(name.as_bytes())
        {
            return Ok(self.number(ctx, f64::from(i)));
        }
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
        let present = present_type(ctx, value.get_type(ctx));
        ensure_diag!(
            present.deref(ctx).is::<NeverType>()
                || matches!(Kind::of(ctx, present), Some(Kind::Number | Kind::Json)),
            codes::TYPE_MISMATCH,
            "{message}"
        );
        self.convert_number(ctx, value, Intrinsic::JsonToNumber)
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
        let mut value = self.defined_operand(ctx, expr)?;
        if kind(ctx, value)? == Kind::Json {
            let target = match want {
                Kind::String => StringType::get(ctx).into(),
                Kind::Bytes => BytesType::get(ctx).into(),
                _ => bail_internal!("{what} has no dynamic conversion"),
            };
            value = self.fit(ctx, value, target)?;
        }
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
        if optional_value(ctx, value.get_type(ctx))
            .is_some_and(|ty| ty.deref(ctx).is::<StringType>())
        {
            return Ok(self.emit_value(ToStringOp::new(ctx, value), ctx));
        }
        self.map_text(ctx, value, Absent::text, |b, ctx, value| {
            let kind = kind(ctx, value)?;
            if kind == Kind::Exception && !matches!(mode, DisplayMode::Console) {
                let (cases, symbol) = b
                    .shapes
                    .specialization
                    .exception_displays(b.frame.owner, b.runtime_site);
                return b.display_exception(ctx, value, mode, cases, symbol);
            }
            Ok(match kind {
                Kind::BigInt => {
                    let value = b.bigint_view(ctx, value);
                    b.intrinsic(ctx, Intrinsic::BigIntDisplay, vec![value])
                }
                Kind::String => value,
                Kind::Exception => b.intrinsic(ctx, Intrinsic::ExceptionDisplay, vec![value]),
                Kind::Number => b.intrinsic(
                    ctx,
                    match mode {
                        DisplayMode::Console => Intrinsic::NumberInspect,
                        _ => Intrinsic::NumberToString,
                    },
                    vec![value],
                ),
                Kind::Boolean => b.choose_string(
                    ctx,
                    value,
                    |b, ctx| Ok(b.string(ctx, "true")),
                    |b, ctx| Ok(b.string(ctx, "false")),
                )?,
                _ if !matches!(mode, DisplayMode::Console) => {
                    let value = b.box_json(ctx, value)?;
                    let hint = match mode {
                        DisplayMode::Addition => "default",
                        _ => "string",
                    };
                    let primitive = b.primitive(ctx, value, hint)?;
                    let (display, args) = match (mode, primitive) {
                        (DisplayMode::StringCall, Primitive::Guest(p)) => {
                            (Intrinsic::JsonPrimitiveString, vec![value, p])
                        }
                        (DisplayMode::StringCall, Primitive::Builtin(p)) => {
                            (Intrinsic::JsonString, vec![value, p])
                        }
                        (_, Primitive::Guest(p)) => (Intrinsic::JsonPrimitiveDisplay, vec![p]),
                        (_, Primitive::Builtin(p)) => (Intrinsic::JsonDisplay, vec![p]),
                    };
                    b.intrinsic(ctx, display, args)
                }
                // Node inspects a Temporal value, which has no own properties, by its tag.
                kind if kind.is_temporal() => {
                    b.string(ctx, &format!("Object [{}] {{}}", kind.label()))
                }
                _ => {
                    let value = b.box_json(ctx, value)?;
                    b.intrinsic(ctx, Intrinsic::JsonDisplay, vec![value])
                }
            })
        })
    }

    pub(super) fn map_text(
        &mut self,
        ctx: &mut Context,
        value: Value,
        missing: impl Fn(Absent) -> &'static str,
        defined: impl FnOnce(&mut Self, &mut Context, Value) -> Result<Value>,
    ) -> Result<Value> {
        let text = StringType::get(ctx).into();
        self.map_present(
            ctx,
            value,
            text,
            |b, ctx, state| Ok(b.string(ctx, missing(state))),
            defined,
        )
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
            if !self.signatures.solved.has_boxed_dispatcher()
                && !(symbol && self.shapes.specialization.flags.throws_symbol)
            {
                return Ok(self.intrinsic(ctx, Intrinsic::ExceptionDisplay, vec![value]));
            }
            // A boxed symbol or a guest conversion method needs the original value here.
            let view = self.intrinsic(ctx, Intrinsic::ExceptionView, vec![value]);
            let plain = self.absence_match(ctx, view, Absence::Undefined)?;
            return self.choose_string(
                ctx,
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
        let absent = self.absence_match(ctx, receiver, Absence::Null)?;
        self.choose_string(
            ctx,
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

    /// `typeof value`, including the active case of a closed primitive union.
    pub(super) fn type_of(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        self.map_text(
            ctx,
            value,
            |state| state.class().type_of().name(),
            |b, ctx, value| {
                let kind = kind(ctx, value)?;
                if let Some(class) = kind.class() {
                    return Ok(b.string(ctx, class.type_of().name()));
                }
                if kind == Kind::ValueUnion {
                    return Ok(b.emit_value(perry_mir::VariantTagOp::new(ctx, value), ctx));
                }
                let value = b.box_json(ctx, value)?;
                Ok(b.intrinsic(ctx, Intrinsic::JsonTypeOf, vec![value]))
            },
        )
    }
}

fn names_entries(ctx: &Context, source: TypeHandle, wanted: TypeHandle) -> bool {
    collections::dict_entry_types(ctx, source).is_some()
        && perry_mir::typed::<RecordType>(ctx, wanted)
            .is_some_and(|record| record.deref(ctx).kind() == RecordKind::Object)
}

/// A destination record whose required fields exist on the source.
fn record_projection(
    ctx: &Context,
    source: TypeHandle,
    wanted: TypeHandle,
) -> Option<TypedHandle<RecordType>> {
    let src_rec = perry_mir::typed::<RecordType>(ctx, source)?;
    let dst_rec = perry_mir::typed::<RecordType>(ctx, wanted)?;
    let (src, dst) = (src_rec.deref(ctx), dst_rec.deref(ctx));
    let fields = src.fields().ok()?;
    if src.is_tuple() || dst.is_tuple() {
        // Positional records convert element by element.
        let same = src.kind() == dst.kind() && fields.len() == dst.fields().ok()?.len();
        return same.then_some(dst_rec);
    }
    dst.fields()
        .ok()?
        .iter()
        .all(|(name, ty)| {
            absence(ctx, *ty).is_some() || fields.iter().any(|(source, _)| source == name)
        })
        .then_some(dst_rec)
}

impl Shapes<'_> {
    fn describe_type(&self, ctx: &Context, ty: TypeHandle) -> String {
        if let Some(layout) = self.collection_box(ctx, ty) {
            match layout.fields {
                perry_mir::iteration::Yield::Pair(k, v) => format!(
                    "Map<{}, {}>",
                    self.describe_type(ctx, k),
                    self.describe_type(ctx, v)
                ),
                perry_mir::iteration::Yield::Item(_) => "Set".into(),
            }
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
