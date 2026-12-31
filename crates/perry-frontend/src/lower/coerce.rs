//! Value kinds and the ECMAScript conversions between typed MIR values.
use super::*;
use crate::engine::Observation;
use carriers::DisplayMode;
use perry_input::services::Runtime;
use perry_mir::join::Monotone;

enum Primitive {
    Guest(Value),
    Builtin(Value),
}

impl<'s> FunctionBuilder<'s, '_> {
    /// Exact integer fields and assignments expose their values as source BigInts.
    pub(super) fn bigint_view(&mut self, value: Value) -> Value {
        if is_integer64(self.ctx, value.get_type(self.ctx)) {
            let bigint = BigIntType::get(self.ctx).into();
            self.mir
                .emit_value(NumericCastOp::new(self.ctx, value, bigint), self.ctx)
        } else {
            value
        }
    }

    pub(super) fn is_optional(&self, value: Value) -> bool {
        optional_value(self.ctx, value.get_type(self.ctx)).is_some()
    }

    /// ToPrimitive of a dynamic `value` with `hint` ("default", "number" or "string"), by the
    /// runtime module, which calls a guest `valueOf` or `toString`. In a program without function
    /// values, the native operation that takes the value converts it.
    pub(super) fn primitive_operand(&mut self, value: Value, hint: &str) -> Result<Value> {
        let ty = present_type(self.ctx, value.get_type(self.ctx));
        let scalar = |ty| Kind::of(self.ctx, ty).is_none_or(|kind| kind.scalar().is_some());
        let native = match Kind::of(self.ctx, ty) {
            Some(Kind::ValueUnion) => (perry_mir::variant_cases(self.ctx, ty)
                .to_diag(self.ctx)?
                .iter())
            .all(|(_, payload)| payload.is_none_or(scalar)),
            kind => kind.is_none_or(Kind::converts_natively),
        };
        if native {
            return Ok(value);
        }
        let value = self.box_json(value)?;
        let (Primitive::Guest(result) | Primitive::Builtin(result)) =
            self.primitive(value, hint)?;
        Ok(result)
    }

    fn primitive(&mut self, value: Value, hint: &str) -> Result<Primitive> {
        if let Some(target) = self.runtime_target(perry_input::services::Runtime::ToPrimitive) {
            let hint = self.mir.string(self.ctx, hint);
            if let Some(primitive) = self.call_instance(target, &[value, hint])? {
                return Ok(Primitive::Guest(primitive));
            }
        }
        let value = self.intrinsic(Intrinsic::JsonPrimitiveValue, vec![value]);
        Ok(Primitive::Builtin(value))
    }

    /// ToPropertyKey of a dynamic `key`: ToPrimitive with the string hint, then a symbol or
    /// the string of another primitive.
    pub(super) fn property_key(&mut self, key: Value) -> Result<Value> {
        let key = self.primitive_operand(key, "string")?;
        Ok(self.intrinsic(Intrinsic::JsonPropertyKey, vec![key]))
    }

    /// Extract the defined value of `T | undefined`, throwing `TypeError` on `undefined`.
    pub(super) fn defined(&mut self, value: Value) -> Result<Value> {
        if !self.is_optional(value) {
            return Ok(value);
        }
        let op = UnwrapOp::new(self.ctx, value).to_diag(self.ctx)?;
        Ok(self.mir.emit_value(op, self.ctx))
    }

    /// [`Self::defined`] for a property receiver; MIR diagnoses a possibly null TypeScript receiver.
    pub(super) fn receiver(
        &mut self,
        site: &Expr,
        value: Value,
        byte_offset: u32,
    ) -> Result<Value> {
        if !self.is_optional(value) {
            return Ok(value);
        }
        let locations = &self.shapes.locations;
        use crate::engine::types::LocalFlags;
        let plans = &self.definitions.plan.instances;
        let asserted = if let Some((Expr::LocalGet(id), _)) = hir_compat::member(site) {
            let info = plans.local(*id)?;
            info.flags.contains(LocalFlags::NON_NULL_ASSERTION) && !info.reassigned()
        } else {
            false
        };
        let op = if locations.is_javascript(byte_offset)
            || asserted
            || plans.declares_present_receiver(site)
            || locations.asserted_receiver(byte_offset)
        {
            UnwrapOp::new(self.ctx, value)
        } else {
            UnwrapOp::receiver(self.ctx, value, || locations.member_span(byte_offset))
        }
        .to_diag(self.ctx)?;
        Ok(self.mir.emit_value(op, self.ctx))
    }

    /// Convert only reachable values, unwrapping optionals on the present branch.
    pub(super) fn map_present(
        &mut self,
        value: Value,
        target: TypeHandle,
        absent: impl Fn(&mut Self, Absent) -> Result<Value>,
        present: impl FnOnce(&mut Self, Value) -> Result<Value>,
    ) -> Result<Value> {
        let ty = value.get_type(self.ctx);
        let Some((inner, states)) = optional_parts(self.ctx, ty) else {
            return if ty.deref(self.ctx).is::<NeverType>() {
                self.fit(value, target)
            } else {
                present(self, value)
            };
        };
        let last = |b: &mut Self| {
            let state = states.prefer_null();
            if inner.deref(b.ctx).is::<NeverType>() {
                return absent(b, state);
            }
            let test = b.mir.emit_value(
                IsAbsentOp::new(b.ctx, Absence::matching(state, false), value),
                b.ctx,
            );
            b.choose(
                target,
                test,
                |b| absent(b, state),
                |b| {
                    let v = b.defined(value)?;
                    present(b, v)
                },
            )
        };
        if states != Absence::Both {
            return last(self);
        }
        let undefined = self.mir.emit_value(
            IsAbsentOp::new(self.ctx, Absence::Undefined, value),
            self.ctx,
        );
        self.choose(target, undefined, |b| absent(b, Absent::Undefined), last)
    }

    pub(super) fn test_present(
        &mut self,
        value: Value,
        predicate: impl FnOnce(&mut Self, Value) -> Result<Value>,
    ) -> Result<Value> {
        let boolean = IntegerType::get(self.ctx, 1, Signedness::Signless).into();
        self.map_present(
            value,
            boolean,
            |b, _| Ok(b.mir.boolean(b.ctx, false)),
            predicate,
        )
    }

    /// View `value` as `T | undefined`.
    pub(super) fn optional(&mut self, value: Value) -> Value {
        if self.is_optional(value) {
            value
        } else {
            self.mir.emit_value(WrapOp::new(self.ctx, value), self.ctx)
        }
    }

    /// Convert `value` to the type of a typed boundary: wrap into `T | undefined`, or unwrap
    /// (throwing `TypeError` on `undefined`) where `T` is required.
    pub(super) fn fit(&mut self, value: Value, target: TypeHandle) -> Result<Value> {
        let ty = value.get_type(self.ctx);
        if ty == target {
            return Ok(value);
        }
        // A value that never materializes takes any type.
        if ty.deref(self.ctx).is::<NeverType>() {
            return Ok(if admits_undefined(self.ctx, target) {
                self.mir
                    .emit_value(UndefinedOp::with_type(self.ctx, target), self.ctx)
            } else {
                self.mir
                    .emit_value(UndefOp::new(self.ctx, target), self.ctx)
            });
        }
        if target.deref(self.ctx).is::<JsonType>() {
            return self.box_json(value);
        }
        let source = present_type(self.ctx, ty);
        let wanted = present_type(self.ctx, target);
        if ty.deref(self.ctx).is::<JsonType>() && !target.deref(self.ctx).is::<ExceptionType>() {
            if perry_mir::JsonSchema::supports_descriptor(self.ctx, target) {
                return self.unbox_json(value, target);
            }
            if target.deref(self.ctx).is::<perry_mir::DateType>() {
                return Ok(self.intrinsic(Intrinsic::JsonDate, vec![value]));
            }
            if target.deref(self.ctx).is::<perry_mir::ByteInputType>() {
                let bytes = self.intrinsic(Intrinsic::JsonIsBytes, vec![value]);
                return self.choose(
                    target,
                    bytes,
                    |b| b.decode_json(value, BytesType::get(b.ctx).into()),
                    |b| b.decode_json(value, StringType::get(b.ctx).into()),
                );
            }
        }
        if source == wanted {
            if target == wanted {
                return self.defined(value);
            }
            return Ok(if ty == source {
                self.mir
                    .emit_value(WrapOp::with_type(self.ctx, value, target), self.ctx)
            } else {
                self.mir
                    .emit_value(OptionalCastOp::new(self.ctx, value, target), self.ctx)
            });
        }
        if wanted.deref(self.ctx).is::<NeverType>() && ty == source {
            let undefined = self.absent_literal(Absent::Undefined, None)?;
            let never = self.defined(undefined)?;
            return self.fit(never, target);
        }
        if let Some(stored) = self.view(value, target) {
            return Ok(stored);
        }
        if let (Some(from), Some(to)) = (
            perry_mir::typed::<RecordType>(self.ctx, ty),
            perry_mir::typed::<RecordType>(self.ctx, wanted),
        ) && from.deref(self.ctx).kind() == RecordKind::Callable
            && to.deref(self.ctx).kind() == RecordKind::Callable
        {
            let function = self
                .copy_record(value, to, Self::fit)?
                .ok_or_else(|| internal!("incompatible callable layouts"))?;
            return self.fit(function, target);
        }
        if wanted.deref(self.ctx).is::<JsonType>() {
            let boxed = self.box_json(value)?;
            return self.fit(boxed, target);
        }
        if ty != source {
            return self.fit_present(value, target, Self::fit);
        }
        if crate::lower::value_unions::is_value_union(self.ctx, wanted)
            && let Some(tag) = perry_mir::value_tag(self.ctx, ty)
        {
            let payload = perry_mir::VariantType::of(self.ctx, wanted)
                .to_diag(self.ctx)?
                .case(tag)
                .flatten()
                .ok_or_else(|| {
                    Diagnostic::new(codes::TYPE_MISMATCH, "value is outside the finite union")
                })?;
            ensure_diag!(
                tag != "object" || ty == payload || perry_mir::can_widen(self.ctx, ty, payload),
                codes::TYPE_MISMATCH,
                "record alternatives must preserve their layout and identity"
            );
            let value = self.fit(value, payload)?;
            let boxed = self.mir.emit_value(
                perry_mir::VariantNewOp::new(self.ctx, wanted, tag, Some(value)),
                self.ctx,
            );
            return self.fit(boxed, target);
        }
        if crate::lower::value_unions::is_value_union(self.ctx, ty)
            && perry_mir::projected_cases(self.ctx, ty, wanted).is_ok()
        {
            let payload = self.mir.emit_value(
                perry_mir::VariantPayloadOp::new(self.ctx, value, wanted),
                self.ctx,
            );
            return self.fit(payload, target);
        }
        if let Some(shared) = crate::lower::value_unions::shared_members(self.ctx, ty, wanted) {
            let value = self.fit(value, shared)?;
            return self.fit(value, target);
        }
        if target.deref(self.ctx).is::<perry_mir::ByteInputType>()
            && let Some(view) = self.byte_input(value, target)?
        {
            return Ok(view);
        }
        if target.deref(self.ctx).is::<ExceptionType>() {
            let payload = self.box_json(value)?;
            return Ok(self.intrinsic(Intrinsic::JsonToException, vec![payload]));
        }
        if ty.deref(self.ctx).is::<ExceptionType>() {
            let value = self.json_argument(value);
            return self.fit(value, target);
        }
        if (source.deref(self.ctx).is::<BigIntType>() && is_integer64(self.ctx, wanted))
            || (is_integer64(self.ctx, source) && wanted.deref(self.ctx).is::<BigIntType>())
        {
            let casted = self
                .mir
                .emit_value(NumericCastOp::new(self.ctx, value, wanted), self.ctx);
            return self.fit(casted, target);
        }
        let actual = describe_type(self.ctx, ty);
        let expected = describe_type(self.ctx, target);
        bail_diag!(
            codes::TYPE_MISMATCH,
            "value type {actual} differs from the expected type {expected}"
        )
    }

    fn byte_input(&mut self, value: Value, view: TypeHandle) -> Result<Option<Value>> {
        let ty = value.get_type(self.ctx);
        let convert = if ty.deref(self.ctx).is::<StringType>() {
            Intrinsic::StringByteInput
        } else if ty.deref(self.ctx).is::<BytesType>() {
            Intrinsic::BytesByteInput
        } else if crate::lower::value_unions::is_value_union(self.ctx, ty) {
            let member = |b: &mut Self, member| {
                let member = b.fit(value, member)?;
                b.fit(member, view)
            };
            let tag = self
                .mir
                .emit_value(perry_mir::VariantTagOp::new(self.ctx, value), self.ctx);
            let text = self
                .mir
                .string(self.ctx, perry_mir::ValueClass::String.type_of().name());
            let is_text = self.mir.compare(self.ctx, CompareKind::Eq, tag, text);
            let chosen = self.choose(
                view,
                is_text,
                |b| member(b, StringType::get(b.ctx).into()),
                |b| member(b, BytesType::get(b.ctx).into()),
            )?;
            return Ok(Some(chosen));
        } else {
            return Ok(None);
        };
        Ok(Some(self.intrinsic(convert, vec![value])))
    }

    fn fit_present(
        &mut self,
        value: Value,
        target: TypeHandle,
        convert: impl Fn(&mut Self, Value, TypeHandle) -> Result<Value>,
    ) -> Result<Value> {
        let Some(states) = absence(self.ctx, target) else {
            let value = self.defined(value)?;
            return convert(self, value, target);
        };
        self.map_present(
            value,
            target,
            |b, state| {
                if Absence::matching(state, false).is_subset_of(states) {
                    b.absent_literal(state, Some(target))
                } else {
                    let value = b.defined(value)?;
                    convert(b, value, target)
                }
            },
            |b, value| convert(b, value, target),
        )
    }

    pub(super) fn view(&mut self, value: Value, target: TypeHandle) -> Option<Value> {
        perry_mir::can_widen(self.ctx, value.get_type(self.ctx), target).then(|| {
            self.mir.emit_value(
                perry_mir::AggregateViewOp::new(self.ctx, value, target),
                self.ctx,
            )
        })
    }

    /// Convert an export's result to its WIT type as [`Self::fit`] does, also through the
    /// elements of arrays, the fields of records and the payloads of options, choosing by the
    /// representation of each dynamic part: an array of numbers at a `Uint8Array` part converts
    /// as `new Uint8Array(array)` does, a byte view passes through, and `null`, `undefined` or a
    /// missing property at an option is the absent WIT value.
    pub(super) fn boundary_fit(
        &mut self,
        value: Value,
        target: TypeHandle,
        side: Side,
    ) -> Result<Value> {
        let ty = value.get_type(self.ctx);
        if perry_mir::can_widen(self.ctx, ty, target) {
            return self.fit(value, target);
        }
        let wanted = present_type(self.ctx, target);
        let elements = |ty| {
            perry_mir::typed::<ArrayType>(self.ctx, ty).map(|array| array.deref(self.ctx).element())
        };
        if let (Some(from), Some(to)) = (elements(ty), elements(wanted))
            && from != to
        {
            use crate::lower::control_flow::{ArrayOutput, Holes, Input};
            let converted = self
                .collect_items(Input::Array(value, Holes::Dense), |b, item, _, _| {
                    b.boundary_fit(item, to, side).map(ArrayOutput::Item)
                })?;
            return self.fit(converted, target);
        }
        let slots = |ty| {
            let record = perry_mir::typed::<RecordType>(self.ctx, ty)?;
            let record = record.deref(self.ctx);
            record
                .is_tuple()
                .then(|| record.fields().ok().map(<[_]>::to_vec))?
        };
        if let (Some(slots), Some(element)) = (slots(ty), elements(wanted)) {
            let mut items = Vec::with_capacity(slots.len());
            for (slot, _) in &slots {
                let item = self.record_field(value, slot)?;
                items.push(self.boundary_fit(item, element, side)?);
            }
            let converted = self
                .mir
                .emit_value(ArrayNewOp::new(self.ctx, element, items), self.ctx);
            return self.fit(converted, target);
        }
        if elements(ty).is_some()
            && let Some(slots) = slots(wanted)
            && let Some(record) = perry_mir::typed::<RecordType>(self.ctx, wanted)
        {
            let length = self.mir.array_length(self.ctx, value);
            let expected = self.mir.number(self.ctx, slots.len() as f64);
            let differs = self
                .mir
                .compare(self.ctx, CompareKind::Ne, length, expected);
            let message = "The array does not have the length of its tuple type";
            self.raise_if(differs, ErrorKind::TypeError, message);
            let mut items = Vec::with_capacity(slots.len());
            for (index, (_, slot)) in slots.into_iter().enumerate() {
                let index = self.mir.number(self.ctx, index as f64);
                let item = self.array_value(value, index)?;
                items.push(self.boundary_fit(item, slot, side)?);
            }
            let converted = self
                .mir
                .emit_value(AllocOp::new(self.ctx, record, items), self.ctx);
            return self.fit(converted, target);
        }
        // An absent dynamic value is the dynamic value `undefined`, which converts as one.
        if optional_value(self.ctx, ty)
            .is_some_and(|payload| payload.deref(self.ctx).is::<JsonType>())
        {
            let boxed = self.box_json(value)?;
            return self.boundary_fit(boxed, target, side);
        }
        if let (Some(from), Some(to)) = (absence(self.ctx, ty), absence(self.ctx, target))
            && !from.is_subset_of(to)
        {
            return self.map_present(
                value,
                target,
                |b, _| b.absent_literal(to.prefer_null(), Some(target)),
                |b, value| b.boundary_fit(value, target, side),
            );
        }
        if optional_value(self.ctx, ty).is_some() && present_type(self.ctx, ty) != wanted {
            return self.fit_present(value, target, |b, value, target| {
                b.boundary_fit(value, target, side)
            });
        }
        if ty.deref(self.ctx).is::<JsonType>() && ty != target {
            if target.deref(self.ctx).is::<BytesType>()
                || target.deref(self.ctx).is::<perry_mir::ByteInputType>()
            {
                let array = self.intrinsic(Intrinsic::JsonIsArray, vec![value]);
                return self.choose(
                    target,
                    array,
                    |b| Ok(b.intrinsic(Intrinsic::JsonArrayBytes, vec![value])),
                    |b| b.fit(value, target),
                );
            }
            if let Some((payload, states)) = perry_mir::optional_parts(self.ctx, target) {
                let nullish = self.absence_match(value, Absence::Both)?;
                return self.choose(
                    target,
                    nullish,
                    |b| b.absent_literal(states.prefer_null(), Some(target)),
                    |b| {
                        let present = b.boundary_fit(value, payload, side)?;
                        b.fit(present, target)
                    },
                );
            }
            if let Some(parts) = self.dynamic_parts(target)? {
                let value = self.evaluated(value)?;
                let decoded = self.decode_json(value, parts)?;
                return self.boundary_fit(decoded, target, side);
            }
            if matches!(
                Kind::of(self.ctx, target),
                Some(Kind::Array | Kind::Record | Kind::Variant)
            ) {
                let value = self.evaluated(value)?;
                return self.decode_json(value, target);
            }
        }
        if let (Some(from), Some(to)) = (
            perry_mir::typed::<PromiseType>(self.ctx, ty),
            perry_mir::typed::<PromiseType>(self.ctx, wanted),
        ) && from != to
        {
            let settled = to.deref(self.ctx).value();
            let promise = self.coerce_promise(value, settled, Adoption::Import)?;
            return self.fit(promise, target);
        }
        if side == Side::Host
            && (self.gained_field(ty, wanted) || names_entries(self.ctx, ty, wanted))
        {
            let boxed = self.box_json(value)?;
            return self.boundary_fit(boxed, target, side);
        }
        if ty != target
            && let Some(record) = perry_mir::typed::<RecordType>(self.ctx, wanted)
            && let Some(copy) = self.copy_record(value, record, |b, value, target| {
                b.boundary_fit(value, target, side)
            })?
        {
            if side == Side::Guest && record.deref(self.ctx).kind() == RecordKind::Object {
                self.intrinsic_void(VoidIntrinsic::JsonSpread, vec![copy, value]);
            }
            return self.fit(copy, target);
        }
        if let Some(converted) = self.boundary_alternative(value, wanted, side)? {
            return self.fit(converted, target);
        }
        if ty != wanted
            && [ty, wanted]
                .iter()
                .all(|&ty| Kind::of(self.ctx, ty) == Some(Kind::Variant))
        {
            let cases = perry_mir::variant_cases(self.ctx, ty).to_diag(self.ctx)?;
            let tag = self
                .mir
                .emit_value(perry_mir::VariantTagOp::new(self.ctx, value), self.ctx);
            let converted = self.boundary_variant(value, tag, &cases, wanted, side)?;
            return self.fit(converted, target);
        }
        let kinds = [ty, wanted].map(|ty| Kind::of(self.ctx, ty));
        if ty != wanted
            && matches!(
                kinds,
                [_, Some(Kind::Variant)] | [Some(Kind::Variant), Some(Kind::Record)]
            )
        {
            let boxed = self.box_json(value)?;
            return self.boundary_fit(boxed, target, side);
        }
        self.fit(value, target)
    }

    fn boundary_alternative(
        &mut self,
        value: Value,
        wanted: TypeHandle,
        side: Side,
    ) -> Result<Option<Value>> {
        use crate::lower::value_unions::is_value_union;
        let ty = value.get_type(self.ctx);
        let (union, other) = match (
            is_value_union(self.ctx, ty),
            is_value_union(self.ctx, wanted),
        ) {
            (true, false) => (ty, wanted),
            (false, true) => (wanted, ty),
            _ => return Ok(None),
        };
        let Some((tag, payload)) = perry_mir::union_member(self.ctx, union, other) else {
            return Ok(None);
        };
        if union == ty {
            let payload = self.mir.emit_value(
                perry_mir::VariantPayloadOp::new(self.ctx, value, payload),
                self.ctx,
            );
            return self.boundary_fit(payload, wanted, side).map(Some);
        }
        let payload = self.boundary_fit(value, payload, side)?;
        let case = perry_mir::VariantNewOp::new(self.ctx, wanted, tag, Some(payload));
        Ok(Some(self.mir.emit_value(case, self.ctx)))
    }

    fn boundary_variant(
        &mut self,
        value: Value,
        tag: Value,
        cases: &[(String, Option<TypeHandle>)],
        target: TypeHandle,
        side: Side,
    ) -> Result<Value> {
        let Some(((name, payload), rest)) = cases.split_first() else {
            return self.fit(value, target);
        };
        let convert = |b: &mut Self| {
            let wanted = perry_mir::VariantType::of(b.ctx, target)
                .to_diag(b.ctx)?
                .case(name)
                .flatten();
            let payload = match (*payload, wanted) {
                (Some(payload), Some(wanted)) => {
                    let payload = b.mir.emit_value(
                        perry_mir::VariantPayloadOp::new(b.ctx, value, payload),
                        b.ctx,
                    );
                    Some(b.boundary_fit(payload, wanted, side)?)
                }
                _ => None,
            };
            let case = perry_mir::VariantNewOp::new(b.ctx, target, name, payload);
            Ok(b.mir.emit_value(case, b.ctx))
        };
        if rest.is_empty() {
            return convert(self);
        }
        let name = self.mir.string(self.ctx, name);
        let matches = self.mir.compare(self.ctx, CompareKind::Eq, tag, name);
        self.choose(target, matches, convert, |b| {
            b.boundary_variant(value, tag, rest, target, side)
        })
    }

    fn gained_field(&self, ty: TypeHandle, wanted: TypeHandle) -> bool {
        let gained = &self.definitions.plan.instances.generated_calls.gained;
        let [Some(own), Some(wanted)] =
            [ty, wanted].map(|ty| perry_mir::typed::<RecordType>(self.ctx, ty))
        else {
            return false;
        };
        let (own, wanted) = (own.deref(self.ctx), wanted.deref(self.ctx));
        !own.is_tuple()
            && (wanted.fields().into_iter().flatten())
                .any(|(name, _)| own.field(name).is_none() && gained.contains(name))
    }

    fn evaluated(&mut self, value: Value) -> Result<Value> {
        let copy = self.runtime_call(Runtime::EvaluatedData, &[value])?;
        Ok(copy.unwrap_or(value))
    }

    /// `ty` with each `Uint8Array` part and each option in arrays, objects and tuples replaced by
    /// a dynamic value, or `None` when it has no such part. A dynamic export result decodes to
    /// this type, so that [`Self::boundary_fit`] then converts each part by its representation.
    /// The decoder admits only the absence states of its target, while an option at the
    /// boundary also takes a missing property.
    fn dynamic_parts(&mut self, ty: TypeHandle) -> Result<Option<TypeHandle>> {
        if ty.deref(self.ctx).is::<BytesType>()
            || ty.deref(self.ctx).is::<perry_mir::ByteInputType>()
            || optional_value(self.ctx, ty).is_some()
        {
            return Ok(Some(JsonType::get(self.ctx).into()));
        }
        if let Some(array) = perry_mir::typed::<ArrayType>(self.ctx, ty) {
            let element = array.deref(self.ctx).element();
            let parts = self.dynamic_parts(element)?;
            return Ok(parts.map(|element| ArrayType::get(self.ctx, element).into()));
        }
        let Some(record) = perry_mir::typed::<RecordType>(self.ctx, ty).filter(|record| {
            matches!(
                record.deref(self.ctx).kind(),
                RecordKind::Object | RecordKind::Tuple
            )
        }) else {
            return Ok(None);
        };
        let kind = record.deref(self.ctx).kind();
        let fields = record.deref(self.ctx).fields().to_diag(self.ctx)?.to_vec();
        let mut dynamic = false;
        let mut parts = Vec::with_capacity(fields.len());
        for (name, field) in fields {
            let part = self.dynamic_parts(field)?;
            dynamic |= part.is_some();
            parts.push((name, part.unwrap_or(field)));
        }
        if !dynamic {
            return Ok(None);
        }
        let record = self.shapes.mir_record(self.ctx, kind, parts)?;
        Ok(Some(record.into()))
    }

    /// An expression that must be a string (`undefined` throws `TypeError`).
    pub(super) fn string_operand(&mut self, expr: &'s Expr) -> Result<Value> {
        self.typed_operand(expr, Kind::String, "a string")
    }

    /// The message an Error constructor stores: ToString of `message`, or none, which an
    /// optional string leaves absent, when it is `undefined`.
    pub(super) fn error_message(&mut self, message: &'s Expr) -> Result<Value> {
        let value = self.expression(message)?;
        if Kind::of(self.ctx, value.get_type(self.ctx)) == Some(Kind::String) {
            return Ok(value);
        }
        let undefined = self.absence_match(value, Absence::Undefined)?;
        let optional =
            perry_mir::OptionalType::get(self.ctx, StringType::get(self.ctx).into()).into();
        self.choose(
            optional,
            undefined,
            |b| Ok(b.no_error_message()),
            |b| {
                let text = b.display(value)?;
                b.fit(text, optional)
            },
        )
    }

    /// An error's message as an optional string: absent when missing or undefined.
    pub(super) fn optional_error_message(&mut self, message: Option<&'s Expr>) -> Result<Value> {
        let Some(message) = message else {
            return Ok(self.no_error_message());
        };
        let value = self.error_message(message)?;
        let optional =
            perry_mir::OptionalType::get(self.ctx, StringType::get(self.ctx).into()).into();
        self.fit(value, optional)
    }

    /// The absent message of an Error constructed without one.
    pub(super) fn no_error_message(&mut self) -> Value {
        let optional =
            perry_mir::OptionalType::get(self.ctx, StringType::get(self.ctx).into()).into();
        self.mir
            .emit_value(UndefinedOp::with_type(self.ctx, optional), self.ctx)
    }

    /// An ECMAScript number used as an array index (out-of-bounds reads yield `undefined`).
    pub(super) fn index(&mut self, index: &'s Expr) -> Result<Value> {
        if let Expr::String(name) = index
            && let Some(i) = perry_mir::array_index(name.as_bytes())
        {
            return Ok(self.mir.number(self.ctx, f64::from(i)));
        }
        let index = self.expression(index)?;
        self.checked_number(index, "array indices must be numbers")
    }

    /// An expression used as a number (`undefined` becomes `NaN`).
    pub(super) fn number_operand(&mut self, expr: &'s Expr) -> Result<Value> {
        let value = self.expression(expr)?;
        self.require_number(value)
    }

    pub(super) fn require_number(&mut self, value: Value) -> Result<Value> {
        self.checked_number(value, "a number is required here")
    }

    pub(super) fn checked_number(&mut self, value: Value, message: &str) -> Result<Value> {
        let present = present_type(self.ctx, value.get_type(self.ctx));
        ensure_diag!(
            present.deref(self.ctx).is::<NeverType>()
                || matches!(Kind::of(self.ctx, present), Some(Kind::Number | Kind::Json)),
            codes::TYPE_MISMATCH,
            "{message}"
        );
        self.convert_number(value, Intrinsic::JsonToNumber)
    }

    /// An optional numeric argument, or `default`.
    pub(super) fn number_or(&mut self, expr: Option<&'s Expr>, default: f64) -> Result<Value> {
        match expr {
            Some(Expr::Undefined) | None => Ok(self.mir.number(self.ctx, default)),
            Some(expr) => self.number_operand(expr),
        }
    }

    pub(super) fn defined_operand(&mut self, expr: &'s Expr) -> Result<Value> {
        let value = self.expression(expr)?;
        self.defined(value)
    }

    pub(super) fn coerced_operand(&mut self, expr: &'s Expr, target: TypeHandle) -> Result<Value> {
        let value = self.expression_with(expr, Some(target))?;
        self.fit(value, target)
    }

    pub(super) fn typed_operand(
        &mut self,
        expr: &'s Expr,
        want: Kind,
        what: &str,
    ) -> Result<Value> {
        let mut value = self.defined_operand(expr)?;
        if kind(self.ctx, value)? == Kind::Json {
            let target = match want {
                Kind::String => StringType::get(self.ctx).into(),
                Kind::Bytes => BytesType::get(self.ctx).into(),
                _ => bail_internal!("{what} has no dynamic conversion"),
            };
            value = self.fit(value, target)?;
        }
        ensure_diag!(
            kind(self.ctx, value)? == want,
            codes::TYPE_MISMATCH,
            "{what} is required here"
        );
        Ok(value)
    }

    /// ECMAScript `ToString` of a primitive, as `console.log` and `+` display it.
    pub(super) fn display(&mut self, value: Value) -> Result<Value> {
        self.display_as(value, DisplayMode::String)
    }

    pub(super) fn display_as(&mut self, value: Value, mode: DisplayMode) -> Result<Value> {
        if optional_value(self.ctx, value.get_type(self.ctx))
            .is_some_and(|ty| ty.deref(self.ctx).is::<StringType>())
        {
            return Ok(self
                .mir
                .emit_value(ToStringOp::new(self.ctx, value), self.ctx));
        }
        self.map_text(value, Absent::text, |b, value| {
            let kind = kind(b.ctx, value)?;
            if kind == Kind::Exception && !matches!(mode, DisplayMode::Console) {
                let (cases, symbol) = b
                    .definitions
                    .plan
                    .exception_displays(b.frame.owner, b.runtime_site);
                return b.display_exception(value, mode, cases, symbol);
            }
            Ok(match kind {
                Kind::BigInt => {
                    let value = b.bigint_view(value);
                    b.intrinsic(Intrinsic::BigIntDisplay, vec![value])
                }
                Kind::String => value,
                Kind::Exception => b.intrinsic(Intrinsic::ExceptionDisplay, vec![value]),
                Kind::Number => b.intrinsic(
                    match mode {
                        DisplayMode::Console => Intrinsic::NumberInspect,
                        _ => Intrinsic::NumberToString,
                    },
                    vec![value],
                ),
                Kind::Boolean => b.choose_string(
                    value,
                    |b| Ok(b.mir.string(b.ctx, "true")),
                    |b| Ok(b.mir.string(b.ctx, "false")),
                )?,
                _ if !matches!(mode, DisplayMode::Console) => {
                    let value = b.box_json(value)?;
                    let hint = match mode {
                        DisplayMode::Addition => "default",
                        _ => "string",
                    };
                    let primitive = b.primitive(value, hint)?;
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
                    b.intrinsic(display, args)
                }
                // Node inspects a Temporal value, which has no own properties, by its tag.
                kind if kind.is_temporal() => b
                    .mir
                    .string(b.ctx, &format!("Object [{}] {{}}", kind.label())),
                _ => {
                    let value = b.box_json(value)?;
                    b.intrinsic(Intrinsic::JsonDisplay, vec![value])
                }
            })
        })
    }

    pub(super) fn map_text(
        &mut self,
        value: Value,
        missing: impl Fn(Absent) -> &'static str,
        defined: impl FnOnce(&mut Self, Value) -> Result<Value>,
    ) -> Result<Value> {
        let text = StringType::get(self.ctx).into();
        self.map_present(
            value,
            text,
            |b, state| Ok(b.mir.string(b.ctx, missing(state))),
            defined,
        )
    }

    fn display_exception(
        &mut self,
        value: Value,
        mode: DisplayMode,
        cases: &[crate::engine::decisions::ExceptionDisplay],
        symbol: bool,
    ) -> Result<Value> {
        use crate::engine::types::Idx;
        let Some((case, rest)) = cases.split_first() else {
            if !self.definitions.solved.has_boxed_dispatcher()
                && !(symbol
                    && self
                        .definitions
                        .plan
                        .flags
                        .observes(Observation::ThrownSymbol))
            {
                return Ok(self.intrinsic(Intrinsic::ExceptionDisplay, vec![value]));
            }
            // A boxed symbol or a guest conversion method needs the original value here.
            let view = self.intrinsic(Intrinsic::ExceptionView, vec![value]);
            let plain = self.absence_match(view, Absence::Undefined)?;
            return self.choose_string(
                plain,
                |b| Ok(b.intrinsic(Intrinsic::ExceptionDisplay, vec![value])),
                |b| b.display_as(view, mode),
            );
        };
        let ty = self.shapes.resolved_binding(case.receiver)?.carrier;
        let receiver = self.mir.emit_value(
            perry_mir::ExceptionReceiverOp::new(self.ctx, value, case.receiver.index() as u32, ty),
            self.ctx,
        );
        let absent = self.absence_match(receiver, Absence::Null)?;
        self.choose_string(
            absent,
            |b| b.display_exception(value, mode, rest, symbol),
            |b| {
                let Some(call) = case.method else {
                    return Ok(b.mir.string(b.ctx, "[object Object]"));
                };
                let owner = b.defined(receiver)?;
                let callee = call
                    .needs_value()
                    .then(|| b.record_field(owner, "toString"))
                    .transpose()?;
                let primitive = b.invoke(
                    call,
                    callee,
                    Some(owner),
                    super::signature::CallArguments::Values(&[]),
                )?;
                match primitive {
                    Some(value) => b.display_as(value, DisplayMode::String),
                    None => Ok(b.mir.string(b.ctx, "undefined")),
                }
            },
        )
    }

    /// `typeof value`, including the active case of a closed primitive union.
    pub(super) fn type_of(&mut self, value: Value) -> Result<Value> {
        self.map_text(
            value,
            |state| state.class().type_of().name(),
            |b, value| {
                let kind = kind(b.ctx, value)?;
                if let Some(class) = kind.class() {
                    return Ok(b.mir.string(b.ctx, class.type_of().name()));
                }
                if kind == Kind::ValueUnion {
                    return Ok(b
                        .mir
                        .emit_value(perry_mir::VariantTagOp::new(b.ctx, value), b.ctx));
                }
                let value = b.box_json(value)?;
                Ok(b.intrinsic(Intrinsic::JsonTypeOf, vec![value]))
            },
        )
    }
}

fn names_entries(ctx: &Context, source: TypeHandle, wanted: TypeHandle) -> bool {
    shapes::dict_entry_types(ctx, source).is_some()
        && perry_mir::typed::<RecordType>(ctx, wanted)
            .is_some_and(|record| record.deref(ctx).kind() == RecordKind::Object)
}

/// A destination record whose required fields exist on the source.
fn describe_type(ctx: &Context, ty: TypeHandle) -> String {
    if let Some(layout) = shapes::CollectionLayout::of(ctx, ty) {
        match layout.fields {
            perry_mir::iteration::Yield::Pair(k, v) => {
                format!("Map<{}, {}>", describe_type(ctx, k), describe_type(ctx, v))
            }
            perry_mir::iteration::Yield::Item(_) => "Set".into(),
        }
    } else if let Some((k, v, _)) = shapes::dict_entry_types(ctx, ty) {
        format!(
            "Record<{}, {}>",
            describe_type(ctx, k),
            describe_type(ctx, v)
        )
    } else {
        ty.disp(ctx).to_string()
    }
}
