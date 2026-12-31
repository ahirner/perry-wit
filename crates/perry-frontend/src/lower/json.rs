//! Explicit, checked JSON schema conversion into ordinary native aggregates.
use super::*;
use crate::engine::Observation;
use crate::engine::types::InstanceId;
use perry_hir::ir::ObjectPart;
use perry_input::services::Runtime;
use perry_mir::JsonSchema;

/// Fails for a value of `ty` that holds a Temporal value, which has no dynamic form: no
/// prototype reaches its methods, and `JSON.stringify` cannot call its `toJSON`.
fn dynamic_form(ctx: &Context, ty: TypeHandle) -> Result<()> {
    use perry_mir::ValueKind as Kind;
    if ty.deref(ctx).is::<JsonType>() {
        return Ok(());
    }
    let temporal = perry_mir::nested_types(ctx, [ty])
        .filter_map(|ty| Kind::of(ctx, ty))
        .any(Kind::is_temporal);
    ensure_diag!(
        !temporal,
        codes::UNSUPPORTED_CONSTRUCT,
        "a Temporal value as a dynamic value is not supported; convert it with toString()"
    );
    Ok(())
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn stringify(
        &mut self,
        value: Value,
        replacer: Option<Value>,
        space: Option<Value>,
    ) -> Result<Value> {
        dynamic_form(self.ctx, value.get_type(self.ctx))?;
        if let Some(target) = self.runtime_target(Runtime::Stringify) {
            let replacer = match replacer {
                Some(value) => value,
                None => self.absent_literal(Absent::Undefined, None)?,
            };
            let space = match space {
                Some(value) => value,
                None => self.absent_literal(Absent::Undefined, None)?,
            };
            return self
                .call_instance(target, &[value, replacer, space])?
                .ok_or_else(|| internal!("missing serialization result"));
        }
        Ok(self
            .mir
            .emit_value(JsonStringifyOp::new(self.ctx, value), self.ctx))
    }

    pub(super) fn runtime_target(&self, function: Runtime) -> Option<InstanceId> {
        self.definitions.plan.instances.runtime_target(
            self.frame.owner,
            self.runtime_arm,
            self.runtime_site,
            function,
        )
    }

    pub(super) fn runtime_call(
        &mut self,
        function: Runtime,
        arguments: &[Value],
    ) -> Result<Option<Value>> {
        let Some(target) = self.runtime_target(function) else {
            return Ok(None);
        };
        self.call_instance(target, arguments)
    }

    /// Intrinsic `op` of `values`, or the runtime function that runs it where it can call
    /// guest code.
    pub(super) fn guest_intrinsic(&mut self, op: Intrinsic, values: Vec<Value>) -> Result<Value> {
        let function = match (op, values.as_slice()) {
            // `String` and `Number` as function values.
            (Intrinsic::JsonString, &[value]) => {
                return self.display_as(value, super::carriers::DisplayMode::StringCall);
            }
            (Intrinsic::JsonToNumber | Intrinsic::JsonNumberCall, &[value]) => {
                let primitive = self.primitive_operand(value, "number")?;
                return Ok(self.intrinsic(op, vec![primitive]));
            }
            _ if let Some(function) = Runtime::implementation(op.kind()) => function,
            _ => return Ok(self.intrinsic(op, values)),
        };
        let Some(target) = self.runtime_target(function) else {
            return Ok(self.intrinsic(op, values));
        };
        self.call_instance(target, &values)?
            .ok_or_else(|| internal!("missing runtime target for {op:?}"))
    }

    /// The intrinsic `op` that `runtime.ts` calls as an ambient function with `args`, run as
    /// the built-in call it implements: each JSON operand boxed, each other one fitted to its
    /// type.
    pub(super) fn bridged_intrinsic(
        &mut self,
        op: perry_mir::Intrinsic,
        args: &'s [Expr],
    ) -> Result<Option<Value>> {
        if args.len() != op.arity() {
            bail_internal!("{op:?} takes {} operands", op.arity());
        }
        if let (perry_mir::Intrinsic::NewCollectionEntry, [collection, key, value, sequence]) =
            (op, args)
        {
            let collection = self.defined_operand(collection)?;
            if let Some(layout) =
                shapes::CollectionLayout::of(self.ctx, collection.get_type(self.ctx))
            {
                let [key_ty, value_ty] = layout.fields.key_value();
                let mut fields = vec![self.coerced_operand(key, key_ty)?];
                if matches!(layout.fields, perry_mir::iteration::Yield::Pair(..)) {
                    fields.push(self.coerced_operand(value, value_ty)?);
                } else {
                    self.expression(value)?;
                }
                fields.push(self.mir.boolean(self.ctx, true));
                fields.push(self.number_operand(sequence)?);
                return Ok(Some(self.mir.emit_value(
                    AllocOp::new(self.ctx, layout.entry, fields),
                    self.ctx,
                )));
            }
            let collection = self.box_json(collection)?;
            let key = self.dynamic_operand(key)?;
            let value = self.dynamic_operand(value)?;
            let sequence = self.number_operand(sequence)?;
            return Ok(Some(self.intrinsic(
                Intrinsic::NewCollectionEntry,
                vec![collection, key, value, sequence],
            )));
        }
        if let (perry_mir::Intrinsic::RetireCollectionEntry, [entry]) = (op, args) {
            let entry = self.defined_operand(entry)?;
            if let Some(record) = perry_mir::typed::<RecordType>(self.ctx, entry.get_type(self.ctx))
            {
                let fields = record.deref(self.ctx).fields().to_diag(self.ctx)?.to_vec();
                for (name, ty) in fields.into_iter().rev().skip(1) {
                    let zero = self
                        .mir
                        .emit_value(perry_mir::UndefOp::new(self.ctx, ty), self.ctx);
                    self.mir
                        .emit_unchecked(FieldSetOp::new(self.ctx, entry, name, zero), self.ctx);
                }
            } else {
                let entry = self.box_json(entry)?;
                self.intrinsic_void(VoidIntrinsic::RetireCollectionEntry, vec![entry]);
            }
            return Ok(None);
        }
        if let Some(slot) = hir_compat::collection_slot(op, args)
            && let [receiver, _, written @ ..] = args
        {
            let receiver = self.defined_operand(receiver)?;
            if let Some(record) =
                perry_mir::typed::<RecordType>(self.ctx, receiver.get_type(self.ctx))
            {
                let name = format!("_{slot}");
                let [value] = written else {
                    return self.record_field(receiver, &name).map(Some);
                };
                let (_, ty) = record
                    .deref(self.ctx)
                    .field(&name)
                    .ok_or_else(|| internal!("missing collection slot {slot}"))?;
                let value = self.coerced_operand(value, ty)?;
                self.mir
                    .emit_unchecked(FieldSetOp::new(self.ctx, receiver, name, value), self.ctx);
                return Ok(None);
            }
            let receiver = self.box_json(receiver)?;
            let index = self.mir.number(self.ctx, slot as f64);
            let [value] = written else {
                return Ok(Some(
                    self.intrinsic(Intrinsic::CollectionSlot, vec![receiver, index]),
                ));
            };
            let value = self.dynamic_operand(value)?;
            self.intrinsic_void(
                VoidIntrinsic::SetCollectionSlot,
                vec![receiver, index, value],
            );
            return Ok(None);
        }
        let mut values = Vec::with_capacity(args.len());
        for (index, arg) in args.iter().enumerate() {
            let value = if op.takes_json(index) {
                self.dynamic_operand(arg)?
            } else {
                let expected = op.operand_type(self.ctx, index);
                let value = self.expression_with(arg, expected)?;
                if op.accepts_operand(self.ctx, index, value.get_type(self.ctx)) {
                    value
                } else if let Some(ty) = expected {
                    self.fit(value, ty)?
                } else {
                    bail_internal!("unexpected operand {index} for {op:?}");
                }
            };
            values.push(value);
        }
        match op.call() {
            perry_mir::IntrinsicCall::Void(op) => {
                self.intrinsic_void(op, values);
                Ok(None)
            }
            perry_mir::IntrinsicCall::Value(op) => self.guest_intrinsic(op, values).map(Some),
        }
    }

    pub(super) fn stringify_operand(&mut self, expr: &'s Expr) -> Result<Value> {
        let mut value = self.expression(expr)?;
        if let Some(src) = self.mir.integer64_source(self.ctx, value) {
            value = src;
        } else if let Expr::LocalGet(id) = expr
            && let Some(super::bindings::Binding::Local(binding)) = self.bindings.get(*id)
            && let Some(int_ty) = binding.writes.integer
            && int_ty.deref(self.ctx).width() == 64
        {
            let int_handle: TypeHandle = int_ty.into();
            value = self
                .mir
                .emit_value(NumericCastOp::new(self.ctx, value, int_handle), self.ctx);
        }
        Ok(value)
    }

    pub(super) fn decode_json(&mut self, input: Value, target: TypeHandle) -> Result<Value> {
        ensure_unsupported!(
            JsonSchema::supports_descriptor(self.ctx, target),
            "unsupported JSON schema"
        );
        Ok(self.mir.emit_value(
            perry_mir::JsonDecodeOp::new(self.ctx, input, target, target),
            self.ctx,
        ))
    }

    pub(super) fn unbox_json(&mut self, input: Value, target: TypeHandle) -> Result<Value> {
        if JsonSchema::unboxes(self.ctx, target) {
            self.decode_json(input, target)
        } else {
            Ok(self.mir.emit_value(
                perry_mir::JsonUnboxOp::new(self.ctx, input, target),
                self.ctx,
            ))
        }
    }

    /// Unsupported cursor targets retain the JSON value for later coercion.
    pub(super) fn parse_json_text(
        &mut self,
        input: &'s Expr,
        target: Option<(TypeHandle, TypeHandle)>,
    ) -> Result<Value> {
        let value = self.expression(input)?;
        let text = self.display(value)?;
        let Some((schema, storage)) = target.filter(|&(ty, _)| {
            !ty.deref(self.ctx).is::<JsonType>() && JsonSchema::supports_descriptor(self.ctx, ty)
        }) else {
            return Ok(self.intrinsic(Intrinsic::JsonParse, vec![text]));
        };
        let source = if JsonSchema::supports_cursor(self.ctx, schema) {
            text
        } else {
            self.intrinsic(Intrinsic::JsonParse, vec![text])
        };
        if schema != storage && perry_mir::can_widen(self.ctx, schema, storage) {
            let native = self.decode_json(source, schema)?;
            return self.fit(native, storage);
        }
        Ok(self.mir.emit_value(
            perry_mir::JsonDecodeOp::new(self.ctx, source, schema, storage),
            self.ctx,
        ))
    }

    pub(super) fn object_spread(
        &mut self,
        parts: &'s [ObjectPart],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let target = expected
            .and_then(|ty| perry_mir::typed::<RecordType>(self.ctx, present_type(self.ctx, ty)))
            .filter(|r| r.deref(self.ctx).kind() == RecordKind::Object);
        let dictionary =
            expected.filter(|&ty| crate::lower::shapes::dict_entry_types(self.ctx, ty).is_some());
        let object = self.intrinsic(Intrinsic::JsonObject, vec![]);
        let json = object.get_type(self.ctx);
        for (index, part) in parts.iter().enumerate() {
            match part {
                ObjectPart::Computed { key, value } => {
                    let key = self.dynamic_operand(key)?;
                    let key = self.property_key(key)?;
                    let val = self.dynamic_operand(value)?;
                    if self
                        .definitions
                        .plan
                        .flags
                        .observes(Observation::FunctionName)
                        && matches!(value, Expr::Closure { .. })
                    {
                        let zero = self.mir.i32(self.ctx, 0);
                        self.intrinsic_void(
                            VoidIntrinsic::JsonSetFunctionName,
                            vec![val, key, zero],
                        );
                    }
                    self.define_member(object, key, val, None, ENUMERABLE);
                }
                ObjectPart::Define(name, expr) => {
                    let key = self.mir.string(self.ctx, name);
                    let overwritten = parts[index + 1..].iter().any(|later| match later {
                        ObjectPart::Spread(_) | ObjectPart::Computed { .. } => true,
                        ObjectPart::Define(other, _) => other == name,
                    });
                    let hint = if overwritten {
                        json
                    } else {
                        target
                            .and_then(|r| r.deref(self.ctx).field(name))
                            .map_or(json, |(_, ty)| ty)
                    };
                    let value = self.expression_with(expr, Some(hint))?;
                    self.intrinsic_void(VoidIntrinsic::JsonSet, vec![object, key, value]);
                }
                ObjectPart::Spread(expr) => {
                    let input = self.expression_with(expr, Some(json))?;
                    self.copy_properties(object, input, &[])?;
                }
            }
        }
        match target.map(Into::into).or(dictionary) {
            Some(target) => self.decode_json(object, target),
            None => Ok(object),
        }
    }

    pub(super) fn copy_properties(
        &mut self,
        object: Value,
        source: Value,
        excluded: &[Value],
    ) -> Result<()> {
        if let Some(target) = self.runtime_target(Runtime::CopyProperties) {
            let keys = self.packed_values(excluded)?;
            self.call_instance(target, &[object, source, keys])?;
        } else {
            if !excluded.is_empty() {
                return Err(internal!("missing filtered property copy"));
            }
            self.intrinsic_void(VoidIntrinsic::JsonSpreadProperties, vec![object, source]);
        }
        Ok(())
    }

    pub(super) fn dynamic_operand(&mut self, expr: &'s Expr) -> Result<Value> {
        match expr {
            Expr::Null => Ok(self.intrinsic(Intrinsic::JsonNull, vec![])),
            Expr::Undefined => Ok(self.intrinsic(Intrinsic::JsonUndefined, vec![])),
            _ => {
                let value = self.expression(expr)?;
                self.box_json(value)
            }
        }
    }

    pub(super) fn box_json(&mut self, value: Value) -> Result<Value> {
        dynamic_form(self.ctx, value.get_type(self.ctx))?;
        Ok(self.json_argument(value))
    }

    pub(super) fn json_argument(&mut self, value: Value) -> Value {
        if value.get_type(self.ctx).deref(self.ctx).is::<JsonType>() {
            value
        } else {
            self.mir
                .emit_value(perry_mir::JsonBoxOp::new(self.ctx, value), self.ctx)
        }
    }
}
