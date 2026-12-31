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
        ctx: &mut Context,
        value: Value,
        replacer: Option<Value>,
        space: Option<Value>,
    ) -> Result<Value> {
        dynamic_form(ctx, value.get_type(ctx))?;
        if let Some(target) = self.runtime_target(Runtime::Stringify) {
            let replacer = match replacer {
                Some(value) => value,
                None => self.absent_literal(ctx, Absent::Undefined, None)?,
            };
            let space = match space {
                Some(value) => value,
                None => self.absent_literal(ctx, Absent::Undefined, None)?,
            };
            return self
                .call_instance(ctx, target, &[value, replacer, space])?
                .ok_or_else(|| internal!("missing serialization result"));
        }
        Ok(self.mir.emit_value(JsonStringifyOp::new(ctx, value), ctx))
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
        ctx: &mut Context,
        function: Runtime,
        arguments: &[Value],
    ) -> Result<Option<Value>> {
        let Some(target) = self.runtime_target(function) else {
            return Ok(None);
        };
        self.call_instance(ctx, target, arguments)
    }

    /// Intrinsic `op` of `values`, or the runtime function that runs it where it can call
    /// guest code.
    pub(super) fn guest_intrinsic(
        &mut self,
        ctx: &mut Context,
        op: Intrinsic,
        values: Vec<Value>,
    ) -> Result<Value> {
        let function = match (op, values.as_slice()) {
            // `String` and `Number` as function values.
            (Intrinsic::JsonString, &[value]) => {
                return self.display_as(ctx, value, super::carriers::DisplayMode::StringCall);
            }
            (Intrinsic::JsonToNumber | Intrinsic::JsonNumberCall, &[value]) => {
                let primitive = self.primitive_operand(ctx, value, "number")?;
                return Ok(self.intrinsic(ctx, op, vec![primitive]));
            }
            _ if let Some(function) = Runtime::implementation(op.kind()) => function,
            _ => return Ok(self.intrinsic(ctx, op, values)),
        };
        let Some(target) = self.runtime_target(function) else {
            return Ok(self.intrinsic(ctx, op, values));
        };
        self.call_instance(ctx, target, &values)?
            .ok_or_else(|| internal!("missing runtime target for {op:?}"))
    }

    /// The intrinsic `op` that `runtime.ts` calls as an ambient function with `args`, run as
    /// the built-in call it implements: each JSON operand boxed, each other one fitted to its
    /// type.
    pub(super) fn bridged_intrinsic(
        &mut self,
        ctx: &mut Context,
        op: perry_mir::Intrinsic,
        args: &'s [Expr],
    ) -> Result<Option<Value>> {
        if args.len() != op.arity() {
            bail_internal!("{op:?} takes {} operands", op.arity());
        }
        if let (perry_mir::Intrinsic::NewCollectionEntry, [collection, key, value, sequence]) =
            (op, args)
        {
            let collection = self.defined_operand(ctx, collection)?;
            if let Some(layout) = shapes::CollectionLayout::of(ctx, collection.get_type(ctx)) {
                let [key_ty, value_ty] = layout.fields.key_value();
                let mut fields = vec![self.coerced_operand(ctx, key, key_ty)?];
                if matches!(layout.fields, perry_mir::iteration::Yield::Pair(..)) {
                    fields.push(self.coerced_operand(ctx, value, value_ty)?);
                } else {
                    self.expression(ctx, value)?;
                }
                fields.push(self.mir.boolean(ctx, true));
                fields.push(self.number_operand(ctx, sequence)?);
                return Ok(Some(
                    self.mir
                        .emit_value(AllocOp::new(ctx, layout.entry, fields), ctx),
                ));
            }
            let collection = self.box_json(ctx, collection)?;
            let key = self.dynamic_operand(ctx, key)?;
            let value = self.dynamic_operand(ctx, value)?;
            let sequence = self.number_operand(ctx, sequence)?;
            return Ok(Some(self.intrinsic(
                ctx,
                Intrinsic::NewCollectionEntry,
                vec![collection, key, value, sequence],
            )));
        }
        if let (perry_mir::Intrinsic::RetireCollectionEntry, [entry]) = (op, args) {
            let entry = self.defined_operand(ctx, entry)?;
            if let Some(record) = perry_mir::typed::<RecordType>(ctx, entry.get_type(ctx)) {
                let fields = record.deref(ctx).fields().to_diag(ctx)?.to_vec();
                for (name, ty) in fields.into_iter().rev().skip(1) {
                    let zero = self.mir.emit_value(perry_mir::UndefOp::new(ctx, ty), ctx);
                    self.mir
                        .emit_unchecked(FieldSetOp::new(ctx, entry, name, zero), ctx);
                }
            } else {
                let entry = self.box_json(ctx, entry)?;
                self.intrinsic_void(ctx, VoidIntrinsic::RetireCollectionEntry, vec![entry]);
            }
            return Ok(None);
        }
        if let Some(slot) = hir_compat::collection_slot(op, args)
            && let [receiver, _, written @ ..] = args
        {
            let receiver = self.defined_operand(ctx, receiver)?;
            if let Some(record) = perry_mir::typed::<RecordType>(ctx, receiver.get_type(ctx)) {
                let name = format!("_{slot}");
                let [value] = written else {
                    return self.record_field(ctx, receiver, &name).map(Some);
                };
                let (_, ty) = record
                    .deref(ctx)
                    .field(&name)
                    .ok_or_else(|| internal!("missing collection slot {slot}"))?;
                let value = self.coerced_operand(ctx, value, ty)?;
                self.mir
                    .emit_unchecked(FieldSetOp::new(ctx, receiver, name, value), ctx);
                return Ok(None);
            }
            let receiver = self.box_json(ctx, receiver)?;
            let index = self.mir.number(ctx, slot as f64);
            let [value] = written else {
                return Ok(Some(self.intrinsic(
                    ctx,
                    Intrinsic::CollectionSlot,
                    vec![receiver, index],
                )));
            };
            let value = self.dynamic_operand(ctx, value)?;
            self.intrinsic_void(
                ctx,
                VoidIntrinsic::SetCollectionSlot,
                vec![receiver, index, value],
            );
            return Ok(None);
        }
        let mut values = Vec::with_capacity(args.len());
        for (index, arg) in args.iter().enumerate() {
            let value = if op.takes_json(index) {
                self.dynamic_operand(ctx, arg)?
            } else {
                let expected = op.operand_type(ctx, index);
                let value = self.expression_with(ctx, arg, expected)?;
                if op.accepts_operand(ctx, index, value.get_type(ctx)) {
                    value
                } else if let Some(ty) = expected {
                    self.fit(ctx, value, ty)?
                } else {
                    bail_internal!("unexpected operand {index} for {op:?}");
                }
            };
            values.push(value);
        }
        match op.call() {
            perry_mir::IntrinsicCall::Void(op) => {
                self.intrinsic_void(ctx, op, values);
                Ok(None)
            }
            perry_mir::IntrinsicCall::Value(op) => self.guest_intrinsic(ctx, op, values).map(Some),
        }
    }

    pub(super) fn stringify_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let mut value = self.expression(ctx, expr)?;
        if let Some(src) = self.mir.integer64_source(ctx, value) {
            value = src;
        } else if let Expr::LocalGet(id) = expr
            && let Some(super::bindings::Binding::Local(binding)) = self.bindings.get(*id)
            && let Some(int_ty) = binding.writes.integer
            && int_ty.deref(ctx).width() == 64
        {
            let int_handle: TypeHandle = int_ty.into();
            value = self
                .mir
                .emit_value(NumericCastOp::new(ctx, value, int_handle), ctx);
        }
        Ok(value)
    }

    pub(super) fn decode_json(
        &mut self,
        ctx: &mut Context,
        input: Value,
        target: TypeHandle,
    ) -> Result<Value> {
        ensure_unsupported!(
            JsonSchema::supports_descriptor(ctx, target),
            "unsupported JSON schema"
        );
        Ok(self.mir.emit_value(
            perry_mir::JsonDecodeOp::new(ctx, input, target, target),
            ctx,
        ))
    }

    pub(super) fn unbox_json(
        &mut self,
        ctx: &mut Context,
        input: Value,
        target: TypeHandle,
    ) -> Result<Value> {
        if JsonSchema::unboxes(ctx, target) {
            self.decode_json(ctx, input, target)
        } else {
            Ok(self
                .mir
                .emit_value(perry_mir::JsonUnboxOp::new(ctx, input, target), ctx))
        }
    }

    /// Unsupported cursor targets retain the JSON value for later coercion.
    pub(super) fn parse_json_text(
        &mut self,
        ctx: &mut Context,
        input: &'s Expr,
        target: Option<(TypeHandle, TypeHandle)>,
    ) -> Result<Value> {
        let value = self.expression(ctx, input)?;
        let text = self.display(ctx, value)?;
        let Some((schema, storage)) = target.filter(|&(ty, _)| {
            !ty.deref(ctx).is::<JsonType>() && JsonSchema::supports_descriptor(ctx, ty)
        }) else {
            return Ok(self.intrinsic(ctx, Intrinsic::JsonParse, vec![text]));
        };
        let source = if JsonSchema::supports_cursor(ctx, schema) {
            text
        } else {
            self.intrinsic(ctx, Intrinsic::JsonParse, vec![text])
        };
        if schema != storage && perry_mir::can_widen(ctx, schema, storage) {
            let native = self.decode_json(ctx, source, schema)?;
            return self.fit(ctx, native, storage);
        }
        Ok(self.mir.emit_value(
            perry_mir::JsonDecodeOp::new(ctx, source, schema, storage),
            ctx,
        ))
    }

    pub(super) fn object_spread(
        &mut self,
        ctx: &mut Context,
        parts: &'s [ObjectPart],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let target = expected
            .and_then(|ty| perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty)))
            .filter(|r| r.deref(ctx).kind() == RecordKind::Object);
        let dictionary =
            expected.filter(|&ty| crate::lower::shapes::dict_entry_types(ctx, ty).is_some());
        let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        let json = object.get_type(ctx);
        for (index, part) in parts.iter().enumerate() {
            match part {
                ObjectPart::Computed { key, value } => {
                    let key = self.dynamic_operand(ctx, key)?;
                    let key = self.property_key(ctx, key)?;
                    let val = self.dynamic_operand(ctx, value)?;
                    if self
                        .definitions
                        .plan
                        .flags
                        .observes(Observation::FunctionName)
                        && matches!(value, Expr::Closure { .. })
                    {
                        let zero = self.mir.i32(ctx, 0);
                        self.intrinsic_void(
                            ctx,
                            VoidIntrinsic::JsonSetFunctionName,
                            vec![val, key, zero],
                        );
                    }
                    self.define_member(ctx, object, key, val, None, ENUMERABLE);
                }
                ObjectPart::Define(name, expr) => {
                    let key = self.mir.string(ctx, name);
                    let overwritten = parts[index + 1..].iter().any(|later| match later {
                        ObjectPart::Spread(_) | ObjectPart::Computed { .. } => true,
                        ObjectPart::Define(other, _) => other == name,
                    });
                    let hint = if overwritten {
                        json
                    } else {
                        target
                            .and_then(|r| r.deref(ctx).field(name))
                            .map_or(json, |(_, ty)| ty)
                    };
                    let value = self.expression_with(ctx, expr, Some(hint))?;
                    self.intrinsic_void(ctx, VoidIntrinsic::JsonSet, vec![object, key, value]);
                }
                ObjectPart::Spread(expr) => {
                    let input = self.expression_with(ctx, expr, Some(json))?;
                    self.copy_properties(ctx, object, input, &[])?;
                }
            }
        }
        match target.map(Into::into).or(dictionary) {
            Some(target) => self.decode_json(ctx, object, target),
            None => Ok(object),
        }
    }

    pub(super) fn copy_properties(
        &mut self,
        ctx: &mut Context,
        object: Value,
        source: Value,
        excluded: &[Value],
    ) -> Result<()> {
        if let Some(target) = self.runtime_target(Runtime::CopyProperties) {
            let keys = self.packed_values(ctx, excluded)?;
            self.call_instance(ctx, target, &[object, source, keys])?;
        } else {
            if !excluded.is_empty() {
                return Err(internal!("missing filtered property copy"));
            }
            self.intrinsic_void(
                ctx,
                VoidIntrinsic::JsonSpreadProperties,
                vec![object, source],
            );
        }
        Ok(())
    }

    pub(super) fn dynamic_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        match expr {
            Expr::Null => Ok(self.intrinsic(ctx, Intrinsic::JsonNull, vec![])),
            Expr::Undefined => Ok(self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
            _ => {
                let value = self.expression(ctx, expr)?;
                self.box_json(ctx, value)
            }
        }
    }

    pub(super) fn box_json(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        dynamic_form(ctx, value.get_type(ctx))?;
        Ok(self.json_argument(ctx, value))
    }

    pub(super) fn json_argument(&mut self, ctx: &mut Context, value: Value) -> Value {
        if value.get_type(ctx).deref(ctx).is::<JsonType>() {
            value
        } else {
            self.mir
                .emit_value(perry_mir::JsonBoxOp::new(ctx, value), ctx)
        }
    }
}
