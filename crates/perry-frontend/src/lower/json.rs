//! Explicit, checked JSON schema conversion into ordinary native aggregates.
use super::*;
use crate::engine::solve::{GeneratedCall, Runtime};
use perry_hir::ir::ObjectPart;
use perry_mir::JsonSchema;
use std::borrow::Cow;

/// Fails for a value of `ty` that holds a Temporal value, which has no dynamic form: no
/// prototype reaches its methods, and `JSON.stringify` cannot call its `toJSON`.
fn dynamic_form(ctx: &Context, ty: TypeHandle) -> Result<()> {
    use perry_mir::ValueKind as Kind;
    let temporal = perry_mir::nested_types(ctx, [ty]).any(|ty| {
        matches!(
            Kind::of(ctx, ty),
            Some(Kind::Instant | Kind::PlainDate | Kind::PlainDateTime)
        )
    });
    ensure_diag!(
        !temporal,
        codes::UNSUPPORTED_CONSTRUCT,
        "a Temporal value as a dynamic value is not supported; convert it with toString()"
    );
    Ok(())
}

/// Accepted deviation: JSON revivers and indentation are diagnosed at compile time.
pub(super) const JSON_CALLBACKS: &str = "JSON revivers and indentation are not supported (accepted profile): parse into a typed shape and transform it in code";

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn stringify(
        &mut self,
        ctx: &mut Context,
        value: Value,
        replacer: Option<Value>,
    ) -> Result<Value> {
        dynamic_form(ctx, value.get_type(ctx))?;
        if let Some(target) = self.runtime_target(Runtime::Stringify) {
            let replacer = match replacer {
                Some(value) => value,
                None => self.absent_literal(ctx, false, None)?,
            };
            return self
                .invoke_runtime(ctx, target, (&[value, replacer]).into())?
                .ok_or_else(|| internal!("missing serialization result"));
        }
        Ok(self.emit_value(JsonStringifyOp::new(ctx, value), ctx))
    }

    pub(super) fn runtime_target(&self, function: Runtime) -> Option<GeneratedCall> {
        let plans = &self.shapes.specialization.instances;
        if let Some(&target) = plans.shared_calls.get(&function) {
            return Some(GeneratedCall {
                target,
                hooks: None,
            });
        }
        plans.runtime_target(
            self.frame.owner,
            self.runtime_arm,
            self.runtime_site,
            function,
        )
    }

    pub(super) fn runtime_call<'a>(
        &mut self,
        ctx: &mut Context,
        function: Runtime,
        arguments: impl Into<Cow<'a, [Value]>>,
    ) -> Result<Option<Value>> {
        let Some(target) = self.runtime_target(function) else {
            return Ok(None);
        };
        self.invoke_runtime(ctx, target, arguments.into())
    }

    pub(super) fn invoke_runtime(
        &mut self,
        ctx: &mut Context,
        target: GeneratedCall,
        mut arguments: Cow<'_, [Value]>,
    ) -> Result<Option<Value>> {
        if let Some(hooks) = target.hooks {
            arguments.to_mut().push(self.boolean(ctx, hooks));
        }
        self.call_instance(ctx, target.target, &arguments)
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
                return self.display_as(ctx, value, super::coerce::DisplayMode::StringCall);
            }
            (Intrinsic::JsonToNumber | Intrinsic::JsonNumberCall, &[value]) => {
                let primitive = self.primitive_operand(ctx, value, "number")?;
                return Ok(self.intrinsic(ctx, op, vec![primitive]));
            }
            (Intrinsic::JsonHasProperty, _) => Runtime::HasProperty,
            // ToPropertyKey of an object key calls its methods.
            (Intrinsic::JsonDescriptor, &[target, key]) => {
                let key = self.property_key(ctx, key)?;
                return Ok(self.intrinsic(ctx, op, vec![target, key]));
            }
            _ if let Some(function) = Runtime::implementation(op) => function,
            _ => return Ok(self.intrinsic(ctx, op, values)),
        };
        let Some(target) = self.runtime_target(function) else {
            return Ok(self.intrinsic(ctx, op, values));
        };
        self.invoke_runtime(ctx, target, values.into())?
            .ok_or_else(|| internal!("missing runtime target for {op:?}"))
    }

    /// The intrinsic `op` that `runtime.ts` calls as an ambient function with `args`, run as
    /// the built-in call it implements: each JSON operand boxed, each other one fitted to its
    /// type.
    pub(super) fn bridged_intrinsic(
        &mut self,
        ctx: &mut Context,
        op: Intrinsic,
        args: &'s [Expr],
    ) -> Result<Option<Value>> {
        if args.len() != op.arity() {
            bail_internal!("{op:?} takes {} operands", op.arity());
        }
        if op == Intrinsic::NewCollectionEntry {
            let collection = self.defined_operand(ctx, &args[0])?;
            if let Some(layout) = self.shapes.collection_box(ctx, collection.get_type(ctx)) {
                let [key_ty, value_ty] = layout.fields.key_value();
                let key = self.expression_with(ctx, &args[1], Some(key_ty))?;
                let key = self.fit(ctx, key, key_ty)?;
                let mut fields = vec![key];
                if matches!(layout.fields, perry_mir::iteration::Yield::Pair(..)) {
                    let value = self.expression_with(ctx, &args[2], Some(value_ty))?;
                    fields.push(self.fit(ctx, value, value_ty)?);
                } else {
                    self.expression(ctx, &args[2])?;
                }
                fields.push(self.boolean(ctx, true));
                fields.push(self.number_operand(ctx, &args[3])?);
                return Ok(Some(
                    self.emit_value(AllocOp::new(ctx, layout.entry, fields), ctx),
                ));
            }
            let collection = self.box_json(ctx, collection)?;
            let key = self.dynamic_operand(ctx, &args[1])?;
            let value = self.dynamic_operand(ctx, &args[2])?;
            let sequence = self.number_operand(ctx, &args[3])?;
            return Ok(Some(self.intrinsic(
                ctx,
                op,
                vec![collection, key, value, sequence],
            )));
        }
        if op == Intrinsic::RetireCollectionEntry {
            let entry = self.defined_operand(ctx, &args[0])?;
            if let Some(record) = perry_mir::typed::<RecordType>(ctx, entry.get_type(ctx)) {
                let fields = record.deref(ctx).fields().to_diag(ctx)?.to_vec();
                for (name, ty) in fields.into_iter().rev().skip(1) {
                    let zero = self.emit_value(perry_mir::UndefOp::new(ctx, ty), ctx);
                    self.emit_unchecked(FieldSetOp::new(ctx, entry, name, zero), ctx);
                }
            } else {
                let entry = self.box_json(ctx, entry)?;
                self.intrinsic_void(ctx, op, vec![entry]);
            }
            return Ok(None);
        }
        if let Some(slot) = hir_compat::collection_slot(op, args) {
            let receiver = self.defined_operand(ctx, &args[0])?;
            if let Some(record) = perry_mir::typed::<RecordType>(ctx, receiver.get_type(ctx)) {
                let name = format!("_{slot}");
                if op == Intrinsic::CollectionSlot {
                    return self.record_field(ctx, receiver, &name).map(Some);
                }
                let (_, ty) = record
                    .deref(ctx)
                    .field(&name)
                    .ok_or_else(|| internal!("missing collection slot {slot}"))?;
                let value = self.expression_with(ctx, &args[2], Some(ty))?;
                let value = self.fit(ctx, value, ty)?;
                self.emit_unchecked(FieldSetOp::new(ctx, receiver, name, value), ctx);
                return Ok(None);
            }
            let receiver = self.box_json(ctx, receiver)?;
            let index = self.number(ctx, slot as f64);
            if op == Intrinsic::CollectionSlot {
                return Ok(Some(self.intrinsic(ctx, op, vec![receiver, index])));
            }
            let value = self.dynamic_operand(ctx, &args[2])?;
            self.intrinsic_void(ctx, op, vec![receiver, index, value]);
            return Ok(None);
        }
        if let Some(target) = Runtime::implementation(op).and_then(|f| self.runtime_target(f)) {
            let mut values = Vec::with_capacity(args.len() + usize::from(target.hooks.is_some()));
            for arg in args {
                values.push(self.expression(ctx, arg)?);
            }
            return self.invoke_runtime(ctx, target, values.into());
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
        if op.result_kinds().is_empty() {
            self.intrinsic_void(ctx, op, values);
            return Ok(None);
        }
        self.guest_intrinsic(ctx, op, values).map(Some)
    }

    pub(super) fn stringify_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let mut value = self.expression(ctx, expr)?;
        if let Some(src) = self.integer64_source(ctx, value) {
            value = src;
        } else if let Expr::LocalGet(id) = expr
            && let Some(super::bindings::Binding::Local(binding)) = self.shapes.bindings.get(*id)
            && let Some(int_ty) = binding.writes.integer
            && int_ty.deref(ctx).width() == 64
        {
            let int_handle: TypeHandle = int_ty.into();
            value = self.emit_value(NumericCastOp::new(ctx, value, int_handle), ctx);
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
        Ok(self.emit_value(perry_mir::JsonDecodeOp::new(ctx, input, target), ctx))
    }

    /// Unsupported cursor targets retain the JSON value for later coercion.
    pub(super) fn parse_json_text(
        &mut self,
        ctx: &mut Context,
        input: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let value = self.expression(ctx, input)?;
        let text = self.display(ctx, value)?;
        match expected
            .filter(|ty| !ty.deref(ctx).is::<JsonType>() && JsonSchema::supports_cursor(ctx, *ty))
        {
            Some(target) => self.decode_json(ctx, text, target),
            None => Ok(self.intrinsic(ctx, Intrinsic::JsonParse, vec![text])),
        }
    }

    pub(super) fn object_spread(
        &mut self,
        ctx: &mut Context,
        parts: &'s [ObjectPart],
        expected: Option<TypeHandle>,
        solved: Option<crate::engine::types::Ty>,
    ) -> Result<Value> {
        use crate::engine::types::{Ty, TyKind};
        let record = |ty| {
            perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))
                .filter(|r| r.deref(ctx).kind() == RecordKind::Object)
        };
        if let Some(ty) = expected
            && collections::iterable_record(ctx, ty).is_some()
        {
            bail_diag!(
                codes::TYPE_MISMATCH,
                "a plain object cannot initialize a Map or Set"
            );
        }
        if let Some(fields) = hir_compat::literal_properties(parts) {
            return self.record_literal(ctx, &fields, expected, RecordKind::Object);
        }
        let target = if solved == Some(Ty::DYNAMIC) {
            None
        } else {
            match expected.and_then(record) {
                Some(record) => Some(record),
                None => solved
                    .filter(|&ty| {
                        matches!(self.shapes.types.source.kind(ty), TyKind::Object { .. })
                    })
                    .filter(|&ty| !self.shapes.types.source.is_open(ty))
                    .map(|ty| self.shapes.resolved_binding(ty))
                    .transpose()?
                    .and_then(|b| record(b.carrier)),
            }
        };
        let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        let json = object.get_type(ctx);
        for (index, part) in parts.iter().enumerate() {
            match part {
                ObjectPart::Computed { key, value } => {
                    let key = self.dynamic_operand(ctx, key)?;
                    let key = self.property_key(ctx, key)?;
                    let val = self.dynamic_operand(ctx, value)?;
                    if self.shapes.specialization.flags.reads_function_name
                        && matches!(value, Expr::Closure { .. })
                    {
                        let zero = self.i32(ctx, 0);
                        self.intrinsic_void(
                            ctx,
                            Intrinsic::JsonSetFunctionName,
                            vec![val, key, zero],
                        );
                    }
                    self.define_member(ctx, object, key, val, None, ENUMERABLE);
                }
                ObjectPart::Define(name, expr) => {
                    let key = self.string(ctx, name);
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
                    self.intrinsic_void(ctx, Intrinsic::JsonSet, vec![object, key, value]);
                }
                ObjectPart::Spread(expr) => {
                    let input = self.expression_with(ctx, expr, Some(json))?;
                    self.copy_properties(ctx, object, input, &[])?;
                }
            }
        }
        match target {
            Some(target) => self.decode_json(ctx, object, target.into()),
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
        use crate::lower::control_flow::{Holes, Input};
        if excluded.is_empty() && !self.signatures.solved.has_boxed_dispatcher() {
            self.intrinsic_void(ctx, Intrinsic::JsonSpreadProperties, vec![object, source]);
            return Ok(());
        }
        let keys = self.intrinsic(ctx, Intrinsic::JsonEnumerableKeys, vec![source]);
        self.iterate(
            ctx,
            Input::Array(keys, Holes::Dense),
            |b, ctx, key, _, next, _| {
                let key = b.yield_value(ctx, key)?;
                for &name in excluded {
                    let equal = b.intrinsic(ctx, Intrinsic::JsonStrictEqual, vec![name, key]);
                    let copy = b.new_block(ctx, "copy_property");
                    b.branch(ctx, equal, next, copy);
                    b.switch_to(copy);
                }
                let value = b.dynamic_property(ctx, source, key, None)?;
                b.define_member(ctx, object, key, value, None, ENUMERABLE);
                Ok(())
            },
        )
    }

    pub(super) fn json_operand(&mut self, ctx: &mut Context, value: Value) -> Option<Value> {
        let ty = value.get_type(ctx);
        let json = present_type(ctx, ty).deref(ctx).is::<JsonType>();
        let boxed = !ty.deref(ctx).is::<JsonType>();
        // An optional JSON value, which no Temporal value is, boxes with its absence.
        json.then(|| match boxed {
            true => self.emit_value(perry_mir::JsonBoxOp::new(ctx, value), ctx),
            false => value,
        })
    }

    pub(super) fn dynamic_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        match expr {
            Expr::Null => Ok(self.intrinsic(ctx, Intrinsic::JsonNull, vec![])),
            Expr::Undefined => Ok(self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
            _ => {
                let value = self.expression(ctx, expr)?;
                Ok(self.box_json(ctx, value)?)
            }
        }
    }

    pub(super) fn box_json(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if value.get_type(ctx).deref(ctx).is::<JsonType>() {
            return Ok(value);
        }
        dynamic_form(ctx, value.get_type(ctx))?;
        Ok(self.emit_value(perry_mir::JsonBoxOp::new(ctx, value), ctx))
    }
}
