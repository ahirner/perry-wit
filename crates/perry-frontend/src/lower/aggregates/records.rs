//! Native record construction and projection.
use super::*;
use crate::engine::builtins::GeneratorKind;
use crate::engine::solve::SiteResolution;
use crate::engine::types::{BoxedId, FuncIdentity, Idx, InstanceId, TemplateId};

impl<'s> FunctionBuilder<'s, '_> {
    /// A function object of `kind` for a boxed arm (`std_json_closure`); a generator function's
    /// shares its own properties with its calls ([Self::generator_properties]).
    pub(in crate::lower) fn new_function(
        &mut self,
        ctx: &mut Context,
        arm: BoxedId,
        env: Value,
        kind: u64,
        prototype: Option<Value>,
    ) -> Result<Value> {
        let (index, dispatch) = self.shapes.specialization.instances.boxed_arm(arm)?;
        let view = &self.shapes.specialization.templates[dispatch.identity.template];
        let (kind, shared) = if let Some(generator) = view.generator {
            (
                3,
                Some(self.generator_properties(ctx, dispatch.identity, env, generator)?),
            )
        } else {
            (kind, prototype)
        };
        let index = self.i32(ctx, index);
        let kind = self.i32(ctx, kind);
        let shared =
            shared.unwrap_or_else(|| self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]));
        let function = self.intrinsic(ctx, Intrinsic::JsonClosure, vec![index, env, kind, shared]);
        let prototype = view.function_prototype();
        if prototype != "Function" && self.shapes.specialization.initializes_builtins() {
            let name = self.string(ctx, prototype);
            let parent = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
            self.intrinsic_void(
                ctx,
                VoidIntrinsic::JsonLinkPrototype,
                vec![function, parent],
            );
        }
        Ok(function)
    }

    /// The own properties of the generator function `identity`, which its function object and
    /// its generator objects share. Each evaluation of a generator function expression makes
    /// its own, which its environment `env` holds; another generator function has one set, in
    /// a global.
    fn generator_properties(
        &mut self,
        ctx: &mut Context,
        identity: FuncIdentity,
        env: Value,
        kind: GeneratorKind,
    ) -> Result<Value> {
        if self.shapes.specialization.templates[identity.template]
            .generator_environment()
            .is_none()
        {
            return self.global_generator_properties(ctx, identity.template, kind);
        }
        let layout = self.shapes.environment(identity)?;
        let slot = self.shapes.specialization.instances.environment_fields[layout.fields]
            .iter()
            .position(|field| {
                matches!(
                    field,
                    crate::engine::EnvironmentField::GeneratorProperties(_)
                )
            })
            .ok_or_else(|| internal!("generator environment without its properties"))?;
        self.capture_field(ctx, env, slot)
    }

    pub(in crate::lower) fn generator_object(
        &mut self,
        ctx: &mut Context,
        obj: &'s Expr,
        driver: Option<InstanceId>,
    ) -> Result<Value> {
        let (kind, resume, arm) = if let Some(target) = driver {
            let step = self.dynamic_operand(ctx, obj)?;
            let resume = self
                .call_instance(ctx, target, &[step])?
                .ok_or_else(|| internal!("missing generator resume function"))?;
            (GeneratorKind::Async, resume, 0)
        } else {
            let Some(SiteResolution::Boxed {
                arm,
                env: Some(closure),
            }) = self.site(obj)?.resolution
            else {
                bail_internal!("missing generator frame")
            };
            let env = self.with_runtime_site(obj, |b| b.closure_environment(ctx, closure))?;
            let (index, _) = self.shapes.specialization.instances.boxed_arm(arm)?;
            (GeneratorKind::Sync, env, index)
        };
        let properties = match self.frame.generator_properties {
            Some(properties) => properties,
            None => {
                let BodyOwner::Function(id) = self.frame.owner else {
                    bail_internal!("generator object outside a function")
                };
                let function = self.signature(id)?.source();
                let function = function.ok_or_else(|| internal!("native generator"))?;
                self.global_generator_properties(ctx, function.template, kind)?
            }
        };
        let index = self.i32(ctx, arm);
        Ok(self.intrinsic(
            ctx,
            Intrinsic::JsonGenerator,
            vec![resume, properties, index],
        ))
    }

    /// The own properties of the generator function `template`, which is no function expression.
    fn global_generator_properties(
        &mut self,
        ctx: &mut Context,
        template: TemplateId,
        kind: GeneratorKind,
    ) -> Result<Value> {
        let name = format!("generator_properties_{}", template.index());
        self.cached_json(ctx, name, |b, ctx| {
            Ok(b.new_generator_properties(ctx, template, kind))
        })
    }

    /// New own properties of the generator function `template`: `length` and `name` for the
    /// function object of one of its arms, and a new `prototype`.
    fn new_generator_properties(
        &mut self,
        ctx: &mut Context,
        template: TemplateId,
        kind: GeneratorKind,
    ) -> Value {
        let arms = &self.shapes.specialization.instances.boxed;
        let index = arms
            .iter()
            .position(|(_, arm)| arm.identity.template == template)
            .map_or(u64::from(u32::MAX), perry_mir::function::arm);
        let index = self.i32(ctx, index);
        let asynchronous = self.boolean(ctx, kind == GeneratorKind::Async);
        self.intrinsic(
            ctx,
            Intrinsic::JsonGeneratorProperties,
            vec![index, asynchronous],
        )
    }

    pub(in crate::lower) fn closure_value(
        &mut self,
        ctx: &mut Context,
        closure: crate::engine::ClosureValue,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let env = self.closure_environment(ctx, closure)?;
        self.function_value(ctx, closure.identity, Some(env), expected)
    }

    /// The environment record a closure captures, before any function-value wrapping.
    pub(in crate::lower) fn closure_environment(
        &mut self,
        ctx: &mut Context,
        closure: crate::engine::ClosureValue,
    ) -> Result<Value> {
        use crate::engine::EnvironmentField;
        let layout = self.shapes.environment(closure.identity)?;
        let record = layout.record;
        let plans = &self.shapes.specialization.instances;
        let mut conversions = plans.capture_conversions[closure.conversions]
            .iter()
            .copied()
            .peekable();
        let fields = &plans.environment_fields[layout.fields];
        let mut values = Vec::with_capacity(fields.len());
        for &field in fields {
            let ty = self
                .shapes
                .storage_binding(ctx, field.storage())?
                .expected_type(ctx);
            let value = match field {
                EnvironmentField::Receiver(_) => self.class_this(ctx)?,
                EnvironmentField::ClassEnvironment(_) => self.frame.class_env()?,
                EnvironmentField::Unit => self.number(ctx, 0.0),
                EnvironmentField::GeneratorProperties(kind) => {
                    self.new_generator_properties(ctx, closure.identity.template, kind)
                }
                EnvironmentField::Settler(_) => {
                    bail_internal!("promise settlement handle in a source closure")
                }
                EnvironmentField::Capture {
                    local, cell: true, ..
                } => {
                    let slot = self.local(ctx, local)?;
                    self.load(ctx, slot)?
                }
                EnvironmentField::Capture { local, .. } => {
                    if let Some((_, conversion)) = conversions.next_if(|&(id, _)| id == local) {
                        conversion.emit(self, ctx, |b, ctx, _| b.load_binding(ctx, local))?
                    } else {
                        self.load_binding(ctx, local)?
                    }
                }
            };
            values.push(self.fit(ctx, value, ty)?);
        }
        let order = (0..values.len() as u32).collect();
        Ok(self.emit_value(AllocOp::ordered(ctx, record, values, order), ctx))
    }

    pub(crate) fn record_literal(
        &mut self,
        ctx: &mut Context,
        fields: &[(&str, &'s Expr)],
        expected: Option<TypeHandle>,
        kind: RecordKind,
    ) -> Result<Value> {
        let expected = expected.map(|ty| present_type(ctx, ty));
        let expected = if let Some(ty) =
            expected.filter(|ty| ty.deref(ctx).is::<perry_mir::ValueUnionType>())
        {
            perry_mir::VariantType::of(ctx, ty)
                .to_diag(ctx)?
                .case("object")
                .flatten()
        } else {
            expected
        };
        if kind == RecordKind::Object {
            if expected.is_some_and(|ty| ty.deref(ctx).is::<JsonType>()) {
                let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
                for &(name, expr) in fields {
                    let value = self.expression_with(ctx, expr, expected)?;
                    self.json_put(ctx, object, name, value);
                }
                return Ok(object);
            }
            if let Some(ty) = expected
                && ty.deref(ctx).is::<perry_mir::VariantType>()
            {
                return self.variant_literal(ctx, ty, fields);
            }
            if let Some(ty) = expected
                && let Some((_, value, tuple)) =
                    crate::lower::collections::dict_entry_types(ctx, ty)
            {
                return self.dict_literal(ctx, fields, value, tuple);
            }
        }
        let expected = expected
            .and_then(|ty| perry_mir::typed::<RecordType>(ctx, ty))
            .filter(|record| record.deref(ctx).kind() == kind);
        // A function the literal's own shape erases is stored where the expected shape holds
        // the field, as one of the identities the field joins.
        let holds = |ctx: &Context, record: Option<TypedHandle<RecordType>>, name: &str| {
            record.is_some_and(|record| record.deref(ctx).field(name).is_some())
        };
        let mut retained = Vec::with_capacity(fields.len());
        for &(name, value) in fields {
            if !self.erased_operand(value)? || holds(ctx, expected, name) {
                retained.push(name);
            }
        }
        if let Some(record) = expected {
            let def = record.deref(ctx);
            let missing: Vec<_> = def
                .fields()
                .to_diag(ctx)?
                .iter()
                .filter(|(name, ty)| {
                    !admits_undefined(ctx, *ty) && !retained.contains(&name.as_str())
                })
                .map(|(name, _)| name.as_str())
                .collect();
            if !missing.is_empty() {
                bail_diag!(
                    codes::MISSING_REQUIRED_FIELD,
                    "missing required record fields: {}",
                    missing.join(", ")
                );
            }
        }
        let expected = expected.filter(|r| {
            retained
                .iter()
                .all(|name| r.deref(ctx).field(name).is_some())
        });
        let mut values = Vec::with_capacity(retained.len());
        for &(name, expr) in fields {
            if self.erased_operand(expr)? && !holds(ctx, expected, name) {
                self.discard_function_operand(ctx, expr)?;
                continue;
            }
            let hint = expected
                .and_then(|r| r.deref(ctx).field(name))
                .map(|(_, ty)| ty);
            let value = self.expression_with(ctx, expr, hint)?;
            if let Some((_, previous)) = values.iter_mut().find(|(key, _)| *key == name) {
                *previous = value;
            } else {
                values.push((name, value));
            }
        }
        let record = match expected {
            Some(record) => record,
            None => self.shapes.mir_record(
                ctx,
                values
                    .iter()
                    .map(|(name, v)| (name.to_string(), v.get_type(ctx)))
                    .collect(),
            )?,
        };
        // Each field's type with the value written to it, if any.
        let mut slots: Vec<(TypeHandle, Option<Value>)> =
            (record.deref(ctx).fields().to_diag(ctx)?)
                .iter()
                .map(|&(_, ty)| (ty, None))
                .collect();
        let mut order = Vec::with_capacity(values.len());
        for (name, value) in values {
            let (i, slot) = record
                .deref(ctx)
                .field(name)
                .and_then(|(i, _)| Some((i, slots.get_mut(i)?)))
                .ok_or_else(|| internal!("missing field {name}"))?;
            slot.1 = Some(
                self.fit(ctx, value, slot.0)
                    .map_err(|err| err.with_note(format!("in record field '{name}'")))?,
            );
            order.push(i as u32);
        }
        let slots = slots
            .into_iter()
            .map(|(ty, slot)| {
                slot.unwrap_or_else(|| self.emit_value(OmittedOp::with_type(ctx, ty), ctx))
            })
            .collect();
        Ok(self.emit_value(AllocOp::ordered(ctx, record, slots, order), ctx))
    }

    pub(crate) fn object_rest(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        excluded: &[String],
        computed: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let source = self.defined_operand(ctx, object)?;
        let target =
            expected.and_then(|ty| perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty)));
        let json = JsonType::get(ctx).into();
        let source = self.fit(ctx, source, json)?;
        let result = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        let mut keys = Vec::with_capacity(excluded.len() + computed.len());
        keys.extend(excluded.iter().map(|name| self.string(ctx, name)));
        for key in computed {
            keys.push(self.dynamic_operand(ctx, key)?);
        }
        self.copy_properties(ctx, result, source, &keys)?;
        match target {
            Some(target) => self.decode_json(ctx, result, target.into()),
            None => Ok(result),
        }
    }

    pub(in crate::lower) fn copy_record(
        &mut self,
        ctx: &mut Context,
        source: Value,
        record: TypedHandle<RecordType>,
        mut copy_field: impl FnMut(&mut Self, &mut Context, Value, TypeHandle) -> Result<Value>,
    ) -> Result<Value> {
        let fields = record.deref(ctx).fields().to_diag(ctx)?.to_vec();
        let mut values = Vec::with_capacity(fields.len());
        let source_shape = perry_mir::typed::<RecordType>(ctx, source.get_type(ctx));
        for (name, ty) in fields {
            if source_shape.is_some_and(|r| r.deref(ctx).field(&name).is_none()) {
                values.push(self.emit_value(OmittedOp::with_type(ctx, ty), ctx));
                continue;
            }
            let field = self.record_field(ctx, source, &name)?;
            let value = if admits_undefined(ctx, field.get_type(ctx)) && admits_undefined(ctx, ty) {
                let present = FieldPresentOp::new(ctx, source, name).to_diag(ctx)?;
                let present = self.emit_value(present, ctx);
                self.choose(
                    ctx,
                    ty,
                    present,
                    |b, ctx| copy_field(b, ctx, field, ty),
                    |b, ctx| Ok(b.emit_value(OmittedOp::with_type(ctx, ty), ctx)),
                )?
            } else {
                copy_field(self, ctx, field, ty)?
            };
            values.push(value);
        }
        let value = self.emit_value(AllocOp::ordered(ctx, record, values, Vec::new()), ctx);
        // An object's dynamic properties carry over; a decoded tuple's extra word is its source.
        if record.deref(ctx).kind() == RecordKind::Object {
            self.intrinsic_void(ctx, VoidIntrinsic::JsonSpread, vec![value, source]);
        }
        Ok(value)
    }
}
