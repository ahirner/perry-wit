//! Native record construction and projection.
use super::*;
use crate::engine::decisions::SiteResolution;
use crate::engine::types::GeneratorKind;
use crate::engine::types::{BoxedId, FuncIdentity, Idx, InstanceId, TemplateId};

impl<'s> FunctionBuilder<'s, '_> {
    /// A function object of `kind` for a boxed arm (`std_json_closure`); a generator function's
    /// shares its own properties with its calls ([Self::generator_properties]).
    pub(in crate::lower) fn new_function(
        &mut self,
        arm: BoxedId,
        env: Value,
        kind: u64,
        prototype: Option<Value>,
    ) -> Result<Value> {
        let (index, dispatch) = self.definitions.plan.instances.boxed_arm(arm)?;
        let view = &self.definitions.plan.templates[dispatch.identity.template];
        let (kind, shared) = if let Some(generator) = view.generator {
            (
                3,
                Some(self.generator_properties(dispatch.identity, env, generator)?),
            )
        } else {
            (kind, prototype)
        };
        let index = self.mir.i32(self.ctx, index);
        let kind = self.mir.i32(self.ctx, kind);
        let shared = shared.unwrap_or_else(|| self.intrinsic(Intrinsic::JsonUndefined, vec![]));
        let function = self.intrinsic(Intrinsic::JsonClosure, vec![index, env, kind, shared]);
        let prototype = view.function_prototype();
        if prototype != "Function" && self.definitions.plan.initializes_builtins() {
            let name = self.mir.string(self.ctx, prototype);
            let parent = self.intrinsic(Intrinsic::JsonBuiltinPrototype, vec![name]);
            self.intrinsic_void(VoidIntrinsic::JsonLinkPrototype, vec![function, parent]);
        }
        Ok(function)
    }

    /// The own properties of the generator function `identity`, which its function object and
    /// its generator objects share. Each evaluation of a generator function expression makes
    /// its own, which its environment `env` holds; another generator function has one set, in
    /// a global.
    fn generator_properties(
        &mut self,
        identity: FuncIdentity,
        env: Value,
        kind: GeneratorKind,
    ) -> Result<Value> {
        if self.definitions.plan.templates[identity.template]
            .generator_environment()
            .is_none()
        {
            return self.global_generator_properties(identity.template, kind);
        }
        let layout = self.shapes.environment(identity)?;
        let slot = self.definitions.plan.instances.environment_fields[layout.fields]
            .iter()
            .position(|field| {
                matches!(
                    field,
                    crate::engine::EnvironmentField::GeneratorProperties(_)
                )
            })
            .ok_or_else(|| internal!("generator environment without its properties"))?;
        self.capture_field(env, slot)
    }

    pub(in crate::lower) fn generator_object(
        &mut self,
        obj: &'s Expr,
        driver: Option<InstanceId>,
    ) -> Result<Value> {
        let (kind, resume, arm) = if let Some(target) = driver {
            let step = self.dynamic_operand(obj)?;
            let resume = self
                .call_instance(target, &[step])?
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
            let env = self.with_runtime_site(obj, |b| b.closure_environment(closure))?;
            let (index, _) = self.definitions.plan.instances.boxed_arm(arm)?;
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
                self.global_generator_properties(function.template, kind)?
            }
        };
        let index = self.mir.i32(self.ctx, arm);
        Ok(self.intrinsic(Intrinsic::JsonGenerator, vec![resume, properties, index]))
    }

    /// The own properties of the generator function `template`, which is no function expression.
    fn global_generator_properties(
        &mut self,
        template: TemplateId,
        kind: GeneratorKind,
    ) -> Result<Value> {
        let name = format!("generator_properties_{}", template.index());
        self.cached_json(name, |b| Ok(b.new_generator_properties(template, kind)))
    }

    /// New own properties of the generator function `template`: `length` and `name` for the
    /// function object of one of its arms, and a new `prototype`.
    fn new_generator_properties(&mut self, template: TemplateId, kind: GeneratorKind) -> Value {
        let arms = &self.definitions.plan.instances.boxed;
        let index = arms
            .iter()
            .position(|(_, arm)| arm.identity.template == template)
            .map_or(u64::from(u32::MAX), perry_mir::function::arm);
        let index = self.mir.i32(self.ctx, index);
        let asynchronous = self.mir.boolean(self.ctx, kind == GeneratorKind::Async);
        self.intrinsic(
            Intrinsic::JsonGeneratorProperties,
            vec![index, asynchronous],
        )
    }

    pub(in crate::lower) fn closure_value(
        &mut self,
        identity: FuncIdentity,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let env = self.closure_environment(identity)?;
        self.function_value(identity, Some(env), expected)
    }

    /// The environment record a closure captures, before any function-value wrapping.
    pub(in crate::lower) fn closure_environment(
        &mut self,
        identity: FuncIdentity,
    ) -> Result<Value> {
        use crate::engine::EnvironmentField;
        let layout = self.shapes.environment(identity)?;
        let record = layout.record;
        let plans = &self.definitions.plan.instances;
        let fields = &plans.environment_fields[layout.fields];
        let mut values = Vec::with_capacity(fields.len());
        for &field in fields {
            let ty = self
                .shapes
                .storage_binding(self.ctx, field.storage())?
                .expected_type(self.ctx);
            let value = match field {
                EnvironmentField::Receiver(_) => self.class_this()?,
                EnvironmentField::ClassEnvironment(_) => self.frame.class_env()?,
                EnvironmentField::Unit => self.mir.number(self.ctx, 0.0),
                EnvironmentField::GeneratorProperties(kind) => {
                    self.new_generator_properties(identity.template, kind)
                }
                EnvironmentField::Settler(_) => {
                    bail_internal!("promise settlement handle in a source closure")
                }
                EnvironmentField::Capture {
                    local, cell: true, ..
                } => {
                    let slot = self.local(local)?;
                    self.mir.load(self.ctx, slot)?
                }
                EnvironmentField::Capture { local, .. } => match self.local_storage(local) {
                    Some(crate::engine::Storage::ErasedFunction { identity, .. }) => {
                        self.function_value(identity, None, Some(ty))?
                    }
                    _ => self.load_binding(local)?,
                },
            };
            values.push(self.fit(value, ty)?);
        }
        let order = (0..values.len() as u32).collect();
        Ok(self
            .mir
            .emit_value(AllocOp::ordered(self.ctx, record, values, order), self.ctx))
    }

    pub(crate) fn record_literal(
        &mut self,
        fields: &[(&str, &'s Expr)],
        expected: Option<TypeHandle>,
        kind: RecordKind,
    ) -> Result<Value> {
        let expected = expected.map(|ty| present_type(self.ctx, ty));
        let expected = if let Some(ty) =
            expected.filter(|ty| ty.deref(self.ctx).is::<perry_mir::ValueUnionType>())
        {
            perry_mir::VariantType::of(self.ctx, ty)
                .to_diag(self.ctx)?
                .case("object")
                .flatten()
        } else {
            expected
        };
        if kind == RecordKind::Object {
            if expected.is_some_and(|ty| ty.deref(self.ctx).is::<JsonType>()) {
                let object = self.intrinsic(Intrinsic::JsonObject, vec![]);
                for &(name, expr) in fields {
                    let value = self.expression_with(expr, expected)?;
                    self.json_put(object, name, value);
                }
                return Ok(object);
            }
            if let Some(ty) = expected
                && ty.deref(self.ctx).is::<perry_mir::VariantType>()
            {
                return self.variant_literal(ty, fields);
            }
            if let Some(ty) = expected
                && let Some((_, value, tuple)) =
                    crate::lower::shapes::dict_entry_types(self.ctx, ty)
            {
                return self.dict_literal(fields, value, tuple);
            }
        }
        let expected = expected
            .and_then(|ty| perry_mir::typed::<RecordType>(self.ctx, ty))
            .filter(|record| record.deref(self.ctx).kind() == kind);
        // A function the literal's own shape erases is stored where the expected shape holds
        // the field, as one of the identities the field joins.
        let holds = |ctx: &Context, record: Option<TypedHandle<RecordType>>, name: &str| {
            record.is_some_and(|record| record.deref(ctx).field(name).is_some())
        };
        let mut retained = Vec::with_capacity(fields.len());
        for &(name, value) in fields {
            if !self.erased_operand(value)? || holds(self.ctx, expected, name) {
                retained.push(name);
            }
        }
        if let Some(record) = expected {
            let def = record.deref(self.ctx);
            let missing: Vec<_> = def
                .fields()
                .to_diag(self.ctx)?
                .iter()
                .filter(|(name, ty)| {
                    !admits_undefined(self.ctx, *ty) && !retained.contains(&name.as_str())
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
                .all(|name| r.deref(self.ctx).field(name).is_some())
        });
        let mut values = Vec::with_capacity(retained.len());
        for &(name, expr) in fields {
            if self.erased_operand(expr)? && !holds(self.ctx, expected, name) {
                self.discard_function_operand(expr)?;
                continue;
            }
            let hint = expected
                .and_then(|r| r.deref(self.ctx).field(name))
                .map(|(_, ty)| ty);
            let value = self.expression_with(expr, hint)?;
            if let Some((_, previous)) = values.iter_mut().find(|(key, _)| *key == name) {
                *previous = value;
            } else {
                values.push((name, value));
            }
        }
        let record = match expected {
            Some(record) => record,
            None => self.shapes.mir_record(
                self.ctx,
                RecordKind::Object,
                values
                    .iter()
                    .map(|(name, v)| (name.to_string(), v.get_type(self.ctx)))
                    .collect(),
            )?,
        };
        // Each field's type with the value written to it, if any.
        let mut slots: Vec<(TypeHandle, Option<Value>)> =
            (record.deref(self.ctx).fields().to_diag(self.ctx)?)
                .iter()
                .map(|&(_, ty)| (ty, None))
                .collect();
        let mut order = Vec::with_capacity(values.len());
        for (name, value) in values {
            let (i, slot) = record
                .deref(self.ctx)
                .field(name)
                .and_then(|(i, _)| Some((i, slots.get_mut(i)?)))
                .ok_or_else(|| internal!("missing field {name}"))?;
            slot.1 = Some(
                self.fit(value, slot.0)
                    .map_err(|err| err.with_note(format!("in record field '{name}'")))?,
            );
            order.push(i as u32);
        }
        let slots = slots
            .into_iter()
            .map(|(ty, slot)| {
                slot.unwrap_or_else(|| {
                    self.mir
                        .emit_value(OmittedOp::with_type(self.ctx, ty), self.ctx)
                })
            })
            .collect();
        Ok(self
            .mir
            .emit_value(AllocOp::ordered(self.ctx, record, slots, order), self.ctx))
    }

    pub(crate) fn object_rest(
        &mut self,
        object: &'s Expr,
        excluded: &[String],
        computed: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let source = self.defined_operand(object)?;
        let target = expected
            .and_then(|ty| perry_mir::typed::<RecordType>(self.ctx, present_type(self.ctx, ty)));
        let json = JsonType::get(self.ctx).into();
        let source = self.fit(source, json)?;
        let result = self.intrinsic(Intrinsic::JsonObject, vec![]);
        let mut keys = Vec::with_capacity(excluded.len() + computed.len());
        keys.extend(excluded.iter().map(|name| self.mir.string(self.ctx, name)));
        for key in computed {
            keys.push(self.dynamic_operand(key)?);
        }
        self.copy_properties(result, source, &keys)?;
        match target {
            Some(target) => self.decode_json(result, target.into()),
            None => Ok(result),
        }
    }

    pub(in crate::lower) fn copy_record(
        &mut self,
        source: Value,
        record: TypedHandle<RecordType>,
        mut copy_field: impl FnMut(&mut Self, Value, TypeHandle) -> Result<Value>,
    ) -> Result<Option<Value>> {
        let Some(from) = perry_mir::typed::<RecordType>(self.ctx, source.get_type(self.ctx)) else {
            return Ok(None);
        };
        let plan = {
            let (src, dst) = (from.deref(self.ctx), record.deref(self.ctx));
            let projection = if src.is_tuple() || dst.is_tuple() {
                if src.kind() != dst.kind() {
                    return Ok(None);
                }
                perry_mir::Projection::Tuple
            } else {
                perry_mir::Projection::Boundary
            };
            projection.project(
                src.fields().to_diag(self.ctx)?,
                dst.fields().to_diag(self.ctx)?,
                from,
                |ty| absence(self.ctx, ty),
            )
        };
        let Some(plan) = plan else {
            return Ok(None);
        };
        let mut values = Vec::with_capacity(plan.len());
        for (i, slot) in plan.into_iter().enumerate() {
            let Some(slot) = slot else {
                let ty = record.deref(self.ctx).fields().to_diag(self.ctx)?[i].1;
                values.push(match absence(self.ctx, ty) {
                    Some(Absence::Null) => self.absent_literal(Absent::Null, Some(ty))?,
                    _ => self
                        .mir
                        .emit_value(OmittedOp::with_type(self.ctx, ty), self.ctx),
                });
                continue;
            };
            let (owner, position) = slot.source;
            let ty = slot.types.1;
            let name = owner.deref(self.ctx).fields().to_diag(self.ctx)?[position]
                .0
                .clone();
            let field = self.record_field(source, &name)?;
            let value = if admits_undefined(self.ctx, field.get_type(self.ctx))
                && admits_undefined(self.ctx, ty)
            {
                let present = FieldPresentOp::new(self.ctx, source, name).to_diag(self.ctx)?;
                let present = self.mir.emit_value(present, self.ctx);
                self.choose(
                    ty,
                    present,
                    |b| copy_field(b, field, ty),
                    |b| Ok(b.mir.emit_value(OmittedOp::with_type(b.ctx, ty), b.ctx)),
                )?
            } else {
                copy_field(self, field, ty)?
            };
            values.push(value);
        }
        Ok(Some(self.mir.emit_value(
            AllocOp::ordered(self.ctx, record, values, Vec::new()),
            self.ctx,
        )))
    }
}
