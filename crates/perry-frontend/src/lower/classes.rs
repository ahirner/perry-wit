//! User-defined class construction, field initialization, methods, accessors, and inheritance.
use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn function_environment(&mut self, ctx: &mut Context, class: Value) -> Value {
        self.emit_value(
            perry_mir::CallableEnvironmentOp::new(ctx, class, JsonType::get(ctx).into()),
            ctx,
        )
    }

    pub(super) fn json_get(&mut self, ctx: &mut Context, object: Value, name: &str) -> Value {
        let key = self.string(ctx, name);
        let resolve = self.boolean(ctx, false);
        self.intrinsic(ctx, Intrinsic::JsonPropertyRead, vec![object, key, resolve])
    }

    pub(super) fn json_put(&mut self, ctx: &mut Context, object: Value, name: &str, value: Value) {
        let key = self.string(ctx, name);
        self.intrinsic_void(ctx, Intrinsic::JsonSet, vec![object, key, value]);
    }

    pub(super) fn inherit_class(&mut self, ctx: &mut Context, class: Value, parent: Value) {
        let proto = self.json_get(ctx, class, "prototype");
        let base = self.json_get(ctx, parent, "prototype");
        self.intrinsic(ctx, Intrinsic::JsonSetPrototype, vec![proto, base]);
        self.intrinsic(ctx, Intrinsic::JsonSetPrototype, vec![class, parent]);
    }

    pub(super) fn class_object(
        &mut self,
        ctx: &mut Context,
        class: &'s crate::source::InstanceClass<'s>,
    ) -> Result<Value> {
        self.cached_json(ctx, format!("class_{}", class.declaration.id), |b, ctx| {
            let env = b.shared_class_environment(ctx, class.declaration.id)?;
            let parent = class
                .parent
                .map(|id| b.class_object(ctx, &b.shapes.specialization.bodies.classes[id]))
                .transpose()?;
            b.new_class(ctx, class, env, parent)
        })
    }

    /// The reflective class whose static member `expr` accesses, if the class escapes as a value.
    pub(super) fn reflective_class(
        &self,
        expr: &Expr,
    ) -> Option<&'s crate::source::InstanceClass<'s>> {
        let id = self.shapes.symbol(expr)?.class_id()?;
        self.shapes
            .specialization
            .bodies
            .classes
            .iter()
            .find(|class| class.reflective && class.declaration.id == id.0)
    }

    /// The class whose declared static field `expr` accesses, if the class is a value: its
    /// constructor object then holds the field. The class environment keeps what the compiler
    /// stores for itself, such as computed field keys.
    pub(super) fn value_class(&self, expr: &Expr) -> Option<&'s crate::source::InstanceClass<'s>> {
        self.shapes
            .specialization
            .instances
            .expressions()
            .static_field(expr)?;
        self.reflective_class(expr)
    }

    pub(super) fn invoke_static_callee(
        &mut self,
        ctx: &mut Context,
        target: crate::engine::solve::CallTarget,
        call: crate::source::SourceCall<'s>,
        args: crate::lower::calls::CallArguments<'s, '_>,
    ) -> Result<Option<Value>> {
        if matches!(
            target.callee(),
            Some(crate::engine::solve::FunctionTarget::Boxed(_))
        ) && let Some(class) = self.reflective_class(call.site)
            && let crate::source::Callee::Static { method, .. } = call.callee
        {
            let constructor = self.class_object(ctx, class)?;
            let key = self.string(ctx, method);
            let callable = self.dynamic_property(ctx, constructor, key, None)?;
            return target.invoke(self, ctx, Some(callable), Some(constructor), args);
        }
        target.invoke(self, ctx, None, None, args)
    }

    pub(super) fn class_new(
        &mut self,
        ctx: &mut Context,
        class: &'s crate::source::InstanceClass<'s>,
        args: &'s [Expr],
    ) -> Result<Value> {
        if class.reflective {
            let constructor = self.class_object(ctx, class)?;
            return self.invoke_constructor(ctx, constructor, None, Arguments::Plain(args));
        }
        self.invoke_arguments(
            ctx,
            self.signature(class.factory()?)?,
            std::iter::empty(),
            Arguments::Plain(args),
            None,
        )?
        .ok_or_else(|| internal!("class constructor has no result"))
    }

    pub(super) fn construct(
        &mut self,
        ctx: &mut Context,
        class: &'s crate::source::InstanceClass<'s>,
        arguments: Option<&[Value]>,
    ) -> Result<Value> {
        if class.reflective {
            return self.class_this(ctx);
        }
        let class_name = class.name.as_str();
        let rec_ty = self.shapes.resolved_binding(class.ty)?.carrier;
        let rec = TypedHandle::<RecordType>::from_handle(rec_ty, ctx)
            .map_err(|_| internal!("expected class record for {class_name}"))?;
        let fields: Vec<_> = crate::shapes::ClassShape::Instance(class)
            .fields()
            .zip(rec.deref(ctx).fields().to_diag(ctx)?)
            .map(|((field, _), (_, ty))| (field, *ty))
            .collect();
        let mut operands = Vec::with_capacity(fields.len());
        let mut order = Vec::new();
        for (index, &(field, ty)) in fields.iter().enumerate() {
            let value = if let Some(args) = arguments {
                let value = args
                    .get(index)
                    .ok_or_else(|| internal!("missing direct field argument"))?;
                if !hir_compat::private_field(field) {
                    order.push(index as u32);
                }
                self.fit(ctx, *value, ty)?
            } else {
                self.emit_value(OmittedOp::with_type(ctx, ty), ctx)
            };
            operands.push(value);
        }
        let instance = self.emit_value(AllocOp::ordered(ctx, rec, operands, order), ctx);
        if arguments.is_none() {
            self.frame.this_slot = Some(self.initialized_local(ctx, instance).slot);
        }
        Ok(instance)
    }

    pub(super) fn write_class_captures(
        &mut self,
        ctx: &mut Context,
        env: Value,
        captures: &'s [Expr],
    ) -> Result<()> {
        for (index, value) in captures.iter().enumerate() {
            let value = self.dynamic_operand(ctx, value)?;
            self.json_put(ctx, env, &index.to_string(), value);
        }
        Ok(())
    }

    pub(super) fn class_slot(
        &mut self,
        ctx: &mut Context,
        env: Value,
        name: &str,
        op: &'s Expr,
    ) -> Result<Value> {
        if let Expr::ClassEnvSet { value, .. } | Expr::StaticFieldSet { value, .. } = op {
            let value = self.dynamic_operand(ctx, value)?;
            self.json_put(ctx, env, name, value);
            Ok(value)
        } else {
            Ok(self.json_get(ctx, env, name))
        }
    }

    pub(super) fn shared_class_environment(&mut self, ctx: &mut Context, id: u32) -> Result<Value> {
        self.cached_json(ctx, format!("class_env_{id}"), |b, ctx| {
            Ok(b.intrinsic(ctx, Intrinsic::JsonObject, vec![]))
        })
    }

    pub(super) fn new_class(
        &mut self,
        ctx: &mut Context,
        class: &crate::source::InstanceClass<'s>,
        env: Value,
        parent: Option<Value>,
    ) -> Result<Value> {
        let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        for &(name, kind, arm) in &class.members {
            let key = self.string(ctx, name);
            self.class_member(ctx, object, key, env, (kind, arm), false)?;
        }
        let arm = class
            .boxed
            .ok_or_else(|| internal!("missing class constructor arm"))?;
        let constructor = self.new_function(ctx, arm, env, 2, Some(object))?;
        for &(name, arm) in &class.statics {
            let key = self.string(ctx, name);
            self.class_member(
                ctx,
                constructor,
                key,
                env,
                (crate::source::MemberKind::Method, arm),
                false,
            )?;
        }
        self.json_put(ctx, env, "class", constructor);
        if let Some(parent) = parent {
            self.inherit_class(ctx, constructor, parent);
        }
        Ok(constructor)
    }

    pub(super) fn class_member(
        &mut self,
        ctx: &mut Context,
        home: Value,
        key: Value,
        env: Value,
        (kind, arm): (crate::source::MemberKind, crate::engine::types::BoxedId),
        computed: bool,
    ) -> Result<()> {
        let func = self.new_function(ctx, arm, env, 0, None)?;
        use crate::source::MemberKind::*;
        if computed && self.shapes.specialization.reads_function_name {
            let prefix = match kind {
                Method => 0,
                Getter => 1,
                Setter => 2,
            };
            let prefix = self.i32(ctx, prefix);
            self.intrinsic_void(ctx, Intrinsic::JsonSetFunctionName, vec![func, key, prefix]);
        }
        let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        let (value, setter) = match kind {
            Method => (func, None),
            Getter => (func, Some(absent)),
            Setter => (absent, Some(func)),
        };
        self.define_member(ctx, home, key, value, setter, false);
        Ok(())
    }

    pub(super) fn initialize_class_fields(
        &mut self,
        ctx: &mut Context,
        instance: Value,
        class: &crate::source::InstanceClass<'s>,
    ) -> Result<()> {
        let record = perry_mir::typed::<RecordType>(ctx, instance.get_type(ctx));
        let previous = self.frame.owner;
        self.frame.owner = class
            .initializer
            .map_or(BodyOwner::Initializer, BodyOwner::Function);
        for field in &class.declaration.fields {
            if !field.origin.is_definition() {
                continue;
            }
            let Some(record) = record else {
                let key = match &field.key_expr {
                    Some(_) => {
                        let env = match self.frame.class_environment {
                            Some((owner, env)) if owner.0 == class.declaration.id => env,
                            _ => self.shared_class_environment(ctx, class.declaration.id)?,
                        };
                        self.json_get(ctx, env, &field.name)
                    }
                    None => self.string(ctx, &field.name),
                };
                let value = match &field.init {
                    Some(init) => self.dynamic_operand(ctx, init)?,
                    None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                };
                self.define_member(
                    ctx,
                    instance,
                    key,
                    value,
                    None,
                    !hir_compat::private_field(field),
                );
                continue;
            };
            let (index, ty) = record.deref(ctx).field(&field.name).ok_or_else(|| {
                internal!("missing declared field {} in class layout", field.name)
            })?;
            let assigned = match &field.init {
                Some(expr) => expressions::Assigned::Expression(expr),
                None => expressions::Assigned::Value(
                    self.emit_value(UndefinedOp::with_type(ctx, ty), ctx),
                ),
            };
            expressions::Member::Field(instance, &field.name, index, ty)
                .write(self, ctx, assigned)?;
        }
        self.frame.owner = previous;
        Ok(())
    }

    pub(super) fn class_this(&mut self, ctx: &mut Context) -> Result<Value> {
        let slot = self.frame.this_slot.ok_or_else(|| {
            Diagnostic::unsupported(
                "'this' is only supported inside class constructors, methods, and accessors",
            )
        })?;
        self.load(ctx, slot)
    }

    pub(super) fn is_proven_this_class(&self, ctx: &Context, class_name: &str) -> bool {
        self.frame
            .this_slot
            .and_then(|slot| self.slot_type(ctx, slot).ok())
            .and_then(|ty| self.shapes.class_of_type(ctx, ty))
            .map(|c| c.name())
            == Some(class_name)
    }
}
