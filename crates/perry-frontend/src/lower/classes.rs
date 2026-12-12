//! User-defined class construction, field initialization, methods, accessors, and inheritance.
use super::*;
use crate::engine::solve::Runtime;

/// What a class inherits from: a class that the program declares or a built-in constructor, or
/// the value of its `extends` clause with the prototype that [FunctionBuilder::heritage] gives.
#[derive(Clone, Copy)]
pub(super) enum Heritage {
    Class(Value),
    Value { parent: Value, prototype: Value },
}

pub(super) struct ComputedMember {
    pub(super) key: Value,
    pub(super) is_static: bool,
    pub(super) kind: crate::source::MemberKind,
    pub(super) arm: crate::engine::types::BoxedId,
}

/// How code reaches a private name of a dynamic value.
#[derive(Clone, Copy)]
enum PrivateAccess {
    Read,
    Write,
    BrandCheck,
}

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

    /// The heritage of a class whose `extends` clause is `parent`: a built-in constructor that a
    /// global binding names, or a value that `runtime.ts` checks as ClassDefinitionEvaluation
    /// does.
    pub(super) fn heritage(&mut self, ctx: &mut Context, parent: &'s Expr) -> Result<Heritage> {
        let builtin = crate::engine::boundary::global_parent(parent);
        let parent = self.dynamic_operand(ctx, parent)?;
        if builtin.is_some_and(|row| row.constructible) {
            return Ok(Heritage::Class(parent));
        }
        let constructor = self.intrinsic(ctx, Intrinsic::JsonIsConstructor, vec![parent]);
        let prototype = (self.runtime_call(ctx, Runtime::Heritage, &[parent, constructor])?)
            .ok_or_else(|| internal!("no `heritage` instance for a class's parent value"))?;
        Ok(Heritage::Value { parent, prototype })
    }

    /// Links `class` and its prototype to those of `heritage`. A `null` parent leaves the
    /// constructor inheriting from `Function.prototype`.
    pub(super) fn inherit(
        &mut self,
        ctx: &mut Context,
        class: Value,
        heritage: Heritage,
    ) -> Result<()> {
        let proto = self.json_get(ctx, class, "prototype");
        let (parent, base) = match heritage {
            Heritage::Class(parent) => (parent, self.json_get(ctx, parent, "prototype")),
            Heritage::Value { parent, prototype } => (parent, prototype),
        };
        self.intrinsic_void(ctx, Intrinsic::JsonLinkPrototype, vec![proto, base]);
        let Heritage::Value { .. } = heritage else {
            self.intrinsic_void(ctx, Intrinsic::JsonLinkPrototype, vec![class, parent]);
            return Ok(());
        };
        let null = self.is_null(ctx, parent)?;
        let link = self.new_block(ctx, "link");
        let linked = self.new_block(ctx, "linked");
        self.branch(ctx, null, linked, link);
        self.switch_to(link);
        self.intrinsic_void(ctx, Intrinsic::JsonLinkPrototype, vec![class, parent]);
        self.jump(ctx, linked);
        self.switch_to(linked);
        Ok(())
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
            b.new_class(ctx, class, env, parent.map(Heritage::Class))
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
            let callable = if hir_compat::is_static_block(method) {
                let env = self.shared_class_environment(ctx, class.declaration.id)?;
                self.static_block(ctx, class, method, env)?
            } else {
                let key = self.string(ctx, method);
                self.dynamic_property(ctx, constructor, key, None)?
            };
            return target.invoke(self, ctx, Some(callable), Some(constructor), args);
        }
        target.invoke(self, ctx, None, None, args)
    }

    pub(super) fn class_new(
        &mut self,
        ctx: &mut Context,
        class: &'s crate::source::InstanceClass<'s>,
        expr: &'s Expr,
    ) -> Result<Value> {
        let (args, captures) = crate::source::constructors::arguments(expr)?;
        if class.reflective {
            let constructor = self.class_object(ctx, class)?;
            return self.invoke_constructor(ctx, constructor, None, Arguments::Plain(args));
        }
        let signature = self.signature(class.factory()?)?;
        let mut values = self.bind_arguments(
            ctx,
            signature,
            0,
            std::iter::empty(),
            Arguments::Plain(args),
            None,
        )?;
        // A direct call supplies live captures after the source arguments, before
        // the optional class environment. Dynamic dispatch reads them from the callee.
        for (position, param) in signature.params.iter().enumerate() {
            if let program::Parameter::Capture(_, index) = param.origin {
                let capture = captures
                    .get(index as usize)
                    .ok_or_else(|| internal!("missing constructor capture {index}"))?;
                let value = self.expression_with(ctx, capture, Some(param.binding.carrier))?;
                values.insert(position, self.fixed_value(ctx, param, value)?);
            }
        }
        self.emit_signature_call(ctx, signature, values, None)?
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
                if !hir_compat::hidden_field(field) {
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

    /// A class environment operation, or the receiver of a private field read: `None` for an
    /// operation without a value.
    /// Tests whether the dynamic `value` holds the private name `field` of the class `class`,
    /// which an object holds as an own member, as `access` reaches it: a brand check is the test,
    /// and a read or a write throws without the name. A primitive holds none and throws.
    fn private_member(
        &mut self,
        ctx: &mut Context,
        value: Value,
        (class, field): (perry_hir::ir::ClassId, &str),
        access: PrivateAccess,
    ) -> Result<Value> {
        // Each message is a text, or a text and a suffix that show `value` between them.
        let searched = format!("Cannot use 'in' operator to search for '{field}' in ");
        let (missing, nullish) = match access {
            PrivateAccess::Read => (
                format!(
                    "Cannot read private member {field} from an object whose class did not declare it"
                ),
                (
                    "Cannot read properties of ".to_owned(),
                    Some(format!(" (reading '{field}')")),
                ),
            ),
            PrivateAccess::Write => (
                format!(
                    "Cannot write private member {field} to an object whose class did not declare it"
                ),
                (
                    "Cannot set properties of ".to_owned(),
                    Some(format!(" (setting '{field}')")),
                ),
            ),
            PrivateAccess::BrandCheck => (String::new(), (searched.clone(), Some(String::new()))),
        };
        let primitive_message = match access {
            PrivateAccess::BrandCheck => (searched, Some(String::new())),
            _ => (missing.clone(), None),
        };
        let is_nullish = self.is_nullish(ctx, value)?;
        let present = self.not(ctx, is_nullish);
        let absent = self.enter_case(ctx, present);
        let kind = self.intrinsic(ctx, Intrinsic::JsonTypeOf, vec![value]);
        let function = self.string(ctx, "function");
        let callable = self.compare(ctx, CompareKind::Eq, kind, function);
        let not_callable = self.not(ctx, callable);
        let object = self.enter_case(ctx, not_callable);
        let typed_object = self.string(ctx, "object");
        let typed_object = self.compare(ctx, CompareKind::Eq, kind, typed_object);
        let primitive = self.enter_case(ctx, typed_object);
        self.jump(ctx, object);
        for (block, (text, suffix)) in [(primitive, primitive_message), (absent, nullish)] {
            self.switch_to(block);
            let mut message = self.string(ctx, &text);
            if let Some(suffix) = suffix {
                let shown = self.intrinsic(ctx, Intrinsic::JsonDisplay, vec![value]);
                message = self.emit_value(ConcatOp::new(ctx, message, shown), ctx);
                let suffix = self.string(ctx, &suffix);
                message = self.emit_value(ConcatOp::new(ctx, message, suffix), ctx);
            }
            self.raise_message(ctx, ErrorKind::TypeError, message);
        }
        self.switch_to(object);
        let key = perry_hir::private_names::private_value_key(class, field);
        let key = self.string(ctx, &key);
        let own = self.boolean(ctx, false);
        let held = self.intrinsic(ctx, Intrinsic::JsonHasProperty, vec![value, key, own]);
        if !matches!(access, PrivateAccess::BrandCheck) {
            let missing_name = self.not(ctx, held);
            let next = self.enter_case(ctx, missing_name);
            self.raise_error(ctx, ErrorKind::TypeError, &missing);
            self.switch_to(next);
        }
        Ok(held)
    }

    /// The receiver `object` of an assignment, with the private name the write reaches on it
    /// when it is dynamic, which [Self::private_write] tests.
    pub(super) fn assigned_receiver(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
    ) -> Result<(Value, Option<(perry_hir::ir::ClassId, &'s str)>)> {
        match object {
            Expr::PrivateGuard {
                kind: 0,
                object,
                class_id,
                field_name,
                ..
            } => {
                let value = self.defined_operand(ctx, object)?;
                let dynamic = kind(ctx, value)? == Kind::Json;
                Ok((value, dynamic.then_some((*class_id, field_name.as_str()))))
            }
            _ => Ok((self.defined_operand(ctx, object)?, None)),
        }
    }

    /// Throws as a write of the private name `private` does when `receiver` does not hold it.
    /// PrivateSet runs after the assigned value is computed.
    pub(super) fn private_write(
        &mut self,
        ctx: &mut Context,
        receiver: Value,
        private: Option<(perry_hir::ir::ClassId, &str)>,
    ) -> Result<()> {
        if let Some(name) = private {
            self.private_member(ctx, receiver, name, PrivateAccess::Write)?;
        }
        Ok(())
    }

    pub(super) fn class_expression(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Option<Value>> {
        Ok(Some(match expr {
            Expr::PrivateGuard {
                kind: 0,
                object,
                class_id,
                field_name,
                ..
            } => {
                let value = self.expression_with(ctx, object, expected)?;
                // A dynamic value of another class does not hold the field.
                if kind(ctx, value)? == Kind::Json {
                    let name = (*class_id, field_name.as_str());
                    self.private_member(ctx, value, name, PrivateAccess::Read)?;
                }
                value
            }
            Expr::PrivateBrandCheck {
                object,
                class_id,
                field_name,
                ..
            } => {
                let value = self.dynamic_operand(ctx, object)?;
                let name = (*class_id, field_name.as_str());
                self.private_member(ctx, value, name, PrivateAccess::BrandCheck)?
            }
            Expr::RegisterClassCaptures { captures, .. } => {
                let id = self
                    .shapes
                    .symbol(expr)
                    .and_then(|s| s.class_id())
                    .ok_or_else(|| internal!("missing class for capture registration"))?;
                let env = self.shared_class_environment(ctx, id.0)?;
                self.write_class_captures(ctx, env, captures)?;
                return Ok(None);
            }
            Expr::RefreshClassExprCaptures {
                class_value,
                captures,
                ..
            } => {
                let class = self.dynamic_operand(ctx, class_value)?;
                let present = self.truthy(ctx, class)?;
                let done = self.enter_case(ctx, present);
                let env = self.function_environment(ctx, class);
                self.write_class_captures(ctx, env, captures)?;
                self.jump(ctx, done);
                self.switch_to(done);
                return Ok(None);
            }
            Expr::ClassCaptureValue {
                fallback: Some(value),
                ..
            } => self.expression(ctx, value)?,
            // A static initializer reads a variable of the defining function from the class
            // environment.
            Expr::ClassCaptureValue {
                fallback: None,
                index,
                ..
            }
            | Expr::ClassEnvGet { index, .. }
            | Expr::ClassEnvSet { index, .. } => {
                let env = self.frame.class_env()?;
                self.class_slot(ctx, env, &index.to_string(), expr)?
            }
            _ => bail_internal!("not a class environment operation"),
        }))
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
        heritage: Option<Heritage>,
    ) -> Result<Value> {
        let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        for &(name, kind, arm) in &class.members {
            let key = self.string(ctx, name);
            self.class_member(ctx, object, key, env, (kind, arm), false)?;
        }
        for &name in &class.present_methods {
            self.present_method(ctx, object, name);
        }
        let arm = class
            .boxed
            .ok_or_else(|| internal!("missing class constructor arm"))?;
        let constructor = self.new_function(ctx, arm, env, 2, Some(object))?;
        let statics = class
            .statics
            .iter()
            .filter(|(name, _)| !hir_compat::is_static_block(name));
        for &(name, arm) in statics {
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
        for &name in &class.present_statics {
            self.present_method(ctx, constructor, name);
        }
        self.json_put(ctx, env, "class", constructor);
        if let Some(heritage) = heritage {
            self.inherit(ctx, constructor, heritage)?;
        }
        Ok(constructor)
    }

    /// Runs the static initializers of `class`, which an evaluation of its definition made as
    /// `constructor` with the environment `env`.
    pub(super) fn initialize_statics(
        &mut self,
        ctx: &mut Context,
        class: &crate::source::InstanceClass<'s>,
        constructor: Value,
        env: Value,
        statics: hir_compat::FreshStatics<'s>,
    ) -> Result<()> {
        for init in statics.initializers() {
            match init.ok_or_else(|| internal!("missing static initializer"))? {
                hir_compat::StaticInit::Field(key, value) => {
                    let key = match key {
                        Ok(name) => self.string(ctx, name),
                        Err(slot) => self.json_get(ctx, env, slot),
                    };
                    let value = self.dynamic_operand(ctx, value)?;
                    self.define_member(ctx, constructor, key, value, None, ENUMERABLE);
                }
                hir_compat::StaticInit::Block(name) => {
                    let block = self.static_block(ctx, class, &name, env)?;
                    let packed = self.packed_values(ctx, &[])?;
                    self.dispatch_packed(ctx, block, Some(constructor), packed, false)?;
                }
            }
        }
        Ok(())
    }

    /// The function of the static block `name` of `class` with the environment `env`.
    pub(super) fn static_block(
        &mut self,
        ctx: &mut Context,
        class: &crate::source::InstanceClass<'s>,
        name: &str,
        env: Value,
    ) -> Result<Value> {
        let &(_, arm) = (class.statics.iter())
            .find(|(method, _)| *method == name)
            .ok_or_else(|| internal!("missing static block {name}"))?;
        self.new_function(ctx, arm, env, 0, None)
    }

    /// Defines the method `name` of `home` without its value, which no code reads.
    fn present_method(&mut self, ctx: &mut Context, home: Value, name: &str) {
        let key = self.string(ctx, name);
        let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        self.define_member(ctx, home, key, absent, None, 0);
    }

    pub(super) fn computed_member(
        &mut self,
        ctx: &mut Context,
        class: Value,
        env: Value,
        member: ComputedMember,
    ) -> Result<()> {
        let home = if member.is_static {
            class
        } else {
            self.json_get(ctx, class, "prototype")
        };
        self.class_member(ctx, home, member.key, env, (member.kind, member.arm), true)
    }

    fn class_member(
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
        if computed && self.shapes.specialization.flags.reads_function_name {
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
        self.define_member(ctx, home, key, value, setter, 0);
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
            // The constructor writes a variable that HIR stores on each instance, which a dynamic
            // instance holds as a hidden member.
            let capture = matches!(field.origin, perry_hir::ir::ClassFieldOrigin::Capture);
            if !field.origin.is_definition() && !(capture && record.is_none()) {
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
                let flags = if hir_compat::hidden_field(field) {
                    perry_mir::property_flags::PRIVATE
                } else {
                    ENUMERABLE
                };
                self.define_member(ctx, instance, key, value, None, flags);
                continue;
            };
            // A field holding a function without captures has no storage; its initializer runs
            // for its effects, as a write of such a function does.
            if !(class.fields.iter()).any(|(planned, _)| std::ptr::eq(*planned, field)) {
                if let Some(init) = &field.init {
                    self.discard_function_operand(ctx, init)?;
                }
                continue;
            }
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
