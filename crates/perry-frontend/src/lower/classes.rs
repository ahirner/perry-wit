//! User-defined class construction, field initialization, methods, accessors, and inheritance.
use super::*;
use crate::engine::solve::Runtime;
use crate::source::{ClassHome, MemberKind, NamedMember};
use perry_mir::{
    PrivateAccess,
    property_flags::{PRIVATE, READ_ONLY},
};

/// What a class inherits from: a class that the program declares or a built-in constructor, or
/// the value of its `extends` clause with the prototype that [FunctionBuilder::heritage] gives.
#[derive(Clone, Copy)]
pub(super) enum Heritage {
    Class(Value),
    Value { parent: Value, prototype: Value },
}

pub(super) enum StaticField<'s> {
    Class(
        &'s crate::source::InstanceClass<'s>,
        Option<&'s perry_hir::ir::ClassField>,
    ),
    Local(LocalId),
}

pub(super) struct ComputedMember {
    pub(super) key: Value,
    pub(super) is_static: bool,
    pub(super) kind: crate::source::MemberKind,
    pub(super) arm: crate::engine::types::BoxedId,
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
        self.intrinsic_void(ctx, VoidIntrinsic::JsonSet, vec![object, key, value]);
    }

    /// The heritage of a class whose `extends` clause is `parent`: a built-in constructor that a
    /// global binding names, or a value that `runtime.ts` checks as ClassDefinitionEvaluation
    /// does.
    pub(super) fn heritage(&mut self, ctx: &mut Context, parent: &'s Expr) -> Result<Heritage> {
        let parent = self.dynamic_operand(ctx, parent)?;
        let Some(target) = self.runtime_target(Runtime::Heritage) else {
            return Ok(Heritage::Class(parent));
        };
        let constructor = self.intrinsic(ctx, Intrinsic::JsonIsConstructor, vec![parent]);
        let prototype = self
            .call_instance(ctx, target, &[parent, constructor])?
            .ok_or_else(|| internal!("heritage returned no prototype"))?;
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
        self.intrinsic_void(ctx, VoidIntrinsic::JsonLinkPrototype, vec![proto, base]);
        let Heritage::Value { .. } = heritage else {
            self.intrinsic_void(ctx, VoidIntrinsic::JsonLinkPrototype, vec![class, parent]);
            return Ok(());
        };
        let null = self.absence_match(ctx, parent, Absence::Null)?;
        let link = self.new_block(ctx, "link");
        let linked = self.new_block(ctx, "linked");
        self.branch(ctx, null, linked, link);
        self.switch_to(link);
        self.intrinsic_void(ctx, VoidIntrinsic::JsonLinkPrototype, vec![class, parent]);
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

    pub(super) fn static_field(&self, expr: &Expr) -> Option<StaticField<'s>> {
        let plans = &self.shapes.specialization.instances;
        let (local, definition) = plans.expressions().static_field(expr)?;
        Some(match self.shapes.symbol(expr).and_then(|s| s.reflective) {
            Some(class) => StaticField::Class(class, definition),
            None => StaticField::Local(plans.locals.rows[local].id),
        })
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
            Some(crate::engine::solve::FunctionTarget::Boxed)
        ) && let Some(class) = self.shapes.symbol(call.site).and_then(|s| s.reflective)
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
        if class.mode.reflective() {
            let constructor = self.class_object(ctx, class)?;
            return self.invoke_constructor(ctx, constructor, Arguments::Plain(args), None);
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
                let value = match self.capture_cell(ctx, capture)? {
                    Some(cell) => cell,
                    None => self.expression_with(ctx, capture, Some(param.binding.carrier))?,
                };
                values.insert(position, self.fit(ctx, value, param.binding.carrier)?);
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
        if class.mode.reflective() {
            return self.class_this(ctx);
        }
        let class_name = class.name.as_str();
        let instance =
            (class.instance).ok_or_else(|| internal!("missing instance of {class_name}"))?;
        let rec_ty = self.shapes.resolved_binding(instance)?.carrier;
        let rec = TypedHandle::<RecordType>::from_handle(rec_ty, ctx)
            .map_err(|_| internal!("expected class record for {class_name}"))?;
        let fields: Vec<_> = (class.fields.iter())
            .zip(rec.deref(ctx).fields().to_diag(ctx)?)
            .map(|(&(field, _), (_, ty))| (field, *ty))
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
            self.frame.this = This::Bound(instance);
        }
        Ok(instance)
    }

    fn environment_of(&mut self, ctx: &mut Context, id: u32) -> Result<Value> {
        match self.frame.class_environment {
            Some((owner, env)) if owner.0 == id => Ok(env),
            _ => self.shared_class_environment(ctx, id),
        }
    }

    /// The class environment is a symbol registry scoped to one evaluation of a class.
    pub(super) fn private_symbol(
        &mut self,
        ctx: &mut Context,
        name: hir_compat::PrivateName<'_>,
    ) -> Result<Value> {
        let env = self.environment_of(ctx, name.owner.0)?;
        Ok(self.private_key(ctx, env, &name.key()))
    }

    fn private_key(&mut self, ctx: &mut Context, env: Value, name: &str) -> Value {
        let name = self.string(ctx, name);
        let registered = self.boolean(ctx, false);
        self.intrinsic(ctx, Intrinsic::SymbolIntern, vec![env, name, registered])
    }

    pub(super) fn private_member(
        &mut self,
        ctx: &mut Context,
        value: Value,
        key: Value,
        name: hir_compat::PrivateName<'_>,
        access: PrivateAccess,
    ) -> Value {
        let text = self.string(ctx, name.text);
        let mode = self.i32(ctx, access as u64);
        let held = self.intrinsic(ctx, Intrinsic::JsonHasPrivate, vec![value, key, text, mode]);
        self.require_private(ctx, held, name, access);
        held
    }

    pub(super) fn require_private(
        &mut self,
        ctx: &mut Context,
        held: Value,
        name: hir_compat::PrivateName<'_>,
        access: PrivateAccess,
    ) {
        use PrivateAccess::*;
        let (verb, preposition) = match access {
            BrandCheck => return,
            Read => ("read", "from"),
            Write => ("write", "to"),
        };
        let missing = self.not(ctx, held);
        let message = format!(
            "Cannot {verb} private member {} {preposition} an object whose class did not declare it",
            name.text
        );
        self.raise_if(ctx, missing, ErrorKind::TypeError, &message);
        if name.setter_only() && access == Read {
            self.raise_error(
                ctx,
                ErrorKind::TypeError,
                &format!("'{}' was defined without a getter", name.text),
            );
        }
    }

    pub(super) fn class_expression(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
    ) -> Result<Option<Value>> {
        Ok(Some(match expr {
            Expr::PrivateGuard { object, .. } => self.dynamic_operand(ctx, object)?,
            expr if let Some((name, object)) = hir_compat::PrivateName::of(expr) => {
                let value = self.dynamic_operand(ctx, object)?;
                let key = self.private_symbol(ctx, name)?;
                self.private_member(ctx, value, key, name, PrivateAccess::BrandCheck)
            }
            Expr::RegisterClassCaptures { captures, .. } => {
                let id = self
                    .shapes
                    .symbol(expr)
                    .and_then(|s| s.class_id())
                    .ok_or_else(|| internal!("missing class for capture registration"))?;
                let env = self.shared_class_environment(ctx, id.0)?;
                self.refresh_class_captures(ctx, env, captures, |b, id| {
                    b.frame.next_iteration.contains(&id)
                })?;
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
                // The class can be the one of an earlier iteration.
                self.refresh_class_captures(ctx, env, captures, |b, id| {
                    let locals = &b.shapes.specialization.instances.locals;
                    matches!(
                        locals.binding(id),
                        Some(hir_compat::Binding::PerIteration { .. })
                    )
                })?;
                self.jump(ctx, done);
                self.switch_to(done);
                return Ok(None);
            }
            Expr::ClassCaptureValue {
                fallback: Some(value),
                ..
            } => match self.capture_cell(ctx, value)? {
                Some(cell) => cell,
                None => self.expression(ctx, value)?,
            },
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

    fn capture_cell(&mut self, ctx: &mut Context, expr: &Expr) -> Result<Option<Value>> {
        let Expr::LocalGet(id) = expr else {
            return Ok(None);
        };
        let locals = &self.shapes.specialization.instances.locals;
        if locals.checked_class_capture(*id).is_some() {
            if matches!(locals.binding(*id), Some(hir_compat::Binding::ClassCell(_))) {
                return self.load_binding(ctx, *id).map(Some);
            }
            let slot = self.local(ctx, *id)?;
            return self.load(ctx, slot).map(Some);
        }
        Ok(None)
    }

    fn class_capture(&mut self, ctx: &mut Context, value: &'s Expr) -> Result<Value> {
        match self.capture_cell(ctx, value)? {
            Some(cell) => self.box_json(ctx, cell),
            None => self.dynamic_operand(ctx, value),
        }
    }

    pub(super) fn write_class_captures(
        &mut self,
        ctx: &mut Context,
        env: Value,
        captures: &'s [Expr],
    ) -> Result<()> {
        for (index, value) in captures.iter().enumerate() {
            let value = self.class_capture(ctx, value)?;
            self.json_put(ctx, env, &index.to_string(), value);
        }
        Ok(())
    }

    /// HIR registers all captures again after the declaration of each one and after each write.
    fn refresh_class_captures(
        &mut self,
        ctx: &mut Context,
        env: Value,
        captures: &'s [Expr],
        stale: impl Fn(&Self, LocalId) -> bool,
    ) -> Result<()> {
        for (index, value) in captures.iter().enumerate() {
            if let Expr::LocalGet(id) = value
                && (self.shapes.bindings.get(*id).is_none() || stale(self, *id))
            {
                continue;
            }
            let value = self.class_capture(ctx, value)?;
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
            let value = if matches!(op, Expr::ClassEnvSet { publish: true, .. }) {
                self.class_capture(ctx, value)?
            } else {
                self.dynamic_operand(ctx, value)?
            };
            let value = if matches!(op, Expr::StaticFieldSet { .. }) {
                self.property_key(ctx, value)?
            } else {
                value
            };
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
        let arm = class
            .mode
            .arm()
            .ok_or_else(|| internal!("missing class constructor arm"))?;
        let constructor = self.new_function(ctx, arm, env, 2, Some(object))?;
        for &(member, arm) in &class.members {
            if hir_compat::is_static_block(member.name) {
                continue;
            }
            let function = match arm {
                Some(arm) => self.new_function(ctx, arm, env, 0, None)?,
                None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
            };
            let home = match member.home {
                ClassHome::Prototype if member.private() => {
                    self.json_put(ctx, env, &member.environment_slot(), function);
                    continue;
                }
                ClassHome::Prototype => object,
                ClassHome::Constructor => constructor,
            };
            self.named_member(ctx, home, env, member, function);
        }
        self.json_put(ctx, env, "class", constructor);
        if let Some(heritage) = heritage {
            self.inherit(ctx, constructor, heritage)?;
        }
        Ok(constructor)
    }

    fn named_member(
        &mut self,
        ctx: &mut Context,
        home: Value,
        env: Value,
        member: NamedMember,
        func: Value,
    ) {
        let (key, flags) = if member.private() {
            let flags = match member.kind {
                MemberKind::Method => PRIVATE | READ_ONLY,
                MemberKind::Getter | MemberKind::Setter => PRIVATE,
            };
            (self.private_key(ctx, env, member.name), flags)
        } else {
            (self.string(ctx, member.name), 0)
        };
        self.install_member(ctx, home, key, member.kind, func, flags);
    }

    pub(super) fn define_field(
        &mut self,
        ctx: &mut Context,
        class: &crate::source::InstanceClass<'s>,
        instance: Value,
        field: hir_compat::FieldKey<'_>,
        value: Value,
    ) -> Result<()> {
        use hir_compat::FieldKey::*;
        let key = match field {
            Public(name) | Capture(name) => self.string(ctx, name),
            Computed(slot) => {
                let env = self.environment_of(ctx, class.declaration.id)?;
                self.json_get(ctx, env, slot)
            }
            Private(name) => {
                let env = self.environment_of(ctx, class.declaration.id)?;
                self.private_key(ctx, env, name)
            }
        };
        let flags = if field.hidden() { PRIVATE } else { ENUMERABLE };
        self.define_member(ctx, instance, key, value, None, flags);
        Ok(())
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
                    let value = self.dynamic_operand(ctx, value)?;
                    self.define_field(ctx, class, constructor, key, value)?;
                }
                hir_compat::StaticInit::Block(name) => {
                    let block = self.static_block(ctx, class, &name, env)?;
                    let packed = self.packed_values(ctx, &[])?;
                    self.dispatch_packed(ctx, block, packed, Invocation::Call(Some(constructor)))?;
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
        let arm = class
            .members
            .iter()
            .find(|(member, _)| member.home == ClassHome::Constructor && member.name == name)
            .and_then(|&(_, arm)| arm)
            .ok_or_else(|| internal!("missing static block {name}"))?;
        self.new_function(ctx, arm, env, 0, None)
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
        let func = self.new_function(ctx, member.arm, env, 0, None)?;
        if self.shapes.specialization.flags.reads_function_name {
            let prefix = match member.kind {
                MemberKind::Method => 0,
                MemberKind::Getter => 1,
                MemberKind::Setter => 2,
            };
            let prefix = self.i32(ctx, prefix);
            self.intrinsic_void(
                ctx,
                VoidIntrinsic::JsonSetFunctionName,
                vec![func, member.key, prefix],
            );
        }
        self.install_member(ctx, home, member.key, member.kind, func, 0);
        Ok(())
    }

    fn install_member(
        &mut self,
        ctx: &mut Context,
        home: Value,
        key: Value,
        kind: MemberKind,
        func: Value,
        flags: u32,
    ) {
        use MemberKind::*;
        let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        let (value, setter) = match kind {
            Method => (func, None),
            Getter => (func, Some(absent)),
            Setter => (absent, Some(func)),
        };
        self.define_member(ctx, home, key, value, setter, flags);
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
        if record.is_none() {
            for &(member, _) in &class.members {
                if member.private() && member.home == ClassHome::Prototype {
                    let env = self.environment_of(ctx, class.declaration.id)?;
                    let function = self.json_get(ctx, env, &member.environment_slot());
                    self.named_member(ctx, instance, env, member, function);
                }
            }
        }
        for field in &class.declaration.fields {
            // The constructor writes a variable that HIR stores on each instance, which a dynamic
            // instance holds as a hidden member.
            let capture = matches!(field.origin, perry_hir::ir::ClassFieldOrigin::Capture);
            if !field.origin.is_definition() && !(capture && record.is_none()) {
                continue;
            }
            let Some(record) = record else {
                let value = match &field.init {
                    Some(init) => self.dynamic_operand(ctx, init)?,
                    None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                };
                self.define_field(ctx, class, instance, hir_compat::FieldKey::of(field), value)?;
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
            let (_, ty) = record.deref(ctx).field(&field.name).ok_or_else(|| {
                internal!("missing declared field {} in class layout", field.name)
            })?;
            let assigned = match &field.init {
                Some(expr) => self.expression_with(ctx, expr, Some(ty))?,
                None => self.emit_value(UndefinedOp::with_type(ctx, ty), ctx),
            };
            expressions::Member::definition(field, ty).write(self, ctx, instance, assigned)?;
        }
        self.frame.owner = previous;
        Ok(())
    }

    pub(super) fn class_this(&mut self, ctx: &mut Context) -> Result<Value> {
        match self.frame.this {
            This::Bound(value) => Ok(value),
            This::Derived { slot, .. } => {
                let value = self.load(ctx, slot)?;
                let missing = self.absence_match(ctx, value, Absence::Undefined)?;
                let message = hir_compat::THIS_BEFORE_SUPER;
                self.raise_if(ctx, missing, ErrorKind::ReferenceError, message);
                Ok(value)
            }
            This::Unbound => self.absent_literal(ctx, Absent::Undefined, None),
        }
    }

    pub(super) fn is_proven_this_class(&self, ctx: &Context, class_name: &str) -> bool {
        matches!(self.frame.this,This::Bound(value) if self.shapes.class_of_type(ctx,value.get_type(ctx)).is_some_and(|class|class.name==class_name))
    }
}

impl NamedMember<'_> {
    fn environment_slot(self) -> String {
        format!("{:?}{}", self.kind, self.name)
    }
}
