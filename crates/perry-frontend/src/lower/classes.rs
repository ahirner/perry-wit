//! User-defined class construction, field initialization, methods, accessors, and inheritance.
use super::*;
use crate::engine::Observation;
use crate::source::{ClassHome, MemberKind, NamedMember};
use perry_input::services::Runtime;
use perry_mir::{
    PrivateAccess,
    property_flags::{PRIVATE, READ_ONLY},
};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn function_environment(&mut self, class: Value) -> Value {
        self.mir.emit_value(
            perry_mir::CallableEnvironmentOp::new(self.ctx, class, JsonType::get(self.ctx).into()),
            self.ctx,
        )
    }

    pub(super) fn json_get(&mut self, object: Value, name: &str) -> Value {
        let key = self.mir.string(self.ctx, name);
        let resolve = self.mir.boolean(self.ctx, false);
        self.intrinsic(Intrinsic::JsonPropertyRead, vec![object, key, resolve])
    }

    pub(super) fn json_put(&mut self, object: Value, name: &str, value: Value) {
        let key = self.mir.string(self.ctx, name);
        self.intrinsic_void(VoidIntrinsic::JsonSet, vec![object, key, value]);
    }

    /// The heritage of a class whose `extends` clause is `parent`: a built-in constructor that a
    /// global binding names, or a value that `runtime.ts` checks as ClassDefinitionEvaluation
    /// does.
    pub(super) fn heritage(&mut self, parent: &'s Expr) -> Result<Heritage> {
        let parent = self.dynamic_operand(parent)?;
        let Some(target) = self.runtime_target(Runtime::Heritage) else {
            return Ok(Heritage::Class(parent));
        };
        let constructor = self.intrinsic(Intrinsic::JsonIsConstructor, vec![parent]);
        let prototype = self
            .call_instance(target, &[parent, constructor])?
            .ok_or_else(|| internal!("heritage returned no prototype"))?;
        Ok(Heritage::Value { parent, prototype })
    }

    /// Links `class` and its prototype to those of `heritage`. A `null` parent leaves the
    /// constructor inheriting from `Function.prototype`.
    pub(super) fn inherit(&mut self, class: Value, heritage: Heritage) -> Result<()> {
        let proto = self.json_get(class, "prototype");
        let (parent, base) = match heritage {
            Heritage::Class(parent) => (parent, self.json_get(parent, "prototype")),
            Heritage::Value { parent, prototype } => (parent, prototype),
        };
        self.intrinsic_void(VoidIntrinsic::JsonLinkPrototype, vec![proto, base]);
        let Heritage::Value { .. } = heritage else {
            self.intrinsic_void(VoidIntrinsic::JsonLinkPrototype, vec![class, parent]);
            return Ok(());
        };
        let null = self.absence_match(parent, Absence::Null)?;
        let link = self.mir.new_block(self.ctx, "link");
        let linked = self.mir.new_block(self.ctx, "linked");
        self.mir.branch(self.ctx, null, linked, link);
        self.mir.switch_to(link);
        self.intrinsic_void(VoidIntrinsic::JsonLinkPrototype, vec![class, parent]);
        self.mir.jump(self.ctx, linked);
        self.mir.switch_to(linked);
        Ok(())
    }

    pub(super) fn class_object(
        &mut self,
        class: &'s crate::engine::program::InstanceClass<'s>,
    ) -> Result<Value> {
        self.cached_json(format!("class_{}", class.declaration.id), |b| {
            let env = b.shared_class_environment(class.declaration.id)?;
            let parent = class
                .parent
                .map(|id| b.class_object(&b.definitions.plan.bodies.classes[id]))
                .transpose()?;
            b.new_class(class, env, parent.map(Heritage::Class))
        })
    }

    pub(super) fn static_field(&self, expr: &Expr) -> Option<StaticField<'s>> {
        let plans = &self.definitions.plan.instances;
        let (local, definition) = plans.expressions().static_field(expr)?;
        Some(match self.shapes.symbol(expr).and_then(|s| s.reflective) {
            Some(id) => StaticField::Class(&self.definitions.plan.bodies.classes[id], definition),
            None => StaticField::Local(plans.locals[local].id),
        })
    }

    pub(super) fn invoke_static_callee(
        &mut self,
        target: crate::engine::decisions::CallTarget,
        call: crate::source::SourceCall<'s>,
        args: crate::lower::signature::CallArguments<'s, '_>,
    ) -> Result<Option<Value>> {
        if matches!(
            target.callee(),
            Some(crate::engine::decisions::FunctionTarget::Boxed)
        ) && let Some(id) = self.shapes.symbol(call.site).and_then(|s| s.reflective)
            && let crate::source::Callee::Static { method, .. } = call.callee
        {
            let class = &self.definitions.plan.bodies.classes[id];
            let constructor = self.class_object(class)?;
            let callable = if hir_compat::is_static_block(method) {
                let env = self.shared_class_environment(class.declaration.id)?;
                self.static_block(class, method, env)?
            } else {
                self.named_property(constructor, method)?
            };
            return self.invoke(target, Some(callable), Some(constructor), args);
        }
        self.invoke(target, None, None, args)
    }

    pub(super) fn class_new(
        &mut self,
        class: &'s crate::engine::program::InstanceClass<'s>,
        expr: &'s Expr,
    ) -> Result<Value> {
        let (args, captures) = crate::source::constructors::arguments(expr)?;
        if class.mode.reflective() {
            let constructor = self.class_object(class)?;
            return self.invoke_constructor(constructor, Arguments::Plain(args), None);
        }
        let signature = self.signature(class.factory()?)?;
        let bound = self.bind_arguments(
            signature,
            0,
            std::iter::empty(),
            Arguments::Plain(args),
            None,
        )?;
        let mut bound = bound.into_iter();
        let mut values = Vec::with_capacity(signature.params.len());
        // A direct call supplies live captures after the source arguments, before
        // the optional class environment. Dynamic dispatch reads them from the callee.
        for param in &signature.params {
            if let signature::Parameter::Capture(_, index) = param.origin {
                let capture = captures
                    .get(index as usize)
                    .ok_or_else(|| internal!("missing constructor capture {index}"))?;
                let value = match self.capture_cell(capture)? {
                    Some(cell) => cell,
                    None => self.expression_with(capture, Some(param.binding.carrier))?,
                };
                values.push(self.fit(value, param.binding.carrier)?);
            } else {
                values.extend(bound.next());
            }
        }
        self.emit_signature_call(signature, values, None)?
            .ok_or_else(|| internal!("class constructor has no result"))
    }

    pub(super) fn construct(
        &mut self,
        class: &'s crate::engine::program::InstanceClass<'s>,
    ) -> Result<Value> {
        if class.mode.reflective() {
            return self.class_this();
        }
        let class_name = class.name.as_str();
        let instance =
            (class.instance).ok_or_else(|| internal!("missing instance of {class_name}"))?;
        let rec_ty = self.shapes.resolved_binding(instance)?.carrier;
        let rec = TypedHandle::<RecordType>::from_handle(rec_ty, self.ctx)
            .map_err(|_| internal!("expected class record for {class_name}"))?;
        let fields: Vec<_> = (class.fields.iter())
            .zip(rec.deref(self.ctx).fields().to_diag(self.ctx)?)
            .map(|(&(field, _), (_, ty))| (field, *ty))
            .collect();
        let mut operands = Vec::with_capacity(fields.len());
        let mut order = Vec::new();
        for (index, &(field, ty)) in fields.iter().enumerate() {
            let value = if class.direct_constructor {
                let assigned = hir_compat::assigned_value(class.declaration, index)
                    .ok_or_else(|| internal!("missing direct field value"))?;
                if !hir_compat::hidden_field(field) {
                    order.push(index as u32);
                }
                self.coerced_operand(assigned, ty)?
            } else {
                self.mir
                    .emit_value(OmittedOp::with_type(self.ctx, ty), self.ctx)
            };
            operands.push(value);
        }
        let instance = self
            .mir
            .emit_value(AllocOp::ordered(self.ctx, rec, operands, order), self.ctx);
        if !class.direct_constructor {
            self.frame.this = This::Bound(instance);
        }
        Ok(instance)
    }

    fn environment_of(&mut self, id: u32) -> Result<Value> {
        match self.frame.class_environment {
            Some((owner, env)) if owner.0 == id => Ok(env),
            _ => self.shared_class_environment(id),
        }
    }

    /// The class environment is a symbol registry scoped to one evaluation of a class.
    pub(super) fn private_symbol(&mut self, name: hir_compat::PrivateName<'_>) -> Result<Value> {
        let env = self.environment_of(name.owner.0)?;
        Ok(self.private_key(env, &name.key()))
    }

    fn private_key(&mut self, env: Value, name: &str) -> Value {
        let name = self.mir.string(self.ctx, name);
        let registered = self.mir.boolean(self.ctx, false);
        self.intrinsic(Intrinsic::SymbolIntern, vec![env, name, registered])
    }

    pub(super) fn private_member(
        &mut self,
        value: Value,
        key: Value,
        name: hir_compat::PrivateName<'_>,
        access: PrivateAccess,
    ) -> Value {
        let text = self.mir.string(self.ctx, name.text);
        let mode = self.mir.i32(self.ctx, access as u64);
        let held = self.intrinsic(Intrinsic::JsonHasPrivate, vec![value, key, text, mode]);
        self.require_private(held, name, access);
        held
    }

    pub(super) fn require_private(
        &mut self,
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
        let missing = self.not(held);
        let message = format!(
            "Cannot {verb} private member {} {preposition} an object whose class did not declare it",
            name.text
        );
        self.raise_if(missing, ErrorKind::TypeError, &message);
        if name.setter_only() && access == Read {
            self.raise_error(
                ErrorKind::TypeError,
                &format!("'{}' was defined without a getter", name.text),
            );
        }
    }

    pub(super) fn class_expression(&mut self, expr: &'s Expr) -> Result<Option<Value>> {
        Ok(Some(match expr {
            Expr::PrivateGuard { object, .. } => self.dynamic_operand(object)?,
            expr if let Some((name, object)) = hir_compat::PrivateName::of(expr) => {
                let value = self.dynamic_operand(object)?;
                let key = self.private_symbol(name)?;
                self.private_member(value, key, name, PrivateAccess::BrandCheck)
            }
            Expr::RegisterClassCaptures { captures, .. } => {
                let id = self
                    .shapes
                    .symbol(expr)
                    .and_then(|s| s.class_id())
                    .ok_or_else(|| internal!("missing class for capture registration"))?;
                let env = self.shared_class_environment(id.0)?;
                self.refresh_class_captures(env, captures)?;
                return Ok(None);
            }
            Expr::RefreshClassExprCaptures {
                class_value,
                captures,
                ..
            } => {
                let class = self.dynamic_operand(class_value)?;
                let present = self.truthy(class)?;
                let done = self.mir.enter_case(self.ctx, present);
                let env = self.function_environment(class);
                self.refresh_class_captures(env, captures)?;
                self.mir.jump(self.ctx, done);
                self.mir.switch_to(done);
                return Ok(None);
            }
            Expr::ClassCaptureValue {
                fallback: Some(value),
                ..
            } => match self.capture_cell(value)? {
                Some(cell) => cell,
                None => self.expression(value)?,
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
                self.class_slot(env, &index.to_string(), expr)?
            }
            _ => bail_internal!("not a class environment operation"),
        }))
    }

    fn capture_cell(&mut self, expr: &Expr) -> Result<Option<Value>> {
        let Expr::LocalGet(id) = expr else {
            return Ok(None);
        };
        let locals = &self.definitions.plan.instances.locals;
        if locals.checked_class_capture(*id).is_some() {
            if matches!(
                locals.binding(*id),
                Some(crate::engine::iteration::Binding::ClassCell(_))
            ) {
                return self.load_binding(*id).map(Some);
            }
            let slot = self.local(*id)?;
            return self.mir.load(self.ctx, slot).map(Some);
        }
        Ok(None)
    }

    fn class_capture(&mut self, value: &'s Expr) -> Result<Value> {
        match self.capture_cell(value)? {
            Some(cell) => self.box_json(cell),
            None => self.dynamic_operand(value),
        }
    }

    pub(super) fn write_class_captures(&mut self, env: Value, captures: &'s [Expr]) -> Result<()> {
        for (index, value) in captures.iter().enumerate() {
            let value = self.class_capture(value)?;
            self.json_put(env, &index.to_string(), value);
        }
        Ok(())
    }

    /// HIR registers all captures again after the declaration of each one and after each write.
    fn refresh_class_captures(&mut self, env: Value, captures: &'s [Expr]) -> Result<()> {
        for (index, value) in captures.iter().enumerate() {
            if let Expr::LocalGet(id) = value
                && self.bindings.get(*id).is_none()
            {
                continue;
            }
            let value = self.class_capture(value)?;
            self.json_put(env, &index.to_string(), value);
        }
        Ok(())
    }

    pub(super) fn class_slot(&mut self, env: Value, name: &str, op: &'s Expr) -> Result<Value> {
        if let Expr::ClassEnvSet { value, .. } | Expr::StaticFieldSet { value, .. } = op {
            let value = if matches!(op, Expr::ClassEnvSet { publish: true, .. }) {
                self.class_capture(value)?
            } else {
                self.dynamic_operand(value)?
            };
            let value = if matches!(op, Expr::StaticFieldSet { .. }) {
                self.property_key(value)?
            } else {
                value
            };
            self.json_put(env, name, value);
            Ok(value)
        } else {
            Ok(self.json_get(env, name))
        }
    }

    pub(super) fn shared_class_environment(&mut self, id: u32) -> Result<Value> {
        self.cached_json(format!("class_env_{id}"), |b| {
            Ok(b.intrinsic(Intrinsic::JsonObject, vec![]))
        })
    }

    pub(super) fn new_class(
        &mut self,
        class: &crate::engine::program::InstanceClass<'s>,
        env: Value,
        heritage: Option<Heritage>,
    ) -> Result<Value> {
        let object = self.intrinsic(Intrinsic::JsonObject, vec![]);
        let arm = class
            .mode
            .arm()
            .ok_or_else(|| internal!("missing class constructor arm"))?;
        let constructor = self.new_function(arm, env, 2, Some(object))?;
        for &(member, arm) in &class.members {
            if hir_compat::is_static_block(member.name) {
                continue;
            }
            let function = match arm {
                Some(arm) => self.new_function(arm, env, 0, None)?,
                None => self.intrinsic(Intrinsic::JsonUndefined, vec![]),
            };
            let home = match member.home {
                ClassHome::Prototype if member.private() => {
                    self.json_put(env, &member.environment_slot(), function);
                    continue;
                }
                ClassHome::Prototype => object,
                ClassHome::Constructor => constructor,
            };
            self.named_member(home, env, member, function);
        }
        self.json_put(env, "class", constructor);
        if let Some(heritage) = heritage {
            self.inherit(constructor, heritage)?;
        }
        Ok(constructor)
    }

    fn named_member(&mut self, home: Value, env: Value, member: NamedMember, func: Value) {
        let (key, flags) = if member.private() {
            let flags = match member.kind {
                MemberKind::Method => PRIVATE | READ_ONLY,
                MemberKind::Getter | MemberKind::Setter => PRIVATE,
            };
            (self.private_key(env, member.name), flags)
        } else {
            (self.mir.string(self.ctx, member.name), 0)
        };
        self.install_member(home, key, member.kind, func, flags);
    }

    pub(super) fn define_field(
        &mut self,
        class: &crate::engine::program::InstanceClass<'s>,
        instance: Value,
        field: hir_compat::FieldKey<'_>,
        value: Value,
    ) -> Result<()> {
        use hir_compat::FieldKey::*;
        let key = match field {
            Public(name) | Capture(name) => self.mir.string(self.ctx, name),
            Computed(slot) => {
                let env = self.environment_of(class.declaration.id)?;
                self.json_get(env, slot)
            }
            Private(name) => {
                let env = self.environment_of(class.declaration.id)?;
                self.private_key(env, name)
            }
        };
        let flags = if field.hidden() { PRIVATE } else { ENUMERABLE };
        self.define_member(instance, key, value, None, flags);
        Ok(())
    }

    /// Runs the static initializers of `class`, which an evaluation of its definition made as
    /// `constructor` with the environment `env`.
    pub(super) fn initialize_statics(
        &mut self,
        class: &crate::engine::program::InstanceClass<'s>,
        constructor: Value,
        env: Value,
        statics: hir_compat::FreshStatics<'s>,
    ) -> Result<()> {
        for init in statics.initializers() {
            match init.ok_or_else(|| internal!("missing static initializer"))? {
                hir_compat::StaticInit::Field(key, value) => {
                    let value = self.dynamic_operand(value)?;
                    self.define_field(class, constructor, key, value)?;
                }
                hir_compat::StaticInit::Block(name) => {
                    let block = self.static_block(class, &name, env)?;
                    let packed = self.packed_values(&[])?;
                    self.dispatch_packed(block, packed, Invocation::Call(Some(constructor)))?;
                }
            }
        }
        Ok(())
    }

    /// The function of the static block `name` of `class` with the environment `env`.
    pub(super) fn static_block(
        &mut self,
        class: &crate::engine::program::InstanceClass<'s>,
        name: &str,
        env: Value,
    ) -> Result<Value> {
        let arm = class
            .members
            .iter()
            .find(|(member, _)| member.home == ClassHome::Constructor && member.name == name)
            .and_then(|&(_, arm)| arm)
            .ok_or_else(|| internal!("missing static block {name}"))?;
        self.new_function(arm, env, 0, None)
    }

    pub(super) fn computed_member(
        &mut self,
        class: Value,
        env: Value,
        member: ComputedMember,
    ) -> Result<()> {
        let home = if member.is_static {
            class
        } else {
            self.json_get(class, "prototype")
        };
        let func = self.new_function(member.arm, env, 0, None)?;
        if self
            .definitions
            .plan
            .flags
            .observes(Observation::FunctionName)
        {
            let prefix = match member.kind {
                MemberKind::Method => 0,
                MemberKind::Getter => 1,
                MemberKind::Setter => 2,
            };
            let prefix = self.mir.i32(self.ctx, prefix);
            self.intrinsic_void(
                VoidIntrinsic::JsonSetFunctionName,
                vec![func, member.key, prefix],
            );
        }
        self.install_member(home, member.key, member.kind, func, 0);
        Ok(())
    }

    fn install_member(
        &mut self,
        home: Value,
        key: Value,
        kind: MemberKind,
        func: Value,
        flags: u32,
    ) {
        use MemberKind::*;
        let absent = self.intrinsic(Intrinsic::JsonUndefined, vec![]);
        let (value, setter) = match kind {
            Method => (func, None),
            Getter => (func, Some(absent)),
            Setter => (absent, Some(func)),
        };
        self.define_member(home, key, value, setter, flags);
    }

    pub(super) fn initialize_class_fields(
        &mut self,
        instance: Value,
        class: &crate::engine::program::InstanceClass<'s>,
    ) -> Result<()> {
        let record = perry_mir::typed::<RecordType>(self.ctx, instance.get_type(self.ctx));
        let previous = self.frame.owner;
        self.frame.owner = class
            .initializer
            .map_or(BodyOwner::Initializer, BodyOwner::Function);
        if record.is_none() {
            for &(member, _) in &class.members {
                if member.private() && member.home == ClassHome::Prototype {
                    let env = self.environment_of(class.declaration.id)?;
                    let function = self.json_get(env, &member.environment_slot());
                    self.named_member(instance, env, member, function);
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
                    Some(init) => self.dynamic_operand(init)?,
                    None => self.intrinsic(Intrinsic::JsonUndefined, vec![]),
                };
                self.define_field(class, instance, hir_compat::FieldKey::of(field), value)?;
                continue;
            };
            // A field holding a function without captures has no storage; its initializer runs
            // for its effects, as a write of such a function does.
            if !(class.fields.iter()).any(|(planned, _)| std::ptr::eq(*planned, field)) {
                if let Some(init) = &field.init {
                    self.discard_function_operand(init)?;
                }
                continue;
            }
            let slot = record.deref(self.ctx).field(&field.name).ok_or_else(|| {
                internal!("missing declared field {} in class layout", field.name)
            })?;
            let assigned = match &field.init {
                Some(expr) => self.expression_with(expr, Some(slot.ty))?,
                None => self
                    .mir
                    .emit_value(UndefinedOp::with_type(self.ctx, slot.ty), self.ctx),
            };
            self.write_reference(
                reference::Member::definition(field, slot.ty),
                instance,
                assigned,
            )?;
        }
        self.frame.owner = previous;
        Ok(())
    }

    pub(super) fn class_this(&mut self) -> Result<Value> {
        match self.frame.this {
            This::Bound(value) => Ok(value),
            This::Derived { slot, .. } => {
                let value = self.mir.load(self.ctx, slot)?;
                let missing = self.absence_match(value, Absence::Undefined)?;
                let message = hir_compat::THIS_BEFORE_SUPER;
                self.raise_if(missing, ErrorKind::ReferenceError, message);
                Ok(value)
            }
            This::Unbound => self.absent_literal(Absent::Undefined, None),
        }
    }

    pub(super) fn is_proven_this_class(&self, class_name: &str) -> bool {
        matches!(self.frame.this,This::Bound(value) if self.shapes.class_of_type(self.ctx,value.get_type(self.ctx)).is_some_and(|class|class.name==class_name))
    }
}
