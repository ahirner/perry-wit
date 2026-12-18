//! MIR representations and operations for finite sets of function identities.
use super::*;
use crate::engine::ClosureValue;
use crate::engine::boundary::{
    BoxedBuiltin, Builtin, BuiltinKey, Constant, Home, Homes, TemplateKind,
};
use crate::engine::builtins::{GeneratorKind, GeneratorRequest};
use crate::engine::solve::{ArmLink, CallTarget, Runtime, ValueCoercion};
use crate::engine::types::{BoxedId, FuncIdentity, Idx, Ty, func_tag};

#[derive(Clone, Copy)]
struct Resume {
    next: Value,
    argument: Value,
    reentry: Ptr<BasicBlock>,
    complete: Ptr<BasicBlock>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum IteratorCall {
    Open,
    Next,
}

impl IteratorCall {
    fn builtin(builtin: &Builtin) -> Option<Self> {
        match (builtin.home, builtin.action) {
            (Home::IteratorPrototype, BoxedBuiltin::Script("receiverOf")) => Some(Self::Open),
            (_, BoxedBuiltin::Resume(GeneratorKind::Sync, GeneratorRequest::Next)) => {
                Some(Self::Next)
            }
            _ => None,
        }
    }
}

impl ValueCoercion {
    pub(super) fn emit<'s, 'm>(
        self,
        b: &mut FunctionBuilder<'s, 'm>,
        ctx: &mut Context,
        read: impl FnOnce(
            &mut FunctionBuilder<'s, 'm>,
            &mut Context,
            Option<TypeHandle>,
        ) -> Result<Value>,
    ) -> Result<Value> {
        match self {
            Self::Zero => Ok(b.number(ctx, 0.0)),
            Self::Tag(id, to) => {
                let target = b.shapes.resolved_binding(to)?.carrier;
                b.function_value(ctx, id, None, Some(target))
            }
            Self::Widen { from, to } => {
                let ty = b.shapes.callable_type(from)?;
                let value = read(b, ctx, ty)?;
                b.fit(ctx, value, b.shapes.resolved_binding(to)?.carrier)
            }
            Self::Elements(array) => {
                let array = b.shapes.resolved_binding(array)?.carrier;
                let value = read(b, ctx, Some(array))?;
                // A tuple narrowed to present, as an optional chain's is, is stored optional.
                let value = if b.is_optional(ctx, value) && perry_mir::absence(ctx, array).is_none()
                {
                    b.defined(ctx, value)?
                } else {
                    value
                };
                match perry_mir::typed::<ArrayType>(ctx, array) {
                    Some(target) => {
                        let element = target.deref(ctx).element();
                        b.array_of(ctx, value, element)
                    }
                    None => b.fit(ctx, value, array),
                }
            }
        }
    }
}

impl CallTarget {
    pub(super) fn take_operand(self, args: &mut &[Value]) -> Result<Option<Value>> {
        if !self.needs_value() {
            return Ok(None);
        }
        let (&value, rest) = args
            .split_first()
            .ok_or_else(|| internal!("missing callback argument"))?;
        *args = rest;
        Ok(Some(value))
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn call_values(
        &mut self,
        ctx: &mut Context,
        signature: &'s Signature<'s>,
        inputs: impl Iterator<Item = Value>,
    ) -> Result<Option<Value>> {
        self.invoke_arguments(ctx, signature, inputs, Arguments::Plain(&[]), None)
    }

    /// A dynamic `FUNCTION` for a boxed arm. Each evaluation of a function expression creates
    /// one; a module function is created once and cached, as it has one identity.
    pub(super) fn boxed_function(
        &mut self,
        ctx: &mut Context,
        arm: BoxedId,
        env: Option<ClosureValue>,
    ) -> Result<Value> {
        let spec = self.shapes.specialization;
        let (_, dispatch) = spec.instances.boxed_arm(arm)?;
        let template = &spec.templates[dispatch.identity.template];
        if matches!(template.kind, TemplateKind::Builtin(_)) {
            let slot = self.builtin_slot(ctx, arm)?;
            return self.load_initialized(ctx, slot);
        }
        let kind = u64::from(template.constructible);
        let create = |b: &mut Self, ctx: &mut Context| {
            let env = match env {
                Some(value) => b.closure_environment(ctx, value)?,
                None => b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
            };
            b.new_function(ctx, arm, env, kind, None)
        };
        if !template.kind.shared_function() {
            return create(self, ctx);
        }
        self.cached_json(ctx, format!("boxed_{}", arm.index()), create)
    }

    pub(super) fn iterator_invocation(
        &mut self,
        ctx: &mut Context,
        callee: Value,
        receiver: Value,
        args: &'s [Expr],
    ) -> Result<Option<Value>> {
        let BodyOwner::Function(id) = self.frame.owner else {
            return Ok(None);
        };
        let Some(function) = self.signatures.named.get(&id).and_then(Signature::source) else {
            return Ok(None);
        };
        let spec = self.shapes.specialization;
        let name = &spec.templates[function.template].name;
        let call = match (crate::modules::runtime_member(name), args) {
            (Some("openWithMethod" | "getIterator"), []) => IteratorCall::Open,
            (Some("delegateStep"), [_]) | (Some("stepIterator"), []) => IteratorCall::Next,
            _ => return Ok(None),
        };
        let Some(id) = spec
            .builtins
            .iter()
            .find(|entry| IteratorCall::builtin(entry.builtin) == Some(call))
            .and_then(|entry| entry.arm)
        else {
            return Ok(None);
        };
        let args = self.dynamic_arguments(ctx, args)?;
        let receiver = self.box_json(ctx, receiver)?;
        let argument = args.first().copied();
        let slot = self.builtin_slot(ctx, id)?;
        let original = self.load_initialized(ctx, slot)?;
        let same = self.intrinsic(ctx, Intrinsic::JsonStrictEqual, vec![callee, original]);
        self.choose(
            ctx,
            JsonType::get(ctx).into(),
            same,
            |b, ctx| match call {
                IteratorCall::Open => {
                    let target = spec.instances.boxed_arm(id)?.1.target;
                    b.call_instance(ctx, target, &[receiver])?
                        .ok_or_else(|| internal!("missing iterator receiver"))
                }
                IteratorCall::Next => {
                    let first = argument
                        .unwrap_or_else(|| b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]));
                    b.resume_generator(
                        ctx,
                        GeneratorKind::Sync,
                        GeneratorRequest::Next,
                        receiver,
                        first,
                    )
                }
            },
            |b, ctx| {
                let packed =
                    b.emit_value(ArrayNewOp::new(ctx, JsonType::get(ctx).into(), args), ctx);
                b.dispatch_packed(ctx, callee, packed, Invocation::Call(Some(receiver)))
            },
        )
        .map(Some)
    }

    fn builtin_slot(&mut self, ctx: &mut Context, arm: BoxedId) -> Result<Value> {
        self.named_global_slot(
            ctx,
            format!("builtin_{}", arm.index()),
            JsonType::get(ctx).into(),
        )
    }

    fn builtin_function(
        &mut self,
        ctx: &mut Context,
        id: BoxedId,
        builtin: &Builtin,
    ) -> Result<Value> {
        let spec = self.shapes.specialization;
        let kind = if builtin.home == Home::Global {
            let call = match spec.instances.boxed_arm(id)?.1.link {
                ArmLink::Call(body) => spec.instances.boxed.get_index_of(&body),
                _ => None,
            };
            call.map_or(
                u64::from(perry_mir::function::BUILTIN_CONSTRUCTOR),
                |index| {
                    u64::from(perry_mir::function::BUILTIN_CALL) + perry_mir::function::arm(index)
                },
            )
        } else {
            0
        };
        let env = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        let value = self.new_function(ctx, id, env, kind, None)?;
        if spec.instances.builtin_value_reads.contains(id.index())
            || IteratorCall::builtin(builtin).is_some()
        {
            let slot = self.builtin_slot(ctx, id)?;
            self.store(ctx, slot, value);
        }
        Ok(value)
    }

    pub(super) fn initialize_function_meta(&mut self, ctx: &mut Context) {
        let spec = self.shapes.specialization;
        if !spec.installs_function_meta() {
            return;
        }
        let entry = |length: usize, name: &str| perry_mir::CallableInfo {
            length: length as u32,
            name: spec
                .flags
                .reads_function_name
                .then(|| pliron::builtin::attributes::StringAttr::new(name.to_owned())),
        };
        let arms = spec.instances.boxed.values().map(|arm| {
            let view = &spec.templates[arm.identity.template];
            let length = match view.kind {
                TemplateKind::Builtin(b) => b.length,
                _ => view
                    .source_params()
                    .take_while(|p| !p.is_rest && p.default.is_none())
                    .count(),
            };
            entry(length, &view.js_name)
        });
        let meta = perry_mir::CallableMeta(std::iter::once(entry(0, "")).chain(arms).collect());
        self.emit(perry_mir::InstallCallableMetaOp::new(ctx, meta), ctx);
    }

    pub(super) fn load_initialized(&mut self, ctx: &mut Context, slot: Value) -> Result<Value> {
        let load = perry_mir::GlobalLoadOp::initialized(ctx, slot).to_diag(ctx)?;
        Ok(self.emit_value(load, ctx))
    }

    pub(super) fn cached_json(
        &mut self,
        ctx: &mut Context,
        name: String,
        create: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
    ) -> Result<Value> {
        let ty = JsonType::get(ctx).into();
        let slot = self.named_global_slot(ctx, name, ty)?;
        let ready = self.emit_value(perry_mir::GlobalInitializedOp::new(ctx, slot), ctx);
        self.choose(
            ctx,
            ty,
            ready,
            |b, ctx| b.load_initialized(ctx, slot),
            |b, ctx| {
                let value = create(b, ctx)?;
                b.store(ctx, slot, value);
                Ok(value)
            },
        )
    }

    pub(super) fn initialize_builtins(&mut self, ctx: &mut Context) -> Result<()> {
        if !self.shapes.specialization.initializes_builtins() {
            return Ok(());
        }
        let slot = self.named_global_slot(
            ctx,
            "intrinsic_prototypes".into(),
            JsonType::get(ctx).into(),
        )?;
        let ready = self.emit_value(perry_mir::GlobalInitializedOp::new(ctx, slot), ctx);
        let install = self.new_block(ctx, "install_builtins");
        let done = self.new_block(ctx, "builtins_ready");
        self.branch(ctx, ready, done, install);
        self.switch_to(install);
        let registry = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        self.install_builtins(ctx, registry)?;
        self.store(ctx, slot, registry);
        self.jump(ctx, done);
        self.switch_to(done);
        Ok(())
    }

    /// A borrowed static can be live without its constructor.
    fn builtin_object(
        &mut self,
        ctx: &mut Context,
        home: Home,
        statics: &std::collections::HashMap<&str, Value>,
    ) -> Option<Value> {
        if home == Home::Global || home.is_static() {
            return statics.get(home.name()).copied();
        }
        let name = self.string(ctx, home.name());
        Some(self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]))
    }

    fn install_builtins(&mut self, ctx: &mut Context, registry: Value) -> Result<()> {
        let spec = self.shapes.specialization;
        let global = self.intrinsic(ctx, Intrinsic::JsonInstallPrototypes, vec![registry]);
        let slot = self.named_global_slot(ctx, "globalThis".into(), global.get_type(ctx))?;
        self.store(ctx, slot, global);
        let mut install_to_string_tags = spec.flags.reads_to_string_tag;
        let mut typed_array_tag_getter = None;
        let mut statics = std::collections::HashMap::from([(Home::Global.name(), global)]);
        let freeze = spec.freezes_intrinsics();
        for &home in Home::NAMESPACES {
            // Frozen members must be reachable from the registry even if only
            // the function value escapes and its namespace is never read.
            if !spec.flags.homes.intersects(Homes::of(&[home]))
                && !(freeze && spec.builtins.iter().any(|entry| entry.builtin.home == home))
            {
                continue;
            }
            let key = self.string(ctx, home.name());
            let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
            self.define_member(ctx, global, key, object, None, 0);
            statics.insert(home.name(), object);
        }
        let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        for &crate::engine::InstalledBuiltin { builtin, arm } in &spec.builtins {
            let value = if let Some(id) = arm {
                let value = self.builtin_function(ctx, id, builtin)?;
                if builtin.home == Home::Global {
                    if let Some(parent) = builtin.parent() {
                        let base = statics.get(parent).ok_or_else(|| {
                            internal!("built-in `{parent}` is not boxed with its child")
                        })?;
                        self.intrinsic_void(
                            ctx,
                            VoidIntrinsic::JsonLinkPrototype,
                            vec![value, *base],
                        );
                    }
                    statics.insert(builtin.key.name(), value);
                }
                value
            } else if let Some(number) = builtin.data().and_then(Constant::number) {
                self.number(ctx, number)
            } else {
                absent
            };
            match builtin.action {
                BoxedBuiltin::Script("objectToString") => {
                    install_to_string_tags = true;
                }
                BoxedBuiltin::Script("bytesToStringTag") => {
                    install_to_string_tags = true;
                    typed_array_tag_getter = Some(value);
                }
                _ => {}
            }
            for (home, key) in builtin.properties() {
                let object = if key == BuiltinKey::Name("constructor") {
                    let name = self.string(ctx, builtin.key.name());
                    let prototype =
                        self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                    if arm.is_some() {
                        let key = self.string(ctx, "prototype");
                        self.define_member(
                            ctx,
                            value,
                            key,
                            prototype,
                            None,
                            perry_mir::property_flags::PERMANENT,
                        );
                    }
                    prototype
                } else if let Some(object) = self.builtin_object(ctx, home, &statics) {
                    object
                } else {
                    continue;
                };
                let name = match key {
                    BuiltinKey::Symbol(symbol) | BuiltinKey::SymbolGetter(symbol) => {
                        self.well_known_symbol(ctx, symbol)?
                    }
                    key => self.string(ctx, key.name()),
                };
                let flags = match builtin.data() {
                    _ if key.is_getter() => perry_mir::property_flags::ACCESSOR,
                    Some(constant) => constant.flags(),
                    None => 0,
                };
                self.define_member(ctx, object, name, value, None, flags);
            }
        }
        if install_to_string_tags {
            let sym = self.well_known_symbol(ctx, "toStringTag")?;
            let getter = typed_array_tag_getter
                .unwrap_or_else(|| self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]));
            self.intrinsic_void(
                ctx,
                VoidIntrinsic::JsonInstallToStringTag,
                vec![sym, getter],
            );
            for &home in Home::ALL {
                if !home.tagged() || !spec.flags.homes.intersects(Homes::of(&[home])) {
                    continue;
                }
                let Some(proto) = self.builtin_object(ctx, home, &statics) else {
                    continue;
                };
                let tag = self.string(ctx, home.name().trim_matches('%'));
                self.define_member(
                    ctx,
                    proto,
                    sym,
                    tag,
                    None,
                    perry_mir::property_flags::READ_ONLY,
                );
            }
        }
        // A global slot keeps the pair alive; the runtime holds the same pointer.
        if let Some(pair) = self.runtime_call(ctx, Runtime::StackAccessors, &[])? {
            let slot =
                self.named_global_slot(ctx, "error_stack_accessors".into(), pair.get_type(ctx))?;
            self.store(ctx, slot, pair);
            self.intrinsic_void(ctx, VoidIntrinsic::JsonInstallStackAccessors, vec![pair]);
        }
        // Programs run as under `node --frozen-intrinsics`, so compiled code may assume every
        // built-in member is the original; only a program that can tell needs the freeze. One
        // that can show a built-in prototype's descriptor first makes the getters and setters
        // Node shows for its data properties.
        if !freeze {
            return Ok(());
        }
        let overrides = match self.runtime_target(Runtime::Overrides) {
            Some(target) => {
                let members = self.intrinsic(ctx, Intrinsic::JsonOverrideMembers, vec![]);
                self.call_instance(ctx, target, &[members])?
            }
            None => None,
        };
        let overrides =
            overrides.unwrap_or_else(|| self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]));
        self.intrinsic_void(
            ctx,
            VoidIntrinsic::JsonFreezeIntrinsics,
            vec![global, overrides],
        );
        Ok(())
    }

    pub(super) fn packed_argument(
        &mut self,
        ctx: &mut Context,
        packed: Value,
        index: usize,
    ) -> Result<Value> {
        let index = self.i32(ctx, index as u64);
        let read = ArrayGetOp::new(ctx, packed, index).to_diag(ctx)?;
        let item = self.emit_value(read, ctx);
        self.box_json(ctx, item)
    }

    fn write_resume_cell(&mut self, ctx: &mut Context, cell: Value, value: Value) -> Result<()> {
        let ty = self.record_field(ctx, cell, "v")?.get_type(ctx);
        let value = self.fit(ctx, value, ty)?;
        self.emit(FieldSetOp::private(ctx, cell, "v".into(), value), ctx);
        Ok(())
    }

    fn enter_generator(
        &mut self,
        ctx: &mut Context,
        cells: [Value; 4],
        request: Resume,
        next_only: bool,
    ) -> Result<()> {
        let [state, done, sent, executing] = cells;
        let running = self.record_field(ctx, executing, "v")?;
        let running = self.truthy(ctx, running)?;
        let ready = self.new_block(ctx, "ready");
        self.branch(ctx, running, request.reentry, ready);
        self.switch_to(ready);
        let next = request.next;
        let completed = self.new_block(ctx, "completed");
        let resume = self.new_block(ctx, "resume");
        let check = self.new_block(ctx, "check_resume");
        let ended = self.record_field(ctx, done, "v")?;
        let ended = self.truthy(ctx, ended)?;
        self.branch(ctx, ended, completed, check);
        self.switch_to(check);
        if next_only {
            self.branch(ctx, next, resume, completed);
        } else {
            let abrupt = self.new_block(ctx, "abrupt");
            self.branch(ctx, next, resume, abrupt);
            self.switch_to(abrupt);
            let state = self.record_field(ctx, state, "v")?;
            let state = self.require_number(ctx, state)?;
            let zero = self.number(ctx, 0.0);
            let initial = self.compare(ctx, CompareKind::Eq, state, zero);
            self.branch(ctx, initial, completed, resume);
        }
        self.switch_to(completed);
        let yes = self.boolean(ctx, true);
        self.write_resume_cell(ctx, done, yes)?;
        self.jump(ctx, request.complete);
        self.switch_to(resume);
        let yes = self.boolean(ctx, true);
        self.write_resume_cell(ctx, executing, yes)?;
        let body = self.enter_case(ctx, next);
        self.write_resume_cell(ctx, sent, request.argument)?;
        self.jump(ctx, body);
        self.switch_to(body);
        Ok(())
    }

    pub(super) fn call_resume(
        &mut self,
        ctx: &mut Context,
        signature: &'s Signature<'s>,
        frame: Value,
        mode: Value,
        sent: Value,
    ) -> Result<Value> {
        self.emit_signature_call(ctx, signature, vec![frame, mode, sent], None)?
            .ok_or_else(|| internal!("missing generator result"))
    }

    pub(super) fn generator_resume_body(
        &mut self,
        ctx: &mut Context,
        args: &[Value],
    ) -> Result<()> {
        let &[callee, mode, arg] = args else {
            bail_internal!("invalid generator resume signature");
        };
        let spec = self.shapes.specialization;
        let construct = self.boolean(ctx, false);
        let index = self.intrinsic(ctx, Intrinsic::JsonFunctionIndex, vec![callee, construct]);
        let next = self.number(ctx, f64::from(GeneratorRequest::Next as i32));
        let next = self.compare(ctx, CompareKind::Eq, mode, next);
        let entry = self.block;
        let request = Resume {
            next,
            argument: arg,
            reentry: self.new_block(ctx, "reentry"),
            complete: self.new_block(ctx, "complete"),
        };
        let invalid = self.new_block(ctx, "invalid_generator");
        let mut targets = vec![invalid];
        for arm in spec.instances.boxed.values() {
            let view = &spec.templates[arm.identity.template];
            let Some(controls) = view.generator_controls else {
                targets.push(invalid);
                continue;
            };
            let block = self.new_block(ctx, "resume_generator");
            targets.push(block);
            self.switch_to(block);
            self.runtime_arm = Some(arm.target);
            let layout = self.shapes.environment(arm.identity)?;
            let env = self.emit_value(
                perry_mir::CallableEnvironmentOp::new(ctx, callee, layout.record.into()),
                ctx,
            );
            let fields = &spec.instances.environment_fields[layout.fields];
            let mut cells = [env; 4];
            for (slot, id) in cells.iter_mut().zip(controls) {
                let position = fields.iter().position(|field| matches!(field,
                    crate::engine::EnvironmentField::Capture { local, cell: true, .. } if *local == id))
                    .ok_or_else(|| internal!("missing generator control cell"))?;
                *slot = self.capture_field(ctx, env, position)?;
            }
            self.enter_generator(ctx, cells, request, view.next_only())?;
            let signature = self.signatures.solved.instance(arm.target)?;
            let inputs = std::iter::once(env)
                .chain((!view.next_only()).then_some(mode))
                .chain([arg]);
            let result = self.call_values(ctx, signature, inputs)?;
            if !self.terminated(ctx) {
                let result = match result {
                    Some(result) => self.box_json(ctx, result)?,
                    None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                };
                let no = self.boolean(ctx, false);
                self.write_resume_cell(ctx, cells[3], no)?;
                self.emit(ReturnOp::new(ctx, vec![result]), ctx);
            }
        }
        self.runtime_arm = None;
        self.switch_to(entry);
        self.emit(perry_mir::BrTableOp::new(ctx, index, targets, invalid), ctx);
        self.switch_to(invalid);
        self.raise_non_callable(ctx);
        self.switch_to(request.reentry);
        self.raise_error(ctx, ErrorKind::TypeError, "Generator is already executing");
        self.switch_to(request.complete);
        let throw = self.number(ctx, f64::from(GeneratorRequest::Throw as i32));
        let throws = self.compare(ctx, CompareKind::Eq, mode, throw);
        let returns = self.enter_case(ctx, throws);
        let reason = self.rejection_reason(ctx, arg, None)?;
        self.raise_reason(ctx, reason);
        self.switch_to(returns);
        let value = self.choose(
            ctx,
            arg.get_type(ctx),
            next,
            |b, ctx| Ok(b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
            |_, _| Ok(arg),
        )?;
        let yes = self.boolean(ctx, true);
        let result = self.intrinsic(ctx, Intrinsic::JsonIteratorResult, vec![value, yes]);
        self.emit(ReturnOp::new(ctx, vec![result]), ctx);
        Ok(())
    }

    pub(super) fn boxed_dispatch(&mut self, ctx: &mut Context, args: &[Value]) -> Result<()> {
        let arms = &self.shapes.specialization.instances.boxed;
        let &[callee, this, packed, construct] = args else {
            bail_internal!("invalid boxed dispatcher signature");
        };
        let (callee, this, packed) = if self.shapes.specialization.builtins.iter().any(|entry| {
            entry.arm.is_some()
                && entry.builtin.action
                    == BoxedBuiltin::Script(crate::engine::boundary::FUNCTION_BIND)
        }) {
            (
                self.intrinsic(ctx, Intrinsic::JsonFunctionTarget, vec![callee]),
                self.intrinsic(
                    ctx,
                    Intrinsic::JsonFunctionReceiver,
                    vec![callee, this, construct],
                ),
                self.intrinsic(ctx, Intrinsic::JsonFunctionArguments, vec![callee, packed]),
            )
        } else {
            (callee, this, packed)
        };
        let argc = self.array_length(ctx, packed);
        let index = self.intrinsic(ctx, Intrinsic::JsonFunctionIndex, vec![callee, construct]);
        let entry = self.block;
        let mut targets = Vec::with_capacity(arms.len() + 1);
        let empty = self.new_block(ctx, "function_prototype");
        self.switch_to(empty);
        let undefined = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        self.emit(ReturnOp::new(ctx, vec![undefined]), ctx);
        targets.push(empty);
        let mut frame = None;
        for &arm in arms.values() {
            let view = &self.shapes.specialization.templates[arm.identity.template];
            if view.generator_controls.is_some() {
                targets.push(*frame.get_or_insert_with(|| self.new_block(ctx, "boxed_resume")));
                continue;
            }
            let block = self.new_block(ctx, "boxed_arm");
            targets.push(block);
            self.switch_to(block);
            if let TemplateKind::Builtin(builtin) = view.kind
                && !matches!(builtin.action, BoxedBuiltin::Script(_))
            {
                self.runtime_arm = Some(arm.target);
                let value = self.boxed_builtin(ctx, builtin, this, packed);
                self.runtime_arm = None;
                let result = self.box_json(ctx, value?)?;
                self.emit(ReturnOp::new(ctx, vec![result]), ctx);
                continue;
            }
            self.runtime_arm = Some(arm.target);
            let mut values = Vec::new();
            if !arm.identity.capture_owner.is_none() {
                let ty = self.shapes.environment(arm.identity)?.record.into();
                values.push(
                    self.emit_value(perry_mir::CallableEnvironmentOp::new(ctx, callee, ty), ctx),
                );
            }
            let signature = self.signatures.solved.instance(arm.target)?;
            if arm.receiver {
                let mut receiver = this;
                if matches!(signature.body, Body::Constructor(class, _) if class.runtime_parent() && class.declaration.constructor.is_none())
                {
                    let parent = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![callee]);
                    receiver =
                        self.dispatch_packed(ctx, parent, packed, Invocation::Super(receiver))?;
                }
                values.push(receiver);
            }
            let prefix = values.len();
            for param in signature.params.iter().skip(prefix) {
                if let program::Parameter::Arguments(_, usage) = param.origin {
                    values.push(match usage {
                        ArgumentsUse::Count(_) => argc,
                        ArgumentsUse::Object(_) => self.argument_object(ctx, packed)?,
                    });
                    continue;
                }
                if param.class_capture() {
                    let env = self.function_environment(ctx, callee);
                    let value = if let program::Parameter::Capture(_, index) = param.origin {
                        self.json_get(ctx, env, &index.to_string())
                    } else {
                        env
                    };
                    values.push(self.fit(ctx, value, param.binding.carrier)?);
                    continue;
                }
                let Some(index) = param.position.checked_sub(prefix) else {
                    bail_internal!("a parameter at {} before the call prefix", param.position);
                };
                let value = if param.is_rest() {
                    let element = Self::rest_element_type(ctx, param.binding.carrier)?;
                    let pos = self.number(ctx, index as f64);
                    let items = self.slice_between(ctx, packed, pos, argc, Some(element))?;
                    self.fit(ctx, items, param.binding.carrier)?
                } else {
                    let arg = self.packed_argument(ctx, packed, index)?;
                    self.fit(ctx, arg, param.binding.carrier)?
                };
                values.push(value);
            }
            let result = self.emit_signature_call(ctx, signature, values, None)?;
            if !self.terminated(ctx) {
                let result = match result {
                    Some(value) => self.box_json(ctx, value)?,
                    None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                };
                self.emit(ReturnOp::new(ctx, vec![result]), ctx);
            }
        }
        self.runtime_arm = None;
        if let Some(frame) = frame {
            self.switch_to(frame);
            let mode = self.packed_argument(ctx, packed, 0)?;
            let number = FP64Type::get(ctx).into();
            let mode = self.decode_json(ctx, mode, number)?;
            // The private resume ABI supplies an i32 operation even through the async queue.
            let request = IntegerType::get(ctx, 32, Signedness::Signed);
            let mode = self.wrap_integer(ctx, mode, request, number);
            let arg = self.packed_argument(ctx, packed, 1)?;
            let resume = self
                .signatures
                .solved
                .helper(crate::engine::solve::HelperId::Resume)?;
            let value = self.call_resume(ctx, resume, callee, mode, arg)?;
            self.emit(ReturnOp::new(ctx, vec![value]), ctx);
        }
        let default = self.new_block(ctx, "invalid_callee");
        self.switch_to(entry);
        self.emit(perry_mir::BrTableOp::new(ctx, index, targets, default), ctx);
        self.switch_to(default);
        self.raise_non_callable(ctx);
        Ok(())
    }

    pub(super) fn dispatch_body(
        &mut self,
        ctx: &mut Context,
        dispatch: crate::engine::solve::Dispatcher,
        parameters: program::CallParameters<'_, '_>,
        args: &[Value],
    ) -> Result<()> {
        let plans = &self.shapes.specialization.instances;
        let arms = &plans.dispatch_arms[dispatch.arms];
        let (&callee, args) = args
            .split_first()
            .ok_or_else(|| internal!("missing dispatcher callee"))?;
        let (receiver, args) = if dispatch.recv_ty.is_some() {
            let (&receiver, args) = args
                .split_first()
                .ok_or_else(|| internal!("missing dispatcher receiver"))?;
            (Some(receiver), args)
        } else {
            (None, args)
        };
        let hidden = 1 + usize::from(receiver.is_some());
        use super::arguments::Forwarded;
        let positions = parameters
            .fixed
            .iter()
            .skip(hidden)
            .map(|param| param.position - hidden);
        let (args, forwarded) = match parameters.rest {
            Some(rest) => {
                let (&items, args) = args
                    .split_last()
                    .ok_or_else(|| internal!("missing dispatcher spread"))?;
                (
                    args,
                    Forwarded {
                        fixed: rest.position - hidden,
                        spread: Some(items),
                    },
                )
            }
            None => (
                args,
                Forwarded {
                    fixed: self.shapes.types.source.tuple_slice(dispatch.arg_tys).len(),
                    spread: None,
                },
            ),
        };
        if self.is_optional(ctx, callee) {
            let absent = self.is_nullish(ctx, callee)?;
            let next = self.enter_case(ctx, absent);
            self.raise_non_callable(ctx);
            self.switch_to(next);
        }
        let callee = self.defined(ctx, callee)?;
        let mut arms = arms.iter().peekable();
        while let Some(arm) = arms.next() {
            let field = func_tag(arm.identity);
            let next = if arms.peek().is_some() {
                let present = FieldPresentOp::new(ctx, callee, field.clone()).to_diag(ctx)?;
                let test = self.emit_value(present, ctx);
                Some(self.enter_case(ctx, test))
            } else {
                None
            };
            let env = if self.shapes.callable_environment(arm.identity).is_some() {
                let env = self.record_field(ctx, callee, &field)?;
                Some(self.defined(ctx, env)?)
            } else {
                None
            };
            let prefix = env.into_iter().chain(receiver.filter(|_| arm.receiver));
            // The spread starts at its source position after the arm's implicit parameters.
            let start = prefix.clone().count();
            let inputs = prefix.enumerate().chain(
                positions
                    .clone()
                    .map(|pos| start + pos)
                    .zip(args.iter().copied()),
            );
            let signature = self.signatures.solved.instance(arm.target)?;
            let values = self.bind_arguments(ctx, signature, 0, inputs, [], Some(forwarded))?;
            let value = self.emit_signature_call(ctx, signature, values, None)?;
            let result = value.map(|value| self.adopt(ctx, value)).transpose()?;
            let values = match (self.result, result) {
                (Some(binding), Some(value)) => vec![self.fit_binding(ctx, value, binding)?],
                _ => self.implicit_results(ctx),
            };
            self.emit(ReturnOp::new(ctx, values), ctx);
            if let Some(next) = next {
                self.switch_to(next);
            }
        }
        Ok(())
    }

    pub(super) fn raise_non_callable(&mut self, ctx: &mut Context) -> Value {
        self.raise_error(ctx, ErrorKind::TypeError, "callee is not a function")
    }

    pub(super) fn never_value(&mut self, ctx: &mut Context) -> Value {
        self.emit_value(UndefOp::new(ctx, NeverType::get(ctx).into()), ctx)
    }

    pub(super) fn callable_typeof(
        &mut self,
        ctx: &mut Context,
        operand: &'s Expr,
        ty: Ty,
    ) -> Result<Value> {
        let expected = self.shapes.callable_type(ty)?;
        let value = self.expression_with(ctx, operand, expected)?;
        let value = match expected {
            Some(ty) => self.fit(ctx, value, ty)?,
            None => value,
        };
        let result = StringType::get(ctx).into();
        let done = self.result_block(ctx, result);
        if let Some(states) = absence(ctx, value.get_type(ctx)) {
            if states.admits_null() {
                let null = self.is_null(ctx, value)?;
                let label = self.string(ctx, "object");
                self.yield_if(ctx, done, null, [label]);
            }
            if states.admits_undefined() {
                let undefined = self.is_undefined(ctx, value)?;
                let label = self.string(ctx, "undefined");
                self.yield_if(ctx, done, undefined, [label]);
            }
        }
        let label = self.string(ctx, "function");
        Ok(self.finish_result(ctx, done, label))
    }

    pub(super) fn function_value(
        &mut self,
        ctx: &mut Context,
        identity: FuncIdentity,
        payload: Option<Value>,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let tag = func_tag(identity);
        let payload = payload.unwrap_or_else(|| self.boolean(ctx, true));
        let record = self
            .shapes
            .records
            .structural(
                ctx,
                RecordKind::Callable,
                vec![(tag, payload.get_type(ctx))],
            )
            .to_diag(ctx)?;
        let value = self.emit_value(AllocOp::new(ctx, record, vec![payload]), ctx);
        match expected.filter(|&ty| {
            perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))
                .is_some_and(|r| r.deref(ctx).kind() == RecordKind::Callable)
        }) {
            Some(target) => self.fit(ctx, value, target),
            None => Ok(value),
        }
    }
}
