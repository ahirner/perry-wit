//! MIR representations and operations for finite sets of function identities.
use super::*;
use crate::engine::Observation;
use crate::engine::boundary::TemplateKind;
use crate::engine::builtins::GeneratorRequest;
use crate::engine::decisions::ArmLink;
use crate::engine::types::GeneratorKind;
use crate::engine::types::{BoxedId, FuncIdentity, Idx, func_tag};
use perry_input::builtin::{BoxedBuiltin, Builtin, BuiltinKey, Constant, Home, Homes};
use perry_input::services::Runtime;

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
        env: Option<FuncIdentity>,
    ) -> Result<Value> {
        let spec = self.definitions.plan;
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
        let Some(function) = self.definitions.named.get(&id).and_then(Signature::source) else {
            return Ok(None);
        };
        let spec = self.definitions.plan;
        let name = &spec.templates[function.template].name;
        let call = match (perry_input::names::runtime_member(name), args) {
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
                    let (_, arm) = spec.instances.boxed_arm(id)?;
                    b.call_instance(ctx, arm.target, &[receiver])?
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
                let packed = b
                    .mir
                    .emit_value(ArrayNewOp::new(ctx, JsonType::get(ctx).into(), args), ctx);
                b.dispatch_packed(ctx, callee, packed, Invocation::Call(Some(receiver)))
            },
        )
        .map(Some)
    }

    pub(super) fn builtin_slot(&mut self, ctx: &mut Context, arm: BoxedId) -> Result<Value> {
        self.mir.named_global_slot(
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
        let spec = self.definitions.plan;
        let kind = if builtin.home == Home::Global {
            let (_, arm) = spec.instances.boxed_arm(id)?;
            let call = match arm.link {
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
            self.mir.store(ctx, slot, value);
        }
        Ok(value)
    }

    pub(super) fn initialize_function_meta(&mut self, ctx: &mut Context) {
        let spec = self.definitions.plan;
        if !spec.installs_function_meta() {
            return;
        }
        let entry = |length: usize, name: &str| perry_mir::CallableInfo {
            length: length as u32,
            name: spec
                .flags
                .observes(Observation::FunctionName)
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
        self.mir
            .emit(perry_mir::InstallCallableMetaOp::new(ctx, meta), ctx);
    }

    pub(super) fn load_initialized(&mut self, ctx: &mut Context, slot: Value) -> Result<Value> {
        let load = perry_mir::GlobalLoadOp::initialized(ctx, slot).to_diag(ctx)?;
        Ok(self.mir.emit_value(load, ctx))
    }

    pub(super) fn cached_json(
        &mut self,
        ctx: &mut Context,
        name: String,
        create: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
    ) -> Result<Value> {
        let ty = JsonType::get(ctx).into();
        let slot = self.mir.named_global_slot(ctx, name, ty)?;
        let ready = self
            .mir
            .emit_value(perry_mir::GlobalInitializedOp::new(ctx, slot), ctx);
        self.choose(
            ctx,
            ty,
            ready,
            |b, ctx| b.load_initialized(ctx, slot),
            |b, ctx| {
                let value = create(b, ctx)?;
                b.mir.store(ctx, slot, value);
                Ok(value)
            },
        )
    }

    pub(super) fn initialize_builtins(&mut self, ctx: &mut Context) -> Result<()> {
        if !self.definitions.plan.initializes_builtins() {
            return Ok(());
        }
        let slot = self.mir.named_global_slot(
            ctx,
            "intrinsic_prototypes".into(),
            JsonType::get(ctx).into(),
        )?;
        let ready = self
            .mir
            .emit_value(perry_mir::GlobalInitializedOp::new(ctx, slot), ctx);
        let install = self.mir.new_block(ctx, "install_builtins");
        let done = self.mir.new_block(ctx, "builtins_ready");
        self.mir.branch(ctx, ready, done, install);
        self.mir.switch_to(install);
        let registry = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        self.install_builtins(ctx, registry)?;
        self.mir.store(ctx, slot, registry);
        self.mir.jump(ctx, done);
        self.mir.switch_to(done);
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
        let name = self.mir.string(ctx, home.name());
        Some(self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]))
    }

    fn install_builtins(&mut self, ctx: &mut Context, registry: Value) -> Result<()> {
        let spec = self.definitions.plan;
        let global = self.intrinsic(ctx, Intrinsic::JsonInstallPrototypes, vec![registry]);
        let slot = self
            .mir
            .named_global_slot(ctx, "globalThis".into(), global.get_type(ctx))?;
        self.mir.store(ctx, slot, global);
        let mut install_to_string_tags = spec.flags.observes(Observation::ToStringTag);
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
            let key = self.mir.string(ctx, home.name());
            let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
            self.define_member(ctx, global, key, object, None, 0);
            statics.insert(home.name(), object);
        }
        let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        let mut getter = ("", absent);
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
                self.mir.number(ctx, number)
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
                    let name = self.mir.string(ctx, builtin.key.name());
                    let prototype =
                        self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                    if arm.is_some() {
                        let key = self.mir.string(ctx, "prototype");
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
                    key => self.mir.string(ctx, key.name()),
                };
                let accessor = perry_mir::property_flags::ACCESSOR;
                let (value, setter, flags) = match (key, builtin.data()) {
                    (BuiltinKey::Setter(name), _) => {
                        let read = if getter.0 == name { getter.1 } else { absent };
                        (read, Some(value), accessor)
                    }
                    _ if key.is_getter() => {
                        getter = (key.name(), value);
                        (value, None, accessor)
                    }
                    (_, Some(constant)) => (value, None, constant.flags()),
                    (_, None) => (value, None, 0),
                };
                self.define_member(ctx, object, name, value, setter, flags);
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
                let tag = self.mir.string(ctx, home.name().trim_matches('%'));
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
        if self
            .runtime_target(Runtime::InstallObjectAccessors)
            .is_some()
        {
            let name = self.mir.string(ctx, Home::ObjectPrototype.name());
            let holder = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
            self.runtime_call(ctx, Runtime::InstallObjectAccessors, &[holder])?;
        }
        // A global slot keeps the pair alive; the runtime holds the same pointer.
        if let Some(pair) = self.runtime_call(ctx, Runtime::StackAccessors, &[])? {
            let slot = self.mir.named_global_slot(
                ctx,
                "error_stack_accessors".into(),
                pair.get_type(ctx),
            )?;
            self.mir.store(ctx, slot, pair);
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
        let index = self.mir.i32(ctx, index as u64);
        let read = ArrayGetOp::new(ctx, packed, index).to_diag(ctx)?;
        let item = self.mir.emit_value(read, ctx);
        self.box_json(ctx, item)
    }

    fn write_resume_cell(&mut self, ctx: &mut Context, cell: Value, value: Value) -> Result<()> {
        let ty = self.record_field(ctx, cell, "v")?.get_type(ctx);
        let value = self.fit(ctx, value, ty)?;
        self.mir
            .emit(FieldSetOp::private(ctx, cell, "v".into(), value), ctx);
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
        let ready = self.mir.new_block(ctx, "ready");
        self.mir.branch(ctx, running, request.reentry, ready);
        self.mir.switch_to(ready);
        let next = request.next;
        let completed = self.mir.new_block(ctx, "completed");
        let resume = self.mir.new_block(ctx, "resume");
        let check = self.mir.new_block(ctx, "check_resume");
        let ended = self.record_field(ctx, done, "v")?;
        let ended = self.truthy(ctx, ended)?;
        self.mir.branch(ctx, ended, completed, check);
        self.mir.switch_to(check);
        if next_only {
            self.mir.branch(ctx, next, resume, completed);
        } else {
            let abrupt = self.mir.new_block(ctx, "abrupt");
            self.mir.branch(ctx, next, resume, abrupt);
            self.mir.switch_to(abrupt);
            let state = self.record_field(ctx, state, "v")?;
            let state = self.require_number(ctx, state)?;
            let zero = self.mir.number(ctx, 0.0);
            let initial = self.mir.compare(ctx, CompareKind::Eq, state, zero);
            self.mir.branch(ctx, initial, completed, resume);
        }
        self.mir.switch_to(completed);
        let yes = self.mir.boolean(ctx, true);
        self.write_resume_cell(ctx, done, yes)?;
        self.mir.jump(ctx, request.complete);
        self.mir.switch_to(resume);
        let yes = self.mir.boolean(ctx, true);
        self.write_resume_cell(ctx, executing, yes)?;
        let body = self.mir.enter_case(ctx, next);
        self.write_resume_cell(ctx, sent, request.argument)?;
        self.mir.jump(ctx, body);
        self.mir.switch_to(body);
        Ok(())
    }

    pub(super) fn call_resume(
        &mut self,
        ctx: &mut Context,
        signature: &'s Signature<'s>,
        frame: Value,
        index: Value,
        mode: Value,
        sent: Value,
    ) -> Result<Value> {
        self.emit_signature_call(ctx, signature, vec![frame, index, mode, sent], None)?
            .ok_or_else(|| internal!("missing generator result"))
    }

    pub(super) fn generator_resume_body(
        &mut self,
        ctx: &mut Context,
        args: &[Value],
    ) -> Result<()> {
        let &[callee, index, mode, arg] = args else {
            bail_internal!("invalid generator resume signature");
        };
        let spec = self.definitions.plan;
        let next = self
            .mir
            .number(ctx, f64::from(GeneratorRequest::Next as i32));
        let next = self.mir.compare(ctx, CompareKind::Eq, mode, next);
        let entry = self.mir.block;
        let request = Resume {
            next,
            argument: arg,
            reentry: self.mir.new_block(ctx, "reentry"),
            complete: self.mir.new_block(ctx, "complete"),
        };
        let invalid = self.mir.new_block(ctx, "invalid_generator");
        let mut targets = vec![invalid];
        for arm in spec.instances.boxed.values() {
            let view = &spec.templates[arm.identity.template];
            let Some(controls) = view.generator_controls else {
                targets.push(invalid);
                continue;
            };
            let block = self.mir.new_block(ctx, "resume_generator");
            targets.push(block);
            self.mir.switch_to(block);
            self.runtime_arm = Some(arm.target);
            let layout = self.shapes.environment(arm.identity)?;
            let env = self.mir.emit_value(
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
            let signature = self.definitions.solved.instance(arm.target)?;
            let inputs = std::iter::once(env)
                .chain((!view.next_only()).then_some(mode))
                .chain([arg]);
            let result = self.call_values(ctx, signature, inputs)?;
            if !self.mir.terminated(ctx) {
                let result = match result {
                    Some(result) => self.box_json(ctx, result)?,
                    None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                };
                let no = self.mir.boolean(ctx, false);
                self.write_resume_cell(ctx, cells[3], no)?;
                self.mir.emit(ReturnOp::new(ctx, vec![result]), ctx);
            }
        }
        self.runtime_arm = None;
        self.mir.switch_to(entry);
        self.mir
            .emit(perry_mir::BrTableOp::new(ctx, index, targets, invalid), ctx);
        self.mir.switch_to(invalid);
        self.raise_non_callable(ctx);
        self.mir.switch_to(request.reentry);
        self.raise_error(ctx, ErrorKind::TypeError, "Generator is already executing");
        self.mir.switch_to(request.complete);
        let throw = self
            .mir
            .number(ctx, f64::from(GeneratorRequest::Throw as i32));
        let throws = self.mir.compare(ctx, CompareKind::Eq, mode, throw);
        let returns = self.mir.enter_case(ctx, throws);
        let reason = self.rejection_reason(ctx, arg, None)?;
        self.raise_reason(ctx, reason);
        self.mir.switch_to(returns);
        let value = self.choose(
            ctx,
            arg.get_type(ctx),
            next,
            |b, ctx| Ok(b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
            |_, _| Ok(arg),
        )?;
        let yes = self.mir.boolean(ctx, true);
        let result = self.intrinsic(ctx, Intrinsic::JsonIteratorResult, vec![value, yes]);
        self.mir.emit(ReturnOp::new(ctx, vec![result]), ctx);
        Ok(())
    }

    fn require_receiver(
        &mut self,
        ctx: &mut Context,
        receiver: Value,
        (home, key): (Home, BuiltinKey),
    ) -> Result<()> {
        let accepted = self.mir.new_block(ctx, "receiver");
        let rejected = self.mir.new_block(ctx, "incompatible_receiver");
        if home == Home::TypedArrayPrototype {
            let valid = self.intrinsic(ctx, Intrinsic::JsonIsTypedArray, vec![receiver]);
            self.mir.branch(ctx, valid, accepted, rejected);
            self.mir.switch_to(rejected);
            self.raise_error(ctx, ErrorKind::TypeError, "this is not a typed array.");
        } else {
            let brand = self.mir.string(ctx, home.name());
            let valid = self.intrinsic(ctx, Intrinsic::JsonHasBrand, vec![receiver, brand]);
            self.mir.branch(ctx, valid, accepted, rejected);
            self.mir.switch_to(rejected);
            let get = if matches!(key, BuiltinKey::Getter(_)) {
                "get "
            } else {
                ""
            };
            let member = self.mir.string(
                ctx,
                &format!("{get}{}.prototype.{}", home.name(), key.name()),
            );
            self.runtime_call(ctx, Runtime::IncompatibleReceiver, &[receiver, member])?;
        }
        if !self.mir.terminated(ctx) {
            let undefined = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
            self.mir.emit(ReturnOp::new(ctx, vec![undefined]), ctx);
        }
        self.mir.switch_to(accepted);
        Ok(())
    }

    pub(super) fn boxed_dispatch(&mut self, ctx: &mut Context, args: &[Value]) -> Result<()> {
        let arms = &self.definitions.plan.instances.boxed;
        let &[callee, this, packed, construct] = args else {
            bail_internal!("invalid boxed dispatcher signature");
        };
        let (callee, this, packed) = if self.definitions.plan.builtins.iter().any(|entry| {
            entry.arm.is_some()
                && entry.builtin.action == BoxedBuiltin::Script(perry_input::builtin::FUNCTION_BIND)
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
        let argc = self.mir.array_length(ctx, packed);
        let index = self.intrinsic(ctx, Intrinsic::JsonFunctionIndex, vec![callee, construct]);
        let entry = self.mir.block;
        let mut targets = Vec::with_capacity(arms.len() + 1);
        let empty = self.mir.new_block(ctx, "function_prototype");
        self.mir.switch_to(empty);
        let undefined = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        self.mir.emit(ReturnOp::new(ctx, vec![undefined]), ctx);
        targets.push(empty);
        let mut frame = None;
        for &arm in arms.values() {
            let view = &self.definitions.plan.templates[arm.identity.template];
            if view.generator_controls.is_some() {
                targets.push(*frame.get_or_insert_with(|| self.mir.new_block(ctx, "boxed_resume")));
                continue;
            }
            let block = self.mir.new_block(ctx, "boxed_arm");
            targets.push(block);
            self.mir.switch_to(block);
            if let TemplateKind::Builtin(builtin) = view.kind
                && !matches!(builtin.action, BoxedBuiltin::Script(_))
            {
                self.runtime_arm = Some(arm.target);
                let value = self.boxed_builtin(ctx, builtin, this, packed);
                self.runtime_arm = None;
                let result = self.box_json(ctx, value?)?;
                self.mir.emit(ReturnOp::new(ctx, vec![result]), ctx);
                continue;
            }
            self.runtime_arm = Some(arm.target);
            let mut values = Vec::new();
            if let Some(ty) = self.shapes.callable_environment(arm.identity) {
                values.push(
                    self.mir
                        .emit_value(perry_mir::CallableEnvironmentOp::new(ctx, callee, ty), ctx),
                );
            }
            let signature = self.definitions.solved.instance(arm.target)?;
            if let TemplateKind::Builtin(builtin) = view.kind
                && let Some(home) = builtin.receiver()
            {
                self.require_receiver(ctx, this, (home, builtin.key))?;
            }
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
                if let signature::Parameter::Arguments(_, usage) = param.origin {
                    values.push(match usage {
                        ArgumentsUse::Count(_) => argc,
                        ArgumentsUse::Object(_) => self.argument_object(ctx, packed)?,
                    });
                    continue;
                }
                if param.class_capture() {
                    let env = self.function_environment(ctx, callee);
                    let value = if let signature::Parameter::Capture(_, index) = param.origin {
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
                    let pos = self.mir.number(ctx, index as f64);
                    let items = self.slice_between(ctx, packed, pos, argc, Some(element))?;
                    self.fit(ctx, items, param.binding.carrier)?
                } else {
                    let arg = self.packed_argument(ctx, packed, index)?;
                    self.fit(ctx, arg, param.binding.carrier)?
                };
                values.push(value);
            }
            let result = self.emit_signature_call(ctx, signature, values, None)?;
            if !self.mir.terminated(ctx) {
                let result = match result {
                    Some(value) => self.box_json(ctx, value)?,
                    None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                };
                self.mir.emit(ReturnOp::new(ctx, vec![result]), ctx);
            }
        }
        self.runtime_arm = None;
        if let Some(frame) = frame {
            self.mir.switch_to(frame);
            let mode = self.packed_argument(ctx, packed, 0)?;
            let number = FP64Type::get(ctx).into();
            let mode = self.decode_json(ctx, mode, number)?;
            // The private resume ABI supplies an i32 operation even through the async queue.
            let request = IntegerType::get(ctx, 32, Signedness::Signed);
            let mode = self.mir.wrap_integer(ctx, mode, request, number);
            let arg = self.packed_argument(ctx, packed, 1)?;
            let resume = self
                .definitions
                .solved
                .helper(crate::engine::decisions::HelperId::Resume)?;
            let value = self.call_resume(ctx, resume, callee, index, mode, arg)?;
            self.mir.emit(ReturnOp::new(ctx, vec![value]), ctx);
        }
        let default = self.mir.new_block(ctx, "invalid_callee");
        self.mir.switch_to(entry);
        self.mir
            .emit(perry_mir::BrTableOp::new(ctx, index, targets, default), ctx);
        self.mir.switch_to(default);
        self.raise_non_callable(ctx);
        Ok(())
    }

    pub(super) fn dispatch_body(
        &mut self,
        ctx: &mut Context,
        dispatch: crate::engine::decisions::Dispatcher,
        parameters: signature::CallParameters<'_, '_>,
        args: &[Value],
    ) -> Result<()> {
        let plans = &self.definitions.plan.instances;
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
            let absent = self.absence_match(ctx, callee, Absence::Both)?;
            let next = self.mir.enter_case(ctx, absent);
            self.raise_non_callable(ctx);
            self.mir.switch_to(next);
        }
        let callee = self.defined(ctx, callee)?;
        let mut arms = arms.iter().peekable();
        while let Some(arm) = arms.next() {
            let (next, env) =
                self.callable_arm(ctx, callee, arm.identity, arms.peek().is_some())?;
            let prefix = env.into_iter().chain(receiver.filter(|_| arm.receiver));
            // The spread starts at its source position after the arm's implicit parameters.
            let start = prefix.clone().count();
            let inputs = prefix.enumerate().chain(
                positions
                    .clone()
                    .map(|pos| start + pos)
                    .zip(args.iter().copied()),
            );
            let signature = self.definitions.solved.instance(arm.target)?;
            let values = self.bind_arguments(ctx, signature, 0, inputs, [], Some(forwarded))?;
            let value = self.emit_signature_call(ctx, signature, values, None)?;
            let result = value.map(|value| self.adopt(ctx, value)).transpose()?;
            let values = match (self.result, result) {
                (Some(binding), Some(value)) => vec![self.fit_binding(ctx, value, binding)?],
                _ => self.implicit_results(ctx),
            };
            self.mir.emit(ReturnOp::new(ctx, values), ctx);
            if let Some(next) = next {
                self.mir.switch_to(next);
            }
        }
        Ok(())
    }

    pub(super) fn raise_non_callable(&mut self, ctx: &mut Context) -> Value {
        self.raise_error(ctx, ErrorKind::TypeError, "callee is not a function")
    }

    pub(super) fn never_value(&mut self, ctx: &mut Context) -> Value {
        self.mir
            .emit_value(UndefOp::new(ctx, NeverType::get(ctx).into()), ctx)
    }

    pub(super) fn function_value(
        &mut self,
        ctx: &mut Context,
        identity: FuncIdentity,
        payload: Option<Value>,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let tag = func_tag(identity);
        let payload = payload.unwrap_or_else(|| self.mir.boolean(ctx, true));
        let fields = vec![(tag, payload.get_type(ctx))];
        let record = (self.shapes).mir_record(ctx, RecordKind::Callable, fields)?;
        let value = self
            .mir
            .emit_value(AllocOp::new(ctx, record, vec![payload]), ctx);
        match expected.filter(|&ty| {
            perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))
                .is_some_and(|r| r.deref(ctx).kind() == RecordKind::Callable)
        }) {
            Some(target) => self.fit(ctx, value, target),
            None => Ok(value),
        }
    }

    pub(super) fn callable_arm(
        &mut self,
        ctx: &mut Context,
        callee: Value,
        identity: FuncIdentity,
        guarded: bool,
    ) -> Result<(Option<Ptr<BasicBlock>>, Option<Value>)> {
        let field = func_tag(identity);
        let next = if guarded {
            let present = FieldPresentOp::new(ctx, callee, field.clone()).to_diag(ctx)?;
            let test = self.mir.emit_value(present, ctx);
            Some(self.mir.enter_case(ctx, test))
        } else {
            None
        };
        let env = if self.shapes.callable_environment(identity).is_some() {
            let env = self.record_field(ctx, callee, &field)?;
            Some(self.defined(ctx, env)?)
        } else {
            None
        };
        Ok((next, env))
    }
}
