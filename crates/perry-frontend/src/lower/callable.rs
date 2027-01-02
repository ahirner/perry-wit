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
        signature: &'s Signature<'s>,
        inputs: impl Iterator<Item = Value>,
    ) -> Result<Option<Value>> {
        self.invoke_arguments(signature, inputs, Arguments::Plain(&[]), None)
    }

    /// A dynamic `FUNCTION` for a boxed arm. Each evaluation of a function expression creates
    /// one; a module function is created once and cached, as it has one identity.
    pub(super) fn boxed_function(
        &mut self,
        arm: BoxedId,
        env: Option<FuncIdentity>,
    ) -> Result<Value> {
        let spec = self.definitions.plan;
        let (_, dispatch) = spec.instances.boxed_arm(arm)?;
        let template = &spec.templates[dispatch.identity.template];
        if matches!(template.kind, TemplateKind::Builtin(_)) {
            let slot = self.builtin_slot(arm)?;
            return self.load_initialized(slot);
        }
        let kind = u64::from(template.constructible);
        let create = |b: &mut Self| {
            let env = match env {
                Some(value) => b.closure_environment(value)?,
                None => b.intrinsic(Intrinsic::JsonUndefined, vec![]),
            };
            b.new_function(arm, env, kind, None)
        };
        if !template.kind.shared_function() {
            return create(self);
        }
        self.cached_json(format!("boxed_{}", arm.index()), create)
    }

    pub(super) fn iterator_invocation(
        &mut self,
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
        let args = self.dynamic_arguments(args)?;
        let receiver = self.box_json(receiver)?;
        let argument = args.first().copied();
        let slot = self.builtin_slot(id)?;
        let original = self.load_initialized(slot)?;
        let same = self.intrinsic(Intrinsic::JsonStrictEqual, vec![callee, original]);
        self.choose(
            JsonType::get(self.ctx).into(),
            same,
            |b| match call {
                IteratorCall::Open => {
                    let (_, arm) = spec.instances.boxed_arm(id)?;
                    b.call_instance(arm.target, &[receiver])?
                        .ok_or_else(|| internal!("missing iterator receiver"))
                }
                IteratorCall::Next => {
                    let first =
                        argument.unwrap_or_else(|| b.intrinsic(Intrinsic::JsonUndefined, vec![]));
                    b.resume_generator(GeneratorKind::Sync, GeneratorRequest::Next, receiver, first)
                }
            },
            |b| {
                let packed = b.mir.emit_value(
                    ArrayNewOp::new(b.ctx, JsonType::get(b.ctx).into(), args),
                    b.ctx,
                );
                b.dispatch_packed(callee, packed, Invocation::Call(Some(receiver)))
            },
        )
        .map(Some)
    }

    pub(super) fn builtin_slot(&mut self, arm: BoxedId) -> Result<Value> {
        self.mir.named_global_slot(
            self.ctx,
            format!("builtin_{}", arm.index()),
            JsonType::get(self.ctx).into(),
        )
    }

    fn builtin_function(&mut self, id: BoxedId, builtin: &Builtin) -> Result<Value> {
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
        let env = self.intrinsic(Intrinsic::JsonUndefined, vec![]);
        let value = self.new_function(id, env, kind, None)?;
        if spec.instances.builtin_value_reads.contains(id.index())
            || IteratorCall::builtin(builtin).is_some()
        {
            let slot = self.builtin_slot(id)?;
            self.mir.store(self.ctx, slot, value);
        }
        Ok(value)
    }

    pub(super) fn initialize_function_meta(&mut self) {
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
        self.mir.emit(
            perry_mir::InstallCallableMetaOp::new(self.ctx, meta),
            self.ctx,
        );
    }

    pub(super) fn load_initialized(&mut self, slot: Value) -> Result<Value> {
        let load = perry_mir::GlobalLoadOp::initialized(self.ctx, slot).to_diag(self.ctx)?;
        Ok(self.mir.emit_value(load, self.ctx))
    }

    pub(super) fn cached_json(
        &mut self,
        name: String,
        create: impl FnOnce(&mut Self) -> Result<Value>,
    ) -> Result<Value> {
        let ty = JsonType::get(self.ctx).into();
        let slot = self.mir.named_global_slot(self.ctx, name, ty)?;
        let ready = self.mir.emit_value(
            perry_mir::GlobalInitializedOp::new(self.ctx, slot),
            self.ctx,
        );
        self.choose(
            ty,
            ready,
            |b| b.load_initialized(slot),
            |b| {
                let value = create(b)?;
                b.mir.store(b.ctx, slot, value);
                Ok(value)
            },
        )
    }

    pub(super) fn initialize_builtins(&mut self) -> Result<()> {
        if !self.definitions.plan.initializes_builtins() {
            return Ok(());
        }
        let slot = self.mir.named_global_slot(
            self.ctx,
            "intrinsic_prototypes".into(),
            JsonType::get(self.ctx).into(),
        )?;
        let ready = self.mir.emit_value(
            perry_mir::GlobalInitializedOp::new(self.ctx, slot),
            self.ctx,
        );
        let install = self.mir.new_block(self.ctx, "install_builtins");
        let done = self.mir.new_block(self.ctx, "builtins_ready");
        self.mir.branch(self.ctx, ready, done, install);
        self.mir.switch_to(install);
        let registry = self.intrinsic(Intrinsic::JsonObject, vec![]);
        self.install_builtins(registry)?;
        self.mir.store(self.ctx, slot, registry);
        self.mir.jump(self.ctx, done);
        self.mir.switch_to(done);
        Ok(())
    }

    /// A borrowed static can be live without its constructor.
    fn builtin_object(
        &mut self,
        home: Home,
        statics: &std::collections::HashMap<&str, Value>,
    ) -> Option<Value> {
        if home == Home::Global || home.is_static() {
            return statics.get(home.name()).copied();
        }
        let name = self.mir.string(self.ctx, home.name());
        Some(self.intrinsic(Intrinsic::JsonBuiltinPrototype, vec![name]))
    }

    fn install_builtins(&mut self, registry: Value) -> Result<()> {
        let spec = self.definitions.plan;
        let global = self.intrinsic(Intrinsic::JsonInstallPrototypes, vec![registry]);
        let slot =
            self.mir
                .named_global_slot(self.ctx, "globalThis".into(), global.get_type(self.ctx))?;
        self.mir.store(self.ctx, slot, global);
        let mut install_to_string_tags = spec.flags.installs_to_string_tags();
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
            let key = self.mir.string(self.ctx, home.name());
            let object = self.intrinsic(Intrinsic::JsonObject, vec![]);
            self.define_member(global, key, object, None, 0);
            statics.insert(home.name(), object);
        }
        let absent = self.intrinsic(Intrinsic::JsonUndefined, vec![]);
        let mut getter = ("", absent);
        for &crate::engine::InstalledBuiltin { builtin, arm } in &spec.builtins {
            let value = if let Some(id) = arm {
                let value = self.builtin_function(id, builtin)?;
                if builtin.home == Home::Global {
                    if let Some(parent) = builtin.parent() {
                        let base = statics.get(parent).ok_or_else(|| {
                            internal!("built-in `{parent}` is not boxed with its child")
                        })?;
                        self.intrinsic_void(VoidIntrinsic::JsonLinkPrototype, vec![value, *base]);
                    }
                    statics.insert(builtin.key.name(), value);
                }
                value
            } else if let Some(number) = builtin.data().and_then(Constant::number) {
                self.mir.number(self.ctx, number)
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
                    let name = self.mir.string(self.ctx, builtin.key.name());
                    let prototype = self.intrinsic(Intrinsic::JsonBuiltinPrototype, vec![name]);
                    if arm.is_some() {
                        let key = self.mir.string(self.ctx, "prototype");
                        self.define_member(
                            value,
                            key,
                            prototype,
                            None,
                            perry_mir::property_flags::PERMANENT,
                        );
                    }
                    prototype
                } else if let Some(object) = self.builtin_object(home, &statics) {
                    object
                } else {
                    continue;
                };
                let name = match key {
                    BuiltinKey::Symbol(symbol) | BuiltinKey::SymbolGetter(symbol) => {
                        self.well_known_symbol(symbol)?
                    }
                    key => self.mir.string(self.ctx, key.name()),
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
                self.define_member(object, name, value, setter, flags);
            }
        }
        if install_to_string_tags {
            let sym = self.well_known_symbol("toStringTag")?;
            let getter = typed_array_tag_getter
                .unwrap_or_else(|| self.intrinsic(Intrinsic::JsonUndefined, vec![]));
            self.intrinsic_void(VoidIntrinsic::JsonInstallToStringTag, vec![sym, getter]);
            for &home in Home::ALL {
                if !home.tagged() || !spec.flags.homes.intersects(Homes::of(&[home])) {
                    continue;
                }
                let Some(proto) = self.builtin_object(home, &statics) else {
                    continue;
                };
                let tag = self.mir.string(self.ctx, home.name().trim_matches('%'));
                self.define_member(proto, sym, tag, None, perry_mir::property_flags::READ_ONLY);
            }
        }
        if self
            .runtime_target(Runtime::InstallObjectAccessors)
            .is_some()
        {
            let name = self.mir.string(self.ctx, Home::ObjectPrototype.name());
            let holder = self.intrinsic(Intrinsic::JsonBuiltinPrototype, vec![name]);
            self.runtime_call(Runtime::InstallObjectAccessors, &[holder])?;
        }
        if let Some(pair) = self.runtime_call(Runtime::StackAccessors, &[])? {
            // The runtime retains the boxed pair, so the global must root that same view.
            let pair = self.json_argument(pair);
            let slot = self.mir.named_global_slot(
                self.ctx,
                "error_stack_accessors".into(),
                pair.get_type(self.ctx),
            )?;
            self.mir.store(self.ctx, slot, pair);
            self.intrinsic_void(VoidIntrinsic::JsonInstallStackAccessors, vec![pair]);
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
                let members = self.intrinsic(Intrinsic::JsonOverrideMembers, vec![]);
                self.call_instance(target, &[members])?
            }
            None => None,
        };
        let overrides =
            overrides.unwrap_or_else(|| self.intrinsic(Intrinsic::JsonUndefined, vec![]));
        self.intrinsic_void(VoidIntrinsic::JsonFreezeIntrinsics, vec![global, overrides]);
        Ok(())
    }

    pub(super) fn packed_argument(&mut self, packed: Value, index: usize) -> Result<Value> {
        let index = self.mir.i32(self.ctx, index as u64);
        let read = ArrayGetOp::new(self.ctx, packed, index).to_diag(self.ctx)?;
        let item = self.mir.emit_value(read, self.ctx);
        self.box_json(item)
    }

    fn write_resume_cell(&mut self, cell: Value, value: Value) -> Result<()> {
        let ty = self.record_field(cell, "v")?.get_type(self.ctx);
        let value = self.fit(value, ty)?;
        self.mir.emit(
            FieldSetOp::private(self.ctx, cell, "v".into(), value),
            self.ctx,
        );
        Ok(())
    }

    fn enter_generator(
        &mut self,
        cells: [Value; 4],
        request: Resume,
        next_only: bool,
    ) -> Result<()> {
        let [state, done, sent, executing] = cells;
        let running = self.record_field(executing, "v")?;
        let running = self.truthy(running)?;
        let ready = self.mir.new_block(self.ctx, "ready");
        self.mir.branch(self.ctx, running, request.reentry, ready);
        self.mir.switch_to(ready);
        let next = request.next;
        let completed = self.mir.new_block(self.ctx, "completed");
        let resume = self.mir.new_block(self.ctx, "resume");
        let check = self.mir.new_block(self.ctx, "check_resume");
        let ended = self.record_field(done, "v")?;
        let ended = self.truthy(ended)?;
        self.mir.branch(self.ctx, ended, completed, check);
        self.mir.switch_to(check);
        if next_only {
            self.mir.branch(self.ctx, next, resume, completed);
        } else {
            let abrupt = self.mir.new_block(self.ctx, "abrupt");
            self.mir.branch(self.ctx, next, resume, abrupt);
            self.mir.switch_to(abrupt);
            let state = self.record_field(state, "v")?;
            let state = self.require_number(state)?;
            let zero = self.mir.number(self.ctx, 0.0);
            let initial = self.mir.compare(self.ctx, CompareKind::Eq, state, zero);
            self.mir.branch(self.ctx, initial, completed, resume);
        }
        self.mir.switch_to(completed);
        let yes = self.mir.boolean(self.ctx, true);
        self.write_resume_cell(done, yes)?;
        self.mir.jump(self.ctx, request.complete);
        self.mir.switch_to(resume);
        let yes = self.mir.boolean(self.ctx, true);
        self.write_resume_cell(executing, yes)?;
        let body = self.mir.enter_case(self.ctx, next);
        self.write_resume_cell(sent, request.argument)?;
        self.mir.jump(self.ctx, body);
        self.mir.switch_to(body);
        Ok(())
    }

    pub(super) fn call_resume(
        &mut self,
        signature: &'s Signature<'s>,
        frame: Value,
        index: Value,
        mode: Value,
        sent: Value,
    ) -> Result<Value> {
        self.emit_signature_call(signature, vec![frame, index, mode, sent], None)?
            .ok_or_else(|| internal!("missing generator result"))
    }

    pub(super) fn generator_resume_body(&mut self, args: &[Value]) -> Result<()> {
        let &[callee, index, mode, arg] = args else {
            bail_internal!("invalid generator resume signature");
        };
        let spec = self.definitions.plan;
        let next = self
            .mir
            .number(self.ctx, f64::from(GeneratorRequest::Next as i32));
        let next = self.mir.compare(self.ctx, CompareKind::Eq, mode, next);
        let entry = self.mir.block;
        let request = Resume {
            next,
            argument: arg,
            reentry: self.mir.new_block(self.ctx, "reentry"),
            complete: self.mir.new_block(self.ctx, "complete"),
        };
        let invalid = self.mir.new_block(self.ctx, "invalid_generator");
        let mut targets = vec![invalid];
        for arm in spec.instances.boxed.values() {
            let view = &spec.templates[arm.identity.template];
            let Some(controls) = view.generator_controls else {
                targets.push(invalid);
                continue;
            };
            let block = self.mir.new_block(self.ctx, "resume_generator");
            targets.push(block);
            self.mir.switch_to(block);
            self.runtime_arm = Some(arm.target);
            let layout = self.shapes.environment(arm.identity)?;
            let env = self.mir.emit_value(
                perry_mir::CallableEnvironmentOp::new(self.ctx, callee, layout.record.into()),
                self.ctx,
            );
            let fields = &spec.instances.environment_fields[layout.fields];
            let mut cells = [env; 4];
            for (slot, id) in cells.iter_mut().zip(controls) {
                let position = fields.iter().position(|field| matches!(field,
                    crate::engine::EnvironmentField::Capture { local, cell: true, .. } if *local == id))
                    .ok_or_else(|| internal!("missing generator control cell"))?;
                *slot = self.capture_field(env, position)?;
            }
            self.enter_generator(cells, request, view.next_only())?;
            let signature = self.definitions.solved.instance(arm.target)?;
            let inputs = std::iter::once(env)
                .chain((!view.next_only()).then_some(mode))
                .chain([arg]);
            let result = self.call_values(signature, inputs)?;
            if !self.mir.terminated(self.ctx) {
                let result = match result {
                    Some(result) => self.box_json(result)?,
                    None => self.intrinsic(Intrinsic::JsonUndefined, vec![]),
                };
                let no = self.mir.boolean(self.ctx, false);
                self.write_resume_cell(cells[3], no)?;
                self.mir
                    .emit(ReturnOp::new(self.ctx, vec![result]), self.ctx);
            }
        }
        self.runtime_arm = None;
        self.mir.switch_to(entry);
        self.mir.emit(
            perry_mir::BrTableOp::new(self.ctx, index, targets, invalid),
            self.ctx,
        );
        self.mir.switch_to(invalid);
        self.raise_non_callable();
        self.mir.switch_to(request.reentry);
        self.raise_error(ErrorKind::TypeError, "Generator is already executing");
        self.mir.switch_to(request.complete);
        let throw = self
            .mir
            .number(self.ctx, f64::from(GeneratorRequest::Throw as i32));
        let throws = self.mir.compare(self.ctx, CompareKind::Eq, mode, throw);
        let returns = self.mir.enter_case(self.ctx, throws);
        let reason = self.rejection_reason(arg, None)?;
        self.raise_reason(reason);
        self.mir.switch_to(returns);
        let value = self.choose(
            arg.get_type(self.ctx),
            next,
            |b| Ok(b.intrinsic(Intrinsic::JsonUndefined, vec![])),
            |_| Ok(arg),
        )?;
        let yes = self.mir.boolean(self.ctx, true);
        let result = self.intrinsic(Intrinsic::JsonIteratorResult, vec![value, yes]);
        self.mir
            .emit(ReturnOp::new(self.ctx, vec![result]), self.ctx);
        Ok(())
    }

    fn require_receiver(&mut self, receiver: Value, (home, key): (Home, BuiltinKey)) -> Result<()> {
        let accepted = self.mir.new_block(self.ctx, "receiver");
        let rejected = self.mir.new_block(self.ctx, "incompatible_receiver");
        if home == Home::TypedArrayPrototype {
            let valid = self.intrinsic(Intrinsic::JsonIsTypedArray, vec![receiver]);
            self.mir.branch(self.ctx, valid, accepted, rejected);
            self.mir.switch_to(rejected);
            self.raise_error(ErrorKind::TypeError, "this is not a typed array.");
        } else {
            let brand = self.mir.string(self.ctx, home.name());
            let valid = self.intrinsic(Intrinsic::JsonHasBrand, vec![receiver, brand]);
            self.mir.branch(self.ctx, valid, accepted, rejected);
            self.mir.switch_to(rejected);
            let get = if matches!(key, BuiltinKey::Getter(_)) {
                "get "
            } else {
                ""
            };
            let member = self.mir.string(
                self.ctx,
                &format!("{get}{}.prototype.{}", home.name(), key.name()),
            );
            self.runtime_call(Runtime::IncompatibleReceiver, &[receiver, member])?;
        }
        if !self.mir.terminated(self.ctx) {
            let undefined = self.intrinsic(Intrinsic::JsonUndefined, vec![]);
            self.mir
                .emit(ReturnOp::new(self.ctx, vec![undefined]), self.ctx);
        }
        self.mir.switch_to(accepted);
        Ok(())
    }

    pub(super) fn boxed_dispatch(&mut self, args: &[Value]) -> Result<()> {
        let arms = &self.definitions.plan.instances.boxed;
        let &[callee, this, packed, construct] = args else {
            bail_internal!("invalid boxed dispatcher signature");
        };
        let (callee, this, packed) = if self.definitions.plan.builtins.iter().any(|entry| {
            entry.arm.is_some()
                && entry.builtin.action == BoxedBuiltin::Script(perry_input::builtin::FUNCTION_BIND)
        }) {
            (
                self.intrinsic(Intrinsic::JsonFunctionTarget, vec![callee]),
                self.intrinsic(
                    Intrinsic::JsonFunctionReceiver,
                    vec![callee, this, construct],
                ),
                self.intrinsic(Intrinsic::JsonFunctionArguments, vec![callee, packed]),
            )
        } else {
            (callee, this, packed)
        };
        let argc = self.mir.array_length(self.ctx, packed);
        let index = self.intrinsic(Intrinsic::JsonFunctionIndex, vec![callee, construct]);
        let entry = self.mir.block;
        let mut targets = Vec::with_capacity(arms.len() + 1);
        let empty = self.mir.new_block(self.ctx, "function_prototype");
        self.mir.switch_to(empty);
        let undefined = self.intrinsic(Intrinsic::JsonUndefined, vec![]);
        self.mir
            .emit(ReturnOp::new(self.ctx, vec![undefined]), self.ctx);
        targets.push(empty);
        let mut frame = None;
        for &arm in arms.values() {
            let view = &self.definitions.plan.templates[arm.identity.template];
            if view.generator_controls.is_some() {
                targets.push(
                    *frame.get_or_insert_with(|| self.mir.new_block(self.ctx, "boxed_resume")),
                );
                continue;
            }
            let block = self.mir.new_block(self.ctx, "boxed_arm");
            targets.push(block);
            self.mir.switch_to(block);
            if let TemplateKind::Builtin(builtin) = view.kind
                && !matches!(builtin.action, BoxedBuiltin::Script(_))
            {
                self.runtime_arm = Some(arm.target);
                let value = self.boxed_builtin(builtin, this, packed);
                self.runtime_arm = None;
                let result = self.box_json(value?)?;
                self.mir
                    .emit(ReturnOp::new(self.ctx, vec![result]), self.ctx);
                continue;
            }
            self.runtime_arm = Some(arm.target);
            let mut values = Vec::new();
            if let Some(ty) = self.shapes.callable_environment(arm.identity) {
                values.push(self.mir.emit_value(
                    perry_mir::CallableEnvironmentOp::new(self.ctx, callee, ty),
                    self.ctx,
                ));
            }
            let signature = self.definitions.solved.instance(arm.target)?;
            if let TemplateKind::Builtin(builtin) = view.kind
                && let Some(home) = builtin.receiver()
            {
                self.require_receiver(this, (home, builtin.key))?;
            }
            if arm.receiver {
                let mut receiver = this;
                if matches!(signature.body, Body::Constructor(class, _) if class.runtime_parent() && class.declaration.constructor.is_none())
                {
                    let parent = self.intrinsic(Intrinsic::JsonGetPrototype, vec![callee]);
                    receiver = self.dispatch_packed(parent, packed, Invocation::Super(receiver))?;
                }
                values.push(receiver);
            }
            let prefix = values.len();
            for param in signature.params.iter().skip(prefix) {
                if let signature::Parameter::Arguments(_, usage) = param.origin {
                    values.push(match usage {
                        ArgumentsUse::Count(_) => argc,
                        ArgumentsUse::Object(_) => self.argument_object(packed)?,
                    });
                    continue;
                }
                if param.class_capture() {
                    let env = self.function_environment(callee);
                    let value = if let signature::Parameter::Capture(_, index) = param.origin {
                        self.json_get(env, &index.to_string())
                    } else {
                        env
                    };
                    values.push(self.fit(value, param.binding.carrier)?);
                    continue;
                }
                let Some(index) = param.position.checked_sub(prefix) else {
                    bail_internal!("a parameter at {} before the call prefix", param.position);
                };
                let value = if param.is_rest() {
                    let element = Self::rest_element_type(self.ctx, param.binding.carrier)?;
                    let pos = self.mir.number(self.ctx, index as f64);
                    let items = self.slice_between(packed, pos, argc, Some(element))?;
                    self.fit(items, param.binding.carrier)?
                } else {
                    let arg = self.packed_argument(packed, index)?;
                    self.fit(arg, param.binding.carrier)?
                };
                values.push(value);
            }
            let result = self.call_dispatched(signature, values)?;
            if !self.mir.terminated(self.ctx) {
                let result = match result {
                    Some(value) => self.box_json(value)?,
                    None => self.intrinsic(Intrinsic::JsonUndefined, vec![]),
                };
                self.mir
                    .emit(ReturnOp::new(self.ctx, vec![result]), self.ctx);
            }
        }
        self.runtime_arm = None;
        if let Some(frame) = frame {
            self.mir.switch_to(frame);
            let mode = self.packed_argument(packed, 0)?;
            let number = FP64Type::get(self.ctx).into();
            let mode = self.decode_json(mode, number)?;
            // The private resume ABI supplies an i32 operation even through the async queue.
            let request = IntegerType::get(self.ctx, 32, Signedness::Signed);
            let mode = self.mir.wrap_integer(self.ctx, mode, request, number);
            let arg = self.packed_argument(packed, 1)?;
            let resume = self
                .definitions
                .solved
                .helper(crate::engine::decisions::HelperId::Resume)?;
            let value = self.call_resume(resume, callee, index, mode, arg)?;
            self.mir
                .emit(ReturnOp::new(self.ctx, vec![value]), self.ctx);
        }
        let default = self.mir.new_block(self.ctx, "invalid_callee");
        self.mir.switch_to(entry);
        self.mir.emit(
            perry_mir::BrTableOp::new(self.ctx, index, targets, default),
            self.ctx,
        );
        self.mir.switch_to(default);
        self.raise_non_callable();
        Ok(())
    }

    pub(super) fn dispatch_body(
        &mut self,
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
        if self.is_optional(callee) {
            let absent = self.absence_match(callee, Absence::Both)?;
            let next = self.mir.enter_case(self.ctx, absent);
            self.raise_non_callable();
            self.mir.switch_to(next);
        }
        let callee = self.defined(callee)?;
        let mut arms = arms.iter().peekable();
        while let Some(arm) = arms.next() {
            let (next, env) = self.callable_arm(callee, arm.identity, arms.peek().is_some())?;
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
            let values = self.bind_arguments(signature, 0, inputs, [], Some(forwarded))?;
            let value = self.call_dispatched(signature, values)?;
            let result = value.map(|value| self.adopt(value)).transpose()?;
            let values = match (self.result, result) {
                (Some(binding), Some(value)) => vec![self.fit_binding(value, binding)?],
                _ => self.implicit_results(),
            };
            self.mir.emit(ReturnOp::new(self.ctx, values), self.ctx);
            if let Some(next) = next {
                self.mir.switch_to(next);
            }
        }
        Ok(())
    }

    /// The callers of a dispatcher do not know which function its callee returns.
    fn call_dispatched(
        &mut self,
        signature: &'s Signature<'s>,
        values: Vec<Value>,
    ) -> Result<Option<Value>> {
        let value = self.emit_signature_call(signature, values, None)?;
        match signature.source().map(|source| source.result) {
            Some(crate::engine::InstanceResult::ErasedFunction(identity))
                if !signature.is_async =>
            {
                self.function_value(identity, None, None).map(Some)
            }
            _ => Ok(value),
        }
    }

    pub(super) fn raise_non_callable(&mut self) -> Value {
        self.raise_error(ErrorKind::TypeError, "callee is not a function")
    }

    pub(super) fn never_value(&mut self) -> Value {
        self.mir.emit_value(
            UndefOp::new(self.ctx, NeverType::get(self.ctx).into()),
            self.ctx,
        )
    }

    /// The value of a type that only one function has.
    pub(super) fn static_function(&mut self, ty: TypeHandle) -> Option<Value> {
        let function = perry_mir::typed::<StaticFunctionType>(self.ctx, ty)?;
        let op = StaticFunctionOp::new(self.ctx, function);
        Some(self.mir.emit_value(op, self.ctx))
    }

    pub(super) fn function_value(
        &mut self,
        identity: FuncIdentity,
        payload: Option<Value>,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if let Some(function) = expected.and_then(|ty| self.static_function(ty)) {
            return Ok(function);
        }
        let tag = func_tag(identity);
        let payload = payload.unwrap_or_else(|| self.mir.boolean(self.ctx, true));
        let fields = vec![(tag, payload.get_type(self.ctx))];
        let record = (self.shapes).mir_record(self.ctx, RecordKind::Callable, fields)?;
        let value = self
            .mir
            .emit_value(AllocOp::new(self.ctx, record, vec![payload]), self.ctx);
        match expected.filter(|&ty| {
            perry_mir::typed::<RecordType>(self.ctx, present_type(self.ctx, ty))
                .is_some_and(|r| r.deref(self.ctx).kind() == RecordKind::Callable)
        }) {
            Some(target) => self.fit(value, target),
            None => Ok(value),
        }
    }

    pub(super) fn callable_arm(
        &mut self,
        callee: Value,
        identity: FuncIdentity,
        guarded: bool,
    ) -> Result<(Option<Ptr<BasicBlock>>, Option<Value>)> {
        let field = func_tag(identity);
        let next = if guarded {
            let present = FieldPresentOp::new(self.ctx, callee, field.clone()).to_diag(self.ctx)?;
            let test = self.mir.emit_value(present, self.ctx);
            Some(self.mir.enter_case(self.ctx, test))
        } else {
            None
        };
        let env = if self.shapes.callable_environment(identity).is_some() {
            let env = self.record_field(callee, &field)?;
            Some(self.defined(env)?)
        } else {
            None
        };
        Ok((next, env))
    }
}
