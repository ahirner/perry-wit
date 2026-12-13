//! MIR representations and operations for finite sets of function identities.
use super::*;
use crate::engine::ClosureValue;
use crate::engine::boundary::{
    BoxedBuiltin, Builtin, BuiltinKey, Constant, Home, Homes, TemplateKind,
};
use crate::engine::solve::{CallTarget, Runtime, ValueCoercion};
use crate::engine::types::{BoxedId, FuncIdentity, Idx, Ty, func_tag};

impl ValueCoercion {
    pub(super) fn emit<'s, 'm>(
        self,
        b: &mut FunctionBuilder<'s, 'm>,
        ctx: &mut Context,
        expected: Option<TypeHandle>,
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
            Self::Absent { states, to } => {
                let value = read(b, ctx, None)?;
                let target = match expected {
                    Some(ty)
                        if ty.deref(ctx).is::<JsonType>()
                            || perry_mir::absence(ctx, ty)
                                .is_some_and(|allowed| states.join(allowed) == allowed) =>
                    {
                        ty
                    }
                    _ => b.shapes.resolved_binding(to)?.carrier,
                };
                if states == perry_mir::Absence::Both {
                    let is_null = b.is_null(ctx, value)?;
                    b.choose(
                        ctx,
                        target,
                        is_null,
                        |b, ctx| b.absent_literal(ctx, true, Some(target)),
                        |b, ctx| b.absent_literal(ctx, false, Some(target)),
                    )
                } else {
                    b.absent_literal(ctx, states == perry_mir::Absence::Null, Some(target))
                }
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
        let kind = if builtin.constructible {
            let call = spec.instances.boxed.iter().position(|(_, arm)| {
                matches!(spec.templates[arm.identity.template].kind,
                    TemplateKind::BuiltinCall(call) if call.key == builtin.key)
            });
            call.map_or(u64::from(perry_mir::BUILTIN_CONSTRUCTOR), |index| {
                u64::from(perry_mir::BUILTIN_CALL) + index as u64
            })
        } else {
            0
        };
        let env = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        let value = self.new_function(ctx, id, env, kind, None)?;
        if spec.instances.builtin_value_reads.contains(id.index()) {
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
        let arms = &spec.instances.boxed;
        let mut lengths = Vec::with_capacity(arms.len());
        let mut names = if spec.flags.reads_function_name {
            Vec::with_capacity(arms.len())
        } else {
            Vec::new()
        };
        for arm in arms.values() {
            let view = &spec.templates[arm.identity.template];
            let length = match view.kind {
                TemplateKind::Builtin(b) | TemplateKind::BuiltinCall(b) => b.length,
                _ => view
                    .source_params()
                    .take_while(|p| !p.is_rest && p.default.is_none())
                    .count(),
            };
            lengths.push(length as u32);
            if spec.flags.reads_function_name {
                names.push(pliron::builtin::attributes::StringAttr::new(
                    view.js_name.to_string(),
                ));
            }
        }
        let meta = perry_mir::CallableMeta { lengths, names };
        self.emit(perry_mir::InstallCallableMetaOp::new(ctx, meta), ctx);
    }

    fn load_initialized(&mut self, ctx: &mut Context, slot: Value) -> Result<Value> {
        let load = perry_mir::GlobalLoadOp::initialized(ctx, slot).to_diag(ctx)?;
        Ok(self.emit_value(load, ctx))
    }

    pub(super) fn cached_json(
        &mut self,
        ctx: &mut Context,
        name: String,
        create: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
    ) -> Result<Value> {
        self.cached_value(ctx, name, JsonType::get(ctx).into(), create)
    }

    pub(super) fn cached_value(
        &mut self,
        ctx: &mut Context,
        name: String,
        ty: TypeHandle,
        create: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
    ) -> Result<Value> {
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

    pub(super) fn weak_table(&mut self, ctx: &mut Context, name: &str) -> Result<Value> {
        self.cached_value(
            ctx,
            name.into(),
            perry_mir::WeakCollectionType::get(ctx).into(),
            |b, ctx| Ok(b.intrinsic(ctx, Intrinsic::WeakNew, vec![])),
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

    fn install_builtins(&mut self, ctx: &mut Context, registry: Value) -> Result<()> {
        let spec = self.shapes.specialization;
        let global = self.intrinsic(ctx, Intrinsic::JsonInstallPrototypes, vec![registry]);
        let slot = self.named_global_slot(ctx, "globalThis".into(), global.get_type(ctx))?;
        self.store(ctx, slot, global);
        let mut installed = Homes::default();
        let mut install_to_string_tags = spec.flags.reads_to_string_tag;
        let mut typed_array_tag_getter = None;
        let mut constructors = Vec::<(&Builtin, Value)>::new();
        let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        for &crate::engine::InstalledBuiltin { builtin, arm } in &spec.builtins {
            let value = if let Some(id) = arm {
                let value = self.builtin_function(ctx, id, builtin)?;
                if builtin.home == Home::Global {
                    constructors.push((builtin, value));
                }
                value
            } else if let Some(number) = builtin.data().and_then(Constant::number) {
                let number = self.number(ctx, number);
                self.box_json(ctx, number)?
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
            for key in std::iter::once(builtin.key).chain(builtin.alias.iter().copied()) {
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
                let flags = self.i32(ctx, u64::from(flags));
                for home in std::iter::once(builtin.home).chain(builtin.also.iter().copied()) {
                    // A static is a property of its constructor where that is installed.
                    if home
                        .constructor()
                        .is_some_and(|name| !constructors.iter().any(|(b, _)| b.key.named(name)))
                    {
                        continue;
                    }
                    let home = self.string(ctx, home.path());
                    self.intrinsic_void(
                        ctx,
                        Intrinsic::JsonInstallBuiltin,
                        vec![global, home, name, value, flags],
                    );
                }
            }
            installed.insert(Homes::of(&[builtin.home]));
        }
        // The solver boxes the parent of each boxed constructor that has one.
        for &(builtin, value) in &constructors {
            let Some(name) = builtin.parent() else {
                continue;
            };
            let parent = constructors
                .iter()
                .find(|(b, _)| b.key.named(name))
                .ok_or_else(|| internal!("built-in `{name}` is not boxed with its child"))?;
            self.intrinsic_void(ctx, Intrinsic::JsonLinkPrototype, vec![value, parent.1]);
        }
        if spec
            .flags
            .homes
            .intersects(Homes::of(&[Home::AsyncGeneratorPrototype]))
        {
            let name = self.string(ctx, "AsyncGenerator");
            let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
            let name = self.string(ctx, "%AsyncIterator%");
            let parent = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
            self.intrinsic_void(ctx, Intrinsic::JsonLinkPrototype, vec![proto, parent]);
        }
        let iterators = [
            Home::GeneratorPrototype,
            Home::ArrayIteratorPrototype,
            Home::StringIteratorPrototype,
            Home::MapIteratorPrototype,
            Home::SetIteratorPrototype,
        ]
        .into_iter()
        .filter(|&home| {
            let homes = Homes::of(&[home]);
            installed.intersects(homes)
                || (home != Home::GeneratorPrototype
                    && install_to_string_tags
                    && spec.flags.homes.intersects(homes))
        });
        let sym_tag = if install_to_string_tags
            || iterators
                .clone()
                .any(|home| home != Home::GeneratorPrototype)
        {
            let sym = self.well_known_symbol(ctx, "toStringTag")?;
            let getter = typed_array_tag_getter
                .unwrap_or_else(|| self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]));
            self.intrinsic_void(ctx, Intrinsic::JsonInstallToStringTag, vec![sym, getter]);
            Some(sym)
        } else {
            None
        };
        if let Some(sym) = sym_tag
            && install_to_string_tags
        {
            let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
            let read_only = self.i32(ctx, u64::from(perry_mir::property_flags::READ_ONLY));
            for name in [
                "ArrayBuffer",
                "DataView",
                "Map",
                "Set",
                "WeakMap",
                "WeakSet",
                "Promise",
                "AbortController",
                "AbortSignal",
                "TextEncoder",
                "TextDecoder",
                "URL",
                "URLSearchParams",
                "Headers",
                "Request",
                "Response",
                "WritableStream",
                "WritableStreamDefaultWriter",
                "ReadableStream",
                "ReadableStreamDefaultReader",
                "ReadableStreamBYOBReader",
            ] {
                if !spec.flags.homes.intersects(Homes::instance(name)) {
                    continue;
                }
                let proto_name = self.string(ctx, name);
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![proto_name]);
                let tag = self.box_json(ctx, proto_name)?;
                self.intrinsic_void(
                    ctx,
                    Intrinsic::JsonDefine,
                    vec![proto, sym, tag, absent, read_only],
                );
            }
        }
        if iterators.clone().next().is_some() {
            let iter_name = self.string(ctx, "%Iterator%");
            let iter_proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![iter_name]);
            let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
            let read_only = self.i32(ctx, u64::from(perry_mir::property_flags::READ_ONLY));
            for home in iterators {
                let name = home
                    .path()
                    .strip_suffix(".prototype")
                    .expect("iterator prototype");
                let name = self.string(ctx, name);
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                self.intrinsic_void(ctx, Intrinsic::JsonLinkPrototype, vec![proto, iter_proto]);
                if home != Home::GeneratorPrototype
                    && let Some(sym) = sym_tag
                {
                    let tag = self.box_json(ctx, name)?;
                    self.intrinsic_void(
                        ctx,
                        Intrinsic::JsonDefine,
                        vec![proto, sym, tag, absent, read_only],
                    );
                }
            }
        }
        // A global slot keeps the pair alive; the runtime holds the same pointer.
        if let Some(pair) = self.runtime_call(ctx, Runtime::StackAccessors, &[])? {
            let slot =
                self.named_global_slot(ctx, "error_stack_accessors".into(), pair.get_type(ctx))?;
            self.store(ctx, slot, pair);
            self.intrinsic_void(ctx, Intrinsic::JsonInstallStackAccessors, vec![pair]);
        }
        // Programs run as under `node --frozen-intrinsics`, so compiled code may assume every
        // built-in member is the original; only a program that can tell needs the freeze. One
        // that can show a built-in prototype's descriptor first makes the getters and setters
        // Node shows for its data properties.
        if !spec.freezes_intrinsics() {
            return Ok(());
        }
        let overrides = match self.runtime_target(Runtime::Overrides) {
            Some(target) => {
                let members = self.intrinsic(ctx, Intrinsic::JsonOverrideMembers, vec![]);
                self.invoke_runtime(ctx, target, (&[members]).into())?
            }
            None => None,
        };
        let overrides =
            overrides.unwrap_or_else(|| self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]));
        self.intrinsic_void(
            ctx,
            Intrinsic::JsonFreezeIntrinsics,
            vec![global, overrides],
        );
        Ok(())
    }

    /// `Reflect.apply(func, thisArgument, args)`: a call of a dynamic function with a receiver,
    /// reading no `call` property. An array literal `args` packs its elements directly.
    pub(super) fn reflect_apply(
        &mut self,
        ctx: &mut Context,
        func: &'s Expr,
        this: &'s Expr,
        args: &'s Expr,
    ) -> Result<Value> {
        let callee = self.dynamic_operand(ctx, func)?;
        let receiver = self.dynamic_operand(ctx, this)?;
        let packed = if let Expr::Array(items, _) = args {
            let values = self.dynamic_arguments(ctx, items)?;
            self.packed_values(ctx, &values)?
        } else {
            let list = self.dynamic_operand(ctx, args)?;
            self.argument_list(ctx, callee, list)?
        };
        self.dispatch_packed(ctx, callee, Some(receiver), packed, false)
    }

    /// The arguments `Function.prototype.apply` passes to `callee` from a dynamic `list`: a
    /// `callee` that is not callable throws before the list is read, then `runtime.ts` reads
    /// the list through getters and conversion methods.
    pub(super) fn argument_list(
        &mut self,
        ctx: &mut Context,
        callee: Value,
        list: Value,
    ) -> Result<Value> {
        let list = self
            .runtime_call(ctx, Runtime::ArgumentList, &[callee, list])?
            .ok_or_else(|| internal!("missing argumentList runtime"))?;
        let array = ArrayType::get(ctx, JsonType::get(ctx).into()).into();
        self.fit(ctx, list, array)
    }

    pub(super) fn packed_argument(
        &mut self,
        ctx: &mut Context,
        packed: Value,
        index: f64,
    ) -> Result<Value> {
        let index = self.number(ctx, index);
        let read = ArrayGetOp::new(ctx, packed, index).to_diag(ctx)?;
        let item = self.emit_value(read, ctx);
        self.box_json(ctx, item)
    }

    fn iterator_result(&mut self, ctx: &mut Context, value: Value, done: Value) -> Result<Value> {
        let result = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        for (field, item) in [("value", value), ("done", done)] {
            self.json_put(ctx, result, field, item);
        }
        Ok(result)
    }

    fn write_resume_cell(&mut self, ctx: &mut Context, cell: Value, value: Value) -> Result<()> {
        let ty = self.record_field(ctx, cell, "v")?.get_type(ctx);
        let value = self.fit(ctx, value, ty)?;
        self.emit(FieldSetOp::new(ctx, cell, "v".into(), value), ctx);
        Ok(())
    }

    fn enter_generator(
        &mut self,
        ctx: &mut Context,
        cells: [Value; 5],
        packed: Value,
        next_only: bool,
    ) -> Result<()> {
        let [state, done, sent, executing, step] = cells;
        let running = self.record_field(ctx, executing, "v")?;
        let running = self.truthy(ctx, running)?;
        let ready = self.enter_case(ctx, running);
        self.raise_error(ctx, ErrorKind::TypeError, "Generator is already executing");
        self.switch_to(ready);
        let mode = self.packed_argument(ctx, packed, 0.0)?;
        let mode = self.require_number(ctx, mode)?;
        let arg = self.packed_argument(ctx, packed, 1.0)?;
        let zero = self.number(ctx, 0.0);
        let one = self.number(ctx, 1.0);
        let next = self.compare(ctx, CompareKind::Eq, mode, zero);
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
            let initial = self.compare(ctx, CompareKind::Eq, state, zero);
            self.branch(ctx, initial, completed, resume);
        }
        self.switch_to(completed);
        let yes = self.boolean(ctx, true);
        self.write_resume_cell(ctx, done, yes)?;
        let two = self.number(ctx, 2.0);
        let throws = self.compare(ctx, CompareKind::Eq, mode, two);
        let returns = self.enter_case(ctx, throws);
        let reason = self.rejection_reason(ctx, arg, None)?;
        self.raise_reason(ctx, reason);
        self.switch_to(returns);
        self.write_resume_cell(ctx, step, one)?;
        let value = self.choose(
            ctx,
            arg.get_type(ctx),
            next,
            |b, ctx| Ok(b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
            |_, _| Ok(arg),
        )?;
        let result = self.iterator_result(ctx, value, yes)?;
        self.emit(ReturnOp::new(ctx, vec![result]), ctx);
        self.switch_to(resume);
        let yes = self.boolean(ctx, true);
        self.write_resume_cell(ctx, executing, yes)?;
        let body = self.enter_case(ctx, next);
        self.write_resume_cell(ctx, sent, arg)?;
        self.jump(ctx, body);
        self.switch_to(body);
        Ok(())
    }

    pub(super) fn boxed_dispatch(&mut self, ctx: &mut Context, args: &[Value]) -> Result<()> {
        let arms = &self.shapes.specialization.instances.boxed;
        let &[callee, this, argc, packed, index] = args else {
            bail_internal!("invalid boxed dispatcher signature");
        };
        let entry = self.block;
        let mut targets = Vec::with_capacity(arms.len());
        // The arguments the arms read, each read once in the entry block, which precedes them.
        let mut arguments = Vec::new();
        for &arm in arms.values() {
            let block = self.new_block(ctx, "boxed_arm");
            targets.push(block);
            self.switch_to(block);
            if let TemplateKind::Builtin(builtin) =
                self.shapes.specialization.templates[arm.identity.template].kind
                && !matches!(builtin.action, BoxedBuiltin::Script(_))
            {
                self.runtime_arm = Some(arm.target);
                let value = self.boxed_builtin(ctx, builtin, this, argc, packed);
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
            let view = &self.shapes.specialization.templates[arm.identity.template];
            let next_only = view.generator_controls.is_some() && view.params.len() == 1;
            let cells = if let Some(controls) = view.generator_controls {
                let layout = self.shapes.environment(arm.identity)?;
                let fields =
                    &self.shapes.specialization.instances.environment_fields[layout.fields];
                let &env = values
                    .first()
                    .ok_or_else(|| internal!("generator is missing its environment"))?;
                let mut cells = [env; 5];
                for (slot, id) in cells.iter_mut().zip(controls) {
                    let position = fields.iter().position(|field| matches!(field, crate::engine::EnvironmentField::Capture { local, cell: Some(_), .. } if *local == id))
                                .ok_or_else(|| internal!("missing generator control cell"))?;
                    *slot = self.capture_field(ctx, env, position)?;
                }
                self.enter_generator(ctx, cells, packed, next_only)?;
                Some(cells)
            } else {
                None
            };
            let signature = self.signatures.solved.instance(arm.target)?;
            if arm.receiver {
                let mut receiver = this;
                if matches!(signature.body, Body::Constructor(class, _) if class.runtime_parent() && class.declaration.constructor.is_none())
                {
                    let parent = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![callee]);
                    receiver = self.construct_parent(ctx, parent, receiver, packed)?;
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
                let Some(offset) = param.position.checked_sub(prefix) else {
                    bail_internal!("a parameter at {} before the call prefix", param.position);
                };
                let index = offset + usize::from(next_only);
                let value = if param.is_rest() {
                    let element = Self::rest_element_type(ctx, param.binding.carrier)?;
                    let pos = self.number(ctx, index as f64);
                    self.slice_between(ctx, packed, pos, argc, Some(element))?
                } else {
                    while arguments.len() <= index {
                        let arm = self.block;
                        self.switch_to(entry);
                        arguments.push(self.packed_argument(
                            ctx,
                            packed,
                            arguments.len() as f64,
                        )?);
                        self.switch_to(arm);
                    }
                    let arg = (arguments.get(index).copied())
                        .ok_or_else(|| internal!("argument {index} of the dispatcher is unread"))?;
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
                let result = if let Some([_, _, _, executing, step]) = cells {
                    let no = self.boolean(ctx, false);
                    self.write_resume_cell(ctx, executing, no)?;
                    let step = self.record_field(ctx, step, "v")?;
                    let step = self.require_number(ctx, step)?;
                    let two = self.number(ctx, 2.0);
                    let delegated = self.compare(ctx, CompareKind::Eq, step, two);
                    self.choose(
                        ctx,
                        result.get_type(ctx),
                        delegated,
                        |_, _| Ok(result),
                        |b, ctx| {
                            let one = b.number(ctx, 1.0);
                            let done = b.compare(ctx, CompareKind::Eq, step, one);
                            b.iterator_result(ctx, result, done)
                        },
                    )?
                } else {
                    result
                };
                self.emit(ReturnOp::new(ctx, vec![result]), ctx);
            }
        }
        self.runtime_arm = None;
        let default = self.new_block(ctx, "invalid_callee");
        self.switch_to(entry);
        self.emit(perry_mir::BrTableOp::new(ctx, index, targets, default), ctx);
        self.switch_to(default);
        self.raise_error(ctx, ErrorKind::TypeError, "callee is not a function");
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
        for null in [true, false] {
            if let Some(test) = self.sentinel_test(ctx, callee, null) {
                let next = self.enter_case(ctx, test);
                self.raise_error(ctx, ErrorKind::TypeError, "callee is not a function");
                self.switch_to(next);
            }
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
            self.return_callback(ctx, value, false)?;
            if let Some(next) = next {
                self.switch_to(next);
            }
        }
        Ok(())
    }

    pub(super) fn raise_non_callable(&mut self, ctx: &mut Context) -> Value {
        self.raise_error(ctx, ErrorKind::TypeError, "callee is not a function");
        self.never_value(ctx)
    }

    pub(super) fn never_value(&mut self, ctx: &mut Context) -> Value {
        let ty = void_type(ctx);
        let never = self.emit_value(UndefinedOp::with_type(ctx, ty), ctx);
        self.never_values.insert(never);
        never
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
        for (null, label) in [(true, "object"), (false, "undefined")] {
            if let Some(test) = self.sentinel_test(ctx, value, null) {
                let label = self.string(ctx, label);
                self.yield_if(ctx, done, test, [label]);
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

    pub(super) fn sentinel_test(
        &mut self,
        ctx: &mut Context,
        value: Value,
        null: bool,
    ) -> Option<Value> {
        let state = absence(ctx, value.get_type(ctx))?;
        if null {
            state
                .admits_null()
                .then(|| self.emit_value(IsNullOp::new(ctx, value), ctx))
        } else {
            state
                .admits_undefined()
                .then(|| self.emit_value(IsUndefinedOp::new(ctx, value), ctx))
        }
    }
}
