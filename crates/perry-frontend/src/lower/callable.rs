//! MIR representations and operations for finite sets of function identities.
use super::*;
use crate::engine::ClosureValue;
use crate::engine::boundary::{
    BoxedBuiltin, Builtin, BuiltinKey, Home, Inputs, TYPED_ARRAY_CHAIN, TemplateKind,
};
use crate::engine::solve::{CallTarget, OperandUse, Runtime, SiteResolution, ValueCoercion};
use crate::engine::types::{BoxedId, FuncIdentity, Idx, Ty, func_tag};

#[derive(Clone, Copy)]
pub(in crate::lower) enum Callback<'s> {
    Dynamic(Value, Option<Value>),
    Function(&'s Signature<'s>, Option<Value>),
}

impl Callback<'_> {
    pub(super) fn first_parameter(self) -> Option<TypeHandle> {
        match self {
            Self::Dynamic(..) => None,
            Self::Function(signature, bound) => {
                let prefix = usize::from(bound.is_some());
                signature
                    .params
                    .get(prefix)
                    .filter(|p| p.position == prefix)
                    .map(|p| p.base.carrier)
            }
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
    pub(in crate::lower) fn prepare_callback(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
    ) -> Result<Callback<'s>> {
        self.optional_callback(ctx, expr)?.ok_or_else(|| {
            unsupported!("array callbacks require an inline closure or named function")
        })
    }

    pub(in crate::lower) fn optional_callback(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
    ) -> Result<Option<Callback<'s>>> {
        let site = self.site(expr)?;
        let source = self.shapes.specialization;
        let callback = match (site.operand, site.resolution) {
            (Some(OperandUse::Callback(target)), _) => {
                let value = self
                    .instance_value(ctx, expr, None, site.resolution, true)?
                    .ok_or_else(|| diag!(codes::TYPE_MISMATCH, "a void call has no value"))?;
                if matches!(target, crate::engine::solve::FunctionTarget::Boxed(_)) {
                    return Ok(Some(Callback::Dynamic(value, None)));
                }
                let (signature, operand) = target.bind(self, ctx, Some(value))?;
                Callback::Function(signature, operand)
            }
            (_, Some(SiteResolution::Callback { target })) => {
                Callback::Function(self.signatures.solved.instance(target)?, None)
            }
            _ => {
                let id = match expr {
                    Expr::Closure { func_id, .. } => Some(*func_id),
                    _ => source
                        .instances
                        .reference_at(self.frame.owner, expr, site.resolution)?,
                };
                let Some(id) = id else { return Ok(None) };
                if let Some(signature) = self.signatures.named.get(&id) {
                    Callback::Function(signature, None)
                } else {
                    return Err(internal!("unknown callback function {id}"));
                }
            }
        };
        Ok(Some(callback))
    }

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
        identity: FuncIdentity,
        env: Option<ClosureValue>,
        module_function: bool,
    ) -> Result<Value> {
        let constructible = self.shapes.specialization.templates[identity.template].constructible;
        let create = |b: &mut Self, ctx: &mut Context| {
            let env = match env {
                Some(value) => b.closure_environment(ctx, value)?,
                None => b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
            };
            b.new_function(ctx, arm, env, u64::from(constructible), None)
        };
        if !module_function {
            return create(self, ctx);
        }
        self.cached_json(ctx, format!("boxed_{}", arm.index()), create)
    }

    pub(super) fn new_function(
        &mut self,
        ctx: &mut Context,
        arm: BoxedId,
        env: Value,
        kind: u64,
        prototype: Option<Value>,
    ) -> Result<Value> {
        let plans = self.shapes.specialization;
        let arms = &plans.instances.boxed;
        // Live arms are sorted by id; a function object holds its arm's position.
        let pos = arms.partition_point(|(id, _)| id.index() < arm.index());
        if arms.get(pos).is_none_or(|(id, _)| *id != arm) {
            bail_internal!("unreachable function object");
        }
        let index = self.i32(ctx, pos as u64);
        let kind = self.i32(ctx, kind);
        let prototype =
            prototype.unwrap_or_else(|| self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]));
        Ok(self.intrinsic(
            ctx,
            Intrinsic::JsonClosure,
            vec![index, env, kind, prototype],
        ))
    }

    pub(super) fn initialize_function_meta(&mut self, ctx: &mut Context) {
        let spec = self.shapes.specialization;
        let arms = &spec.instances.boxed;
        if arms.is_empty() || (!spec.reads_function_length && !spec.reads_function_name) {
            return;
        }
        let mut lengths = Vec::with_capacity(arms.len());
        let mut names = if spec.reads_function_name {
            Vec::with_capacity(arms.len())
        } else {
            Vec::new()
        };
        for (_, arm) in arms {
            let view = &spec.templates[arm.identity.template];
            let length = match view.kind {
                TemplateKind::Builtin(b) => b.length,
                _ => view
                    .params
                    .iter()
                    .take_while(|p| {
                        !p.is_rest
                            && p.default.is_none()
                            && p.arguments_object.is_none()
                            && view.class_capture(p.id).is_none()
                    })
                    .count(),
            };
            lengths.push(length as u32);
            if spec.reads_function_name {
                names.push(pliron::builtin::attributes::StringAttr::new(
                    view.js_name.to_string(),
                ));
            }
        }
        let meta = perry_mir::CallableMeta { lengths, names };
        self.emit(perry_mir::InstallCallableMetaOp::new(ctx, meta), ctx);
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
            |b, ctx| b.load(ctx, slot),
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
        let spec = self.shapes.specialization;
        let mut builtins = spec
            .builtin_arms()
            .map(|(id, arm, builtin)| (id, arm.identity, builtin))
            .peekable();
        if builtins.peek().is_none() && !spec.uses_global_this && !spec.reads_to_string_tag {
            return Ok(());
        }
        let registry = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        let [child, parent] = TYPED_ARRAY_CHAIN.map(|name| self.string(ctx, name));
        let global = self.intrinsic(
            ctx,
            Intrinsic::JsonInstallPrototypes,
            vec![registry, child, parent],
        );
        for (name, value) in [("globalThis", global), ("intrinsic_prototypes", registry)] {
            let slot = self.named_global_slot(ctx, name.into(), value.get_type(ctx))?;
            self.store(ctx, slot, value);
        }
        let mut iter_protos = [false; 4];
        let mut install_to_string_tags = spec.reads_to_string_tag;
        let mut typed_array_tag_getter = None;
        for (id, identity, builtin) in builtins {
            let value = self.boxed_function(ctx, id, identity, None, true)?;
            match builtin.action {
                BoxedBuiltin::Intrinsic(Intrinsic::JsonObjectToString, _) => {
                    install_to_string_tags = true;
                }
                BoxedBuiltin::Intrinsic(Intrinsic::JsonBytesToStringTag, _) => {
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
                let getter = self.boolean(ctx, key.is_getter());
                for home in std::iter::once(builtin.home).chain(builtin.also.iter().copied()) {
                    let home = self.string(ctx, home.path());
                    self.intrinsic_void(
                        ctx,
                        Intrinsic::JsonInstallBuiltin,
                        vec![global, home, name, value, getter],
                    );
                }
            }
            match builtin.home {
                Home::GeneratorPrototype => iter_protos[0] = true,
                Home::ArrayIteratorPrototype => iter_protos[1] = true,
                Home::StringIteratorPrototype => iter_protos[2] = true,
                Home::CollectionIteratorPrototype => iter_protos[3] = true,
                _ => {}
            }
        }
        let need_sym_tag = install_to_string_tags || iter_protos[1] || iter_protos[2];
        let sym_tag = if need_sym_tag {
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
            for name in ["ArrayBuffer", "DataView", "Map", "Set"] {
                let proto_name = self.string(ctx, name);
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![proto_name]);
                let tag = self.box_json(ctx, proto_name);
                self.intrinsic_void(
                    ctx,
                    Intrinsic::JsonDefine,
                    vec![proto, sym, tag, absent, read_only],
                );
            }
        }
        if iter_protos.iter().any(|&used| used) {
            let iter_name = self.string(ctx, "%Iterator%");
            let iter_proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![iter_name]);
            let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
            let read_only = self.i32(ctx, u64::from(perry_mir::property_flags::READ_ONLY));
            for (used, name, tag) in [
                (iter_protos[0], "Generator", None),
                (iter_protos[1], "%ArrayIterator%", Some("Array Iterator")),
                (iter_protos[2], "%StringIterator%", Some("String Iterator")),
                (iter_protos[3], "%CollectionIterator%", None),
            ] {
                if !used {
                    continue;
                }
                let name = self.string(ctx, name);
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                self.intrinsic(ctx, Intrinsic::JsonSetPrototype, vec![proto, iter_proto]);
                if let (Some(sym), Some(tag)) = (sym_tag, tag) {
                    let tag = self.string(ctx, tag);
                    let tag = self.box_json(ctx, tag);
                    self.intrinsic_void(
                        ctx,
                        Intrinsic::JsonDefine,
                        vec![proto, sym, tag, absent, read_only],
                    );
                }
            }
        }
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
            self.packed_values(ctx, &values)
        } else {
            let list = self.dynamic_operand(ctx, args)?;
            self.argument_list(ctx, callee, list)?
        };
        self.dispatch_packed(ctx, callee, Some(receiver), packed, false)
    }

    /// The arguments `Function.prototype.apply` passes to `callee` from a dynamic `list`: a
    /// `callee` that is not callable throws before the list is read, then `runtime.ts` reads
    /// the list through getters and conversion methods.
    fn argument_list(&mut self, ctx: &mut Context, callee: Value, list: Value) -> Result<Value> {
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
        Ok(self.box_json(ctx, item))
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
        self.throw_value(ctx, arg)?;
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

    fn boxed_builtin(
        &mut self,
        ctx: &mut Context,
        row: &Builtin,
        receiver: Value,
        argc: Value,
        packed: Value,
    ) -> Result<Value> {
        let array = packed.get_type(ctx);
        let first = self.packed_argument(ctx, packed, 0.0)?;
        let builtin = row.action;
        Ok(match builtin {
            BoxedBuiltin::IteratorSelf => receiver,
            BoxedBuiltin::ArrayIterator(subkind) => {
                let receiver = self.defined(ctx, receiver)?;
                let obj = self.intrinsic(ctx, Intrinsic::JsonToObject, vec![receiver]);
                let name = self.string(ctx, "%ArrayIterator%");
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                let subkind = self.i32(ctx, u64::from(subkind));
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![obj, subkind, proto])
            }
            BoxedBuiltin::BytesIterator(subkind) => {
                let _ = self.fit(ctx, receiver, BytesType::get(ctx).into())?;
                let name = self.string(ctx, "%ArrayIterator%");
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                let subkind = self.i32(ctx, u64::from(subkind));
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![receiver, subkind, proto])
            }
            BoxedBuiltin::StringIterator => {
                let receiver = self.defined(ctx, receiver)?;
                let text = self.display(ctx, receiver)?;
                let text = self.box_json(ctx, text);
                let name = self.string(ctx, "%StringIterator%");
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                let subkind = self.i32(ctx, 3);
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![text, subkind, proto])
            }
            BoxedBuiltin::CollectionIterator => {
                let name = self.string(ctx, "%CollectionIterator%");
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                let subkind = self.i32(ctx, 4);
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![receiver, subkind, proto])
            }
            BoxedBuiltin::IterNext(group) => match group {
                0 => {
                    let source = self.intrinsic(ctx, Intrinsic::JsonIterBegin, vec![receiver]);
                    let len = self
                        .runtime_call(
                            ctx,
                            crate::engine::solve::Runtime::ArrayIterLength,
                            &[source],
                        )?
                        .ok_or_else(|| internal!("missing arrayIterLength runtime"))?;
                    let encoded =
                        self.intrinsic(ctx, Intrinsic::JsonIterAdvance, vec![receiver, len]);
                    self.runtime_call(
                        ctx,
                        crate::engine::solve::Runtime::ArrayIterValue,
                        &[source, encoded],
                    )?
                    .ok_or_else(|| internal!("missing arrayIterValue runtime"))?
                }
                1 => {
                    let done_key = self.string(ctx, "done");
                    let done_key = self.box_json(ctx, done_key);
                    self.intrinsic(ctx, Intrinsic::JsonIterNext, vec![receiver, done_key])
                }
                _ => {
                    let done_key = self.string(ctx, "done");
                    let done_key = self.box_json(ctx, done_key);
                    self.intrinsic(
                        ctx,
                        Intrinsic::JsonCollectionIterNext,
                        vec![receiver, done_key],
                    )
                }
            },
            BoxedBuiltin::Method(method) => {
                self.boxed_method(ctx, row, method, receiver, packed)?
            }
            BoxedBuiltin::MapArray => {
                let this = self.packed_argument(ctx, packed, 1.0)?;
                self.transform_values(
                    ctx,
                    receiver,
                    Callback::Dynamic(first, Some(this)),
                    super::array_methods::Transform::Map,
                )?
            }
            BoxedBuiltin::Array => {
                let one = self.number(ctx, 1.0);
                let single = self.compare(ctx, CompareKind::Eq, argc, one);
                self.choose(
                    ctx,
                    array,
                    single,
                    |b, ctx| {
                        let empty = b.array_literal(ctx, &[], Some(array))?;
                        b.initialize_single_array(ctx, empty, first)
                    },
                    |b, ctx| {
                        let zero = b.number(ctx, 0.0);
                        b.slice_between(ctx, packed, zero, argc, None)
                    },
                )?
            }
            BoxedBuiltin::Resume(mode) => {
                let table = self.weak_table(ctx, "generator_records")?;
                let frame = self.intrinsic(ctx, Intrinsic::WeakGet, vec![table, receiver]);
                let mode = self.number(ctx, f64::from(mode));
                let args = self.packed_values(ctx, &[mode, first]);
                self.dispatch_packed(ctx, frame, None, args, false)?
            }
            BoxedBuiltin::Call | BoxedBuiltin::Apply => {
                let args = if builtin == BoxedBuiltin::Call {
                    let one = self.number(ctx, 1.0);
                    self.slice_between(ctx, packed, one, argc, None)?
                } else {
                    let list = self.packed_argument(ctx, packed, 1.0)?;
                    let absent = self.is_nullish(ctx, list)?;
                    self.choose(
                        ctx,
                        array,
                        absent,
                        |b, ctx| Ok(b.packed_values(ctx, &[])),
                        |b, ctx| b.argument_list(ctx, receiver, list),
                    )?
                };
                self.dispatch_packed(ctx, receiver, Some(first), args, false)?
            }
            BoxedBuiltin::Freeze => {
                self.freeze(ctx, first)?;
                first
            }
            BoxedBuiltin::Intrinsic(op, recipe) => {
                let inputs = match recipe {
                    Inputs::BytesFirst => {
                        let bytes = self.fit(ctx, receiver, BytesType::get(ctx).into())?;
                        vec![self.box_json(ctx, bytes), first]
                    }
                    Inputs::ReceiverPacked => vec![receiver, packed],
                    Inputs::ReceiverOnly => vec![receiver],
                    Inputs::ReceiverUndefined => {
                        vec![
                            receiver,
                            self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                        ]
                    }
                    Inputs::OwnProperty => vec![receiver, first, self.boolean(ctx, false)],
                    Inputs::ReceiverFirst => {
                        vec![receiver, first]
                    }
                    Inputs::Three => vec![
                        first,
                        self.packed_argument(ctx, packed, 1.0)?,
                        self.packed_argument(ctx, packed, 2.0)?,
                    ],
                    Inputs::DefaultString | Inputs::ErrorOptions => {
                        let zero = self.number(ctx, 0.0);
                        let empty = self.compare(ctx, CompareKind::Eq, argc, zero);
                        let first = self.choose(
                            ctx,
                            JsonType::get(ctx).into(),
                            empty,
                            |b, ctx| {
                                let text = b.string(ctx, "");
                                Ok(b.box_json(ctx, text))
                            },
                            |_, _| Ok(first),
                        )?;
                        let mut inputs = vec![first];
                        if recipe == Inputs::ErrorOptions {
                            inputs.push(self.packed_argument(ctx, packed, 1.0)?);
                        }
                        inputs
                    }
                    Inputs::First => vec![first],
                };
                if op == Intrinsic::JsonObjectToString
                    && let Some(tag) = self.runtime_call(
                        ctx,
                        crate::engine::solve::Runtime::ToStringTag,
                        &[receiver],
                    )?
                {
                    let absent = self.is_undefined(ctx, tag)?;
                    let json = JsonType::get(ctx).into();
                    self.choose(
                        ctx,
                        json,
                        absent,
                        |b, ctx| {
                            let s = b.guest_intrinsic(ctx, op, inputs)?;
                            Ok(b.box_json(ctx, s))
                        },
                        |_, _| Ok(tag),
                    )?
                } else {
                    self.guest_intrinsic(ctx, op, inputs)?
                }
            }
        })
    }

    pub(super) fn boxed_dispatch(&mut self, ctx: &mut Context, args: &[Value]) -> Result<()> {
        let arms = &self.shapes.specialization.instances.boxed;
        let &[callee, this, argc, packed, index] = args else {
            bail_internal!("invalid boxed dispatcher signature");
        };
        let entry = self.block;
        let mut targets = Vec::with_capacity(arms.len());
        for &(_, arm) in arms {
            let block = self.new_block(ctx, "boxed_arm");
            targets.push(block);
            self.switch_to(block);
            if let TemplateKind::Builtin(builtin) =
                self.shapes.specialization.templates[arm.identity.template].kind
            {
                let value = self.boxed_builtin(ctx, builtin, this, argc, packed)?;
                let result = self.box_json(ctx, value);
                self.emit(ReturnOp::new(ctx, vec![result]), ctx);
                continue;
            }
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
                if matches!(param.origin, program::Parameter::Count(_)) {
                    values.push(argc);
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
                let index = (offset + usize::from(next_only)) as f64;
                let value = if param.is_rest() {
                    let element = Self::rest_element_type(ctx, param.binding.carrier)?;
                    let pos = self.number(ctx, index);
                    self.slice_between(ctx, packed, pos, argc, Some(element))?
                } else {
                    let arg = self.packed_argument(ctx, packed, index)?;
                    self.fit(ctx, arg, param.binding.carrier)?
                };
                values.push(value);
            }
            let result = self.emit_signature_call(ctx, signature, values, None)?;
            if !self.terminated(ctx) {
                let result = match result {
                    Some(value) => self.box_json(ctx, value),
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
        receiver: bool,
        arms: crate::engine::types::DispatchArmSpan,
        spread: Option<usize>,
        args: &[Value],
    ) -> Result<()> {
        let plans = &self.shapes.specialization.instances;
        let arms = &plans.dispatch_arms[arms];
        let (&callee, args) = args
            .split_first()
            .ok_or_else(|| internal!("missing dispatcher callee"))?;
        let (receiver, args) = if receiver {
            let (&receiver, args) = args
                .split_first()
                .ok_or_else(|| internal!("missing dispatcher receiver"))?;
            (Some(receiver), args)
        } else {
            (None, args)
        };
        let (args, items) = match spread {
            Some(at) => {
                let (&items, args) = args
                    .split_last()
                    .ok_or_else(|| internal!("missing dispatcher spread"))?;
                (args, Some((at, items)))
            }
            None => (args, None),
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
            let items = items.map(|(at, items)| (prefix.clone().count() + at, items));
            let inputs = prefix.chain(args.iter().copied());
            let signature = self.signatures.solved.instance(arm.target)?;
            let values = self.bind_arguments(ctx, signature, 0, inputs, [], items)?;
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

    /// Whether the function values `lhs` and `rhs`, callables with `cases`, hold the same
    /// function with the same environment, which only the cases tagged in `shared` can. Each
    /// evaluation of a closure allocates its own environment.
    pub(super) fn function_equality(
        &mut self,
        ctx: &mut Context,
        [lhs, rhs]: [Value; 2],
        cases: &[(String, TypeHandle)],
        shared: &[String],
    ) -> Result<Value> {
        let boolean = IntegerType::get(ctx, 1, Signedness::Signless).into();
        let done = self.result_block(ctx, boolean);
        for null in [true, false] {
            if let Some(absent) = self.sentinel_test(ctx, lhs, null) {
                let same = self
                    .sentinel_test(ctx, rhs, null)
                    .ok_or_else(|| internal!("function values of one type differ in absence"))?;
                self.yield_if(ctx, done, absent, [same]);
            }
            if let Some(absent) = self.sentinel_test(ctx, rhs, null) {
                let differ = self.boolean(ctx, false);
                self.yield_if(ctx, done, absent, [differ]);
            }
        }
        let (lhs, rhs) = (self.defined(ctx, lhs)?, self.defined(ctx, rhs)?);
        let several = cases.len() > 1;
        for (tag, payload) in cases.iter().filter(|(tag, _)| shared.contains(tag)) {
            let next = self.callable_case(ctx, several.then_some(lhs), tag)?;
            let differ = self.callable_case(ctx, several.then_some(rhs), tag)?;
            let equal =
                if perry_mir::typed::<RecordType>(ctx, present_type(ctx, *payload)).is_some() {
                    let a = self.record_field(ctx, lhs, tag)?;
                    let a = self.defined(ctx, a)?;
                    let b = self.record_field(ctx, rhs, tag)?;
                    let b = self.defined(ctx, b)?;
                    self.compare(ctx, CompareKind::Eq, a, b)
                } else {
                    self.boolean(ctx, true)
                };
            self.emit(BrOp::new(ctx, done, vec![equal]), ctx);
            if let Some(differ) = differ {
                self.switch_to(differ);
                let no = self.boolean(ctx, false);
                self.emit(BrOp::new(ctx, done, vec![no]), ctx);
            }
            if let Some(next) = next {
                self.switch_to(next);
            }
        }
        if !self.terminated(ctx) {
            // `lhs` holds a function that `rhs` cannot.
            let differ = self.boolean(ctx, false);
            self.emit(BrOp::new(ctx, done, vec![differ]), ctx);
        }
        self.switch_to(done);
        Ok(done.deref(ctx).get_argument(0))
    }

    /// Enter the case `tag` of `callable`, a callable with several cases, returning the block
    /// for the others. `None` for a callable with one case, which always holds it.
    fn callable_case(
        &mut self,
        ctx: &mut Context,
        callable: Option<Value>,
        tag: &str,
    ) -> Result<Option<Ptr<BasicBlock>>> {
        let Some(callable) = callable else {
            return Ok(None);
        };
        let present = FieldPresentOp::new(ctx, callable, tag.to_owned()).to_diag(ctx)?;
        let test = self.emit_value(present, ctx);
        Ok(Some(self.enter_case(ctx, test)))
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

    fn sentinel_test(&mut self, ctx: &mut Context, value: Value, null: bool) -> Option<Value> {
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
