//! Calls: module functions, WIT imports, imported built-ins and `Promise` statics.
use super::*;
use crate::engine::solve::{CallTarget, FunctionTarget};
use crate::lower::{builder::LocalBinding, hir_compat::RuntimeCall, inline::InlineResult};

pub(super) enum CallArguments<'s, 'v> {
    Expressions(Arguments<'s>),
    Values(&'v [Value]),
}

impl CallTarget {
    pub(super) fn invoke<'s>(
        self,
        b: &mut FunctionBuilder<'s, '_>,
        ctx: &mut Context,
        value: Option<Value>,
        receiver: Option<Value>,
        args: CallArguments<'s, '_>,
    ) -> Result<Option<Value>> {
        let Some(function) = self.callee() else {
            if let CallArguments::Expressions(args) = args {
                for (arg, spread) in args {
                    if spread {
                        b.call_spread_input(ctx, arg, None)?;
                    } else {
                        b.discard_function_operand(ctx, arg)?;
                    }
                }
                return Ok(Some(b.raise_non_callable(ctx)));
            }
            b.raise_error(ctx, ErrorKind::TypeError, "callee is not a function");
            return Ok(None);
        };
        let (signature, callee) = function.bind(b, ctx, value)?;
        if matches!(function, FunctionTarget::Boxed(_)) {
            let callee = callee.ok_or_else(|| internal!("missing dynamic callee"))?;
            let callee = b.box_json(ctx, callee)?;
            let packed = match args {
                CallArguments::Expressions(args) => b.pack_arguments(ctx, args)?,
                CallArguments::Values(values) => b.packed_values(ctx, values)?,
            };
            return b
                .dispatch_packed(ctx, callee, receiver, packed, false)
                .map(Some);
        }
        let receiver = if self.needs_receiver() {
            Some(receiver.ok_or_else(|| internal!("missing call receiver"))?)
        } else {
            None
        };
        let prefix = callee.into_iter().chain(receiver);
        match args {
            CallArguments::Expressions(args) => {
                b.invoke_arguments(ctx, signature, prefix, args, None)
            }
            CallArguments::Values(args) => {
                let supplied = signature.supplied_values(prefix.clone().count(), args);
                b.invoke_arguments(ctx, signature, prefix.chain(supplied), [], None)
            }
        }
    }
}

impl FunctionTarget {
    pub(super) fn bind<'s>(
        self,
        b: &mut FunctionBuilder<'s, '_>,
        ctx: &mut Context,
        value: Option<Value>,
    ) -> Result<(&'s Signature<'s>, Option<Value>)> {
        let signature = b.signatures.solved.callee(self)?;
        let operand = match (self, value) {
            (Self::Direct(_), _) => None,
            (Self::Dispatcher(_) | Self::Boxed(_), Some(value)) => Some(value),
            (Self::Closure(_), Some(value)) => {
                let wrapper = b.defined(ctx, value)?;
                Some(b.capture_field(ctx, wrapper, 0)?)
            }
            _ => bail_internal!("missing callable operand"),
        };
        Ok((signature, operand))
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn call_instance(
        &mut self,
        ctx: &mut Context,
        target: crate::engine::types::InstanceId,
        values: &[Value],
    ) -> Result<Option<Value>> {
        CallTarget::Function(FunctionTarget::Direct(target)).invoke(
            self,
            ctx,
            None,
            None,
            CallArguments::Values(values),
        )
    }

    pub(super) fn packed_values(&mut self, ctx: &mut Context, args: &[Value]) -> Result<Value> {
        let items = (args.iter())
            .map(|&arg| self.box_json(ctx, arg))
            .collect::<Result<_>>()?;
        Ok(self.emit_value(ArrayNewOp::new(ctx, JsonType::get(ctx).into(), items), ctx))
    }

    pub(super) fn dispatch_packed(
        &mut self,
        ctx: &mut Context,
        callee: Value,
        receiver: Option<Value>,
        packed: Value,
        construct: bool,
    ) -> Result<Value> {
        let target = self
            .shapes
            .specialization
            .instances
            .dispatcher
            .ok_or_else(|| internal!("missing dynamic dispatcher"))?;
        let signature = self.signatures.solved.callee(target)?;
        let mode = self.boolean(ctx, construct);
        let index = self.intrinsic(ctx, Intrinsic::JsonFunctionIndex, vec![callee, mode]);
        let argc = self.array_length(ctx, packed);
        // `new` creates the receiver; a super call constructs one already begun.
        let creates = construct && receiver.is_none();
        let receiver = match receiver {
            Some(value) => self.box_json(ctx, value)?,
            None if construct => {
                self.intrinsic(ctx, Intrinsic::JsonConstructReceiver, vec![callee])
            }
            None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
        };
        let value = self
            .emit_signature_call(
                ctx,
                signature,
                vec![callee, receiver, argc, packed, index],
                None,
            )?
            .ok_or_else(|| internal!("missing dynamic result"))?;
        if creates {
            self.intrinsic_void(ctx, Intrinsic::JsonConstructFinish, vec![callee, receiver]);
        }
        Ok(if construct {
            self.intrinsic(ctx, Intrinsic::JsonConstructResult, vec![value, receiver])
        } else {
            value
        })
    }

    pub(super) fn construct_parent(
        &mut self,
        ctx: &mut Context,
        parent: Value,
        this: Value,
        packed: Value,
    ) -> Result<Value> {
        let proto = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![this]);
        let instance = self.dispatch_packed(ctx, parent, Some(this), packed, true)?;
        Ok(self.intrinsic(
            ctx,
            Intrinsic::JsonSuperResult,
            vec![instance, proto, parent],
        ))
    }

    pub(super) fn invoke_constructor(
        &mut self,
        ctx: &mut Context,
        constructor: Value,
        receiver: Option<Value>,
        args: Arguments<'s>,
    ) -> Result<Value> {
        let packed = self.pack_arguments(ctx, args)?;
        self.dispatch_packed(ctx, constructor, receiver, packed, true)
    }

    pub(super) fn pack_arguments(
        &mut self,
        ctx: &mut Context,
        args: Arguments<'s>,
    ) -> Result<Value> {
        let element = JsonType::get(ctx).into();
        if let Some(args) = args.plain() {
            let values = self.dynamic_arguments(ctx, args)?;
            return Ok(self.emit_value(ArrayNewOp::new(ctx, element, values), ctx));
        }
        let packed = self.emit_value(ArrayNewOp::new(ctx, element, vec![]), ctx);
        self.for_each_spread_arg(ctx, args, element, |b, ctx, value| {
            let value = b.box_json(ctx, value)?;
            b.emit(ArrayPushOp::new(ctx, packed, value), ctx);
            Ok(())
        })?;
        Ok(packed)
    }

    pub(super) fn dynamic_arguments(
        &mut self,
        ctx: &mut Context,
        args: &'s [Expr],
    ) -> Result<Vec<Value>> {
        args.iter()
            .map(|arg| self.dynamic_operand(ctx, arg))
            .collect()
    }
    pub(super) fn signature(&self, id: FuncId) -> Result<&'s Signature<'s>> {
        self.signatures
            .named
            .get(&id)
            .ok_or_else(|| internal!("unknown function {}", id))
    }

    /// Bind an argument, evaluating its default only when omitted or undefined.
    pub(super) fn bind_parameter(
        &mut self,
        ctx: &mut Context,
        param: &'s perry_hir::ir::Param,
        value: Option<Value>,
        binding: BindingType,
        is_never: bool,
    ) -> Result<()> {
        let slot = self.entry_slot(ctx, binding.carrier);
        let has_default = param
            .default
            .as_ref()
            .is_some_and(|expr| !matches!(expr, Expr::Undefined));
        let mut join = None;
        let value = match (value, &param.default) {
            (Some(value), Some(default))
                if has_default && admits_undefined(ctx, value.get_type(ctx)) =>
            {
                let absent = self.emit_value(IsUndefinedOp::new(ctx, value), ctx);
                let use_default = self.new_block(ctx, "default_then");
                let use_argument = self.new_block(ctx, "default_else");
                let done = self.new_block(ctx, "default_join");
                self.branch(ctx, absent, use_default, use_argument);
                self.switch_to(use_argument);
                let value = self.strip_undefined(ctx, value)?;
                let value = self.fit_binding(ctx, value, binding)?;
                self.store(ctx, slot, value);
                self.jump(ctx, done);
                self.switch_to(use_default);
                join = Some(done);
                self.expression_with(ctx, default, Some(binding.carrier))?
            }
            (Some(value), _) => value,
            (None, Some(default)) => self.expression_with(ctx, default, Some(binding.carrier))?,
            (None, None) => self.emit_value(UndefinedOp::with_type(ctx, binding.carrier), ctx),
        };
        if !self.terminated(ctx) {
            let value = if has_default {
                self.fit_binding(ctx, value, binding)?
            } else {
                self.fit(ctx, value, binding.carrier)?
            };
            self.store(ctx, slot, value);
            if let Some(done) = join {
                self.jump(ctx, done);
            }
        }
        if let Some(done) = join {
            self.switch_to(done);
        }
        self.locals
            .insert(param.id, LocalBinding::slot(slot, binding, is_never))?;
        if let Some(crate::engine::Storage::Boxed { ty, .. }) = self.local_storage(param.id) {
            let (record, payload) = self.shapes.box_layout(ctx, ty, false)?;
            let value = self.load(ctx, slot)?;
            let value = self.fit(ctx, value, payload)?;
            let value = self.emit_value(AllocOp::new(ctx, record, vec![value]), ctx);
            let binding = self.initialized_local(ctx, value);
            self.locals
                .insert(param.id, binding.captured(payload, false))?;
        }
        Ok(())
    }

    pub(super) fn bind_argument(
        &mut self,
        ctx: &mut Context,
        param: &program::ParamSig<'s>,
        value: Value,
    ) -> Result<()> {
        match param.origin {
            program::Parameter::Source(_, source)
            | program::Parameter::Count(source)
            | program::Parameter::Capture(source, _) => {
                let binding = if matches!(param.default(), Some((_, expr)) if !matches!(expr, Expr::Undefined))
                {
                    param.base
                } else {
                    param.binding
                };
                let value = if param.is_undefined {
                    self.absent_literal(ctx, false, Some(value.get_type(ctx)))?
                } else {
                    value
                };
                return self.bind_parameter(ctx, source, Some(value), binding, param.is_never);
            }
            program::Parameter::ClassEnvironment(id) => {
                self.frame.class_environment = Some((id, value))
            }
            program::Parameter::Receiver => {
                self.frame.this_slot = Some(self.initialized_local(ctx, value).slot);
            }
            program::Parameter::Environment(identity) => {
                let layout = self.shapes.environment(identity)?;
                for (slot, field) in self.shapes.specialization.instances.environment_fields
                    [layout.fields]
                    .iter()
                    .enumerate()
                {
                    use crate::engine::EnvironmentField;
                    match *field {
                        EnvironmentField::Receiver(_) => {
                            let receiver = self.capture_field(ctx, value, slot)?;
                            self.frame.this_slot = Some(self.initialized_local(ctx, receiver).slot);
                        }
                        EnvironmentField::ClassEnvironment(id) => {
                            self.frame.class_environment =
                                Some((id, self.capture_field(ctx, value, slot)?));
                        }
                        EnvironmentField::GeneratorProperties(_) => {
                            self.frame.generator_properties =
                                Some(self.capture_field(ctx, value, slot)?);
                        }
                        EnvironmentField::Capture { local, ty, cell } => {
                            let captured = self.capture_field(ctx, value, slot)?;
                            let mut binding = self.initialized_local(ctx, captured);
                            if let Some(init) = cell {
                                let deferred = init.admits_undefined();
                                let (_, payload) = self.shapes.box_layout(ctx, ty, deferred)?;
                                binding = binding.captured(payload, deferred);
                            }
                            self.locals.insert(local, binding)?;
                        }
                        EnvironmentField::Unit | EnvironmentField::Settler(_) => {}
                    }
                }
            }
            program::Parameter::Native | program::Parameter::NativeRest => {
                bail_internal!("native argument in source function")
            }
        }
        Ok(())
    }
    pub(super) fn invoke_site(
        &mut self,
        ctx: &mut Context,
        target: CallTarget,
        call: crate::source::SourceCall<'s>,
    ) -> Result<Option<Value>> {
        let args = CallArguments::Expressions(call.args);
        let crate::source::Callee::Value(callee) = call.callee else {
            return self.invoke_static_callee(ctx, target, call, args);
        };
        let throwing = target == CallTarget::ThrowTypeError;
        let mut receiver = None;
        let callable = if let Some((object, key)) = hir_compat::member(callee)
            && (throwing || target.needs_receiver())
        {
            let value = self.expression(ctx, object)?;
            let get = self.getter(callee)?;
            let callable = if matches!(
                self.site(callee)?.resolution,
                Some(crate::engine::solve::SiteResolution::DynamicMember(_))
            ) {
                let key = self.member_key(ctx, key)?;
                Some(self.dynamic_property(ctx, value, key, None)?)
            } else if target.needs_value() || get.is_some() {
                self.read_member(ctx, object, value, key, get)?
            } else {
                if let hir_compat::MemberKey::Computed(index, _) = key
                    && !self
                        .shapes
                        .specialization
                        .instances
                        .expressions()
                        .is_dispose_key(index)
                {
                    self.effect(ctx, index)?;
                }
                None
            };
            receiver = Some(self.defined(ctx, value)?);
            callable
        } else if target.needs_value() {
            Some(self.expression(ctx, callee)?)
        } else {
            self.discard_function_operand(ctx, callee)?;
            None
        };
        target.invoke(self, ctx, callable, receiver, args)
    }

    /// `f.call(receiver, ...)` or `f.apply(receiver, list)` calling the known functions `f`.
    pub(super) fn invoke_forwarded(
        &mut self,
        ctx: &mut Context,
        target: CallTarget,
        function: &'s Expr,
        receiver: Option<&'s Expr>,
        args: Arguments<'s>,
    ) -> Result<Option<Value>> {
        let callable = if target.needs_value() {
            Some(self.expression(ctx, function)?)
        } else {
            self.discard_function_operand(ctx, function)?;
            None
        };
        let receiver = match receiver {
            Some(expr) if target.needs_receiver() => Some(self.expression(ctx, expr)?),
            Some(expr) => {
                self.effect(ctx, expr)?;
                None
            }
            None if target.needs_receiver() => Some(self.absent_literal(ctx, false, None)?),
            None => None,
        };
        target.invoke(
            self,
            ctx,
            callable,
            receiver,
            CallArguments::Expressions(args),
        )
    }

    pub(super) fn invoke_arguments(
        &mut self,
        ctx: &mut Context,
        signature: &'s Signature<'s>,
        implicit: impl Iterator<Item = Value>,
        args: impl IntoIterator<Item = (&'s Expr, bool)>,
        result: Option<InlineResult>,
    ) -> Result<Option<Value>> {
        let values = self.bind_arguments(ctx, signature, 0, implicit, args, None)?;
        self.emit_signature_call(ctx, signature, values, result)
    }

    pub(super) fn clear_timer_args(
        &mut self,
        ctx: &mut Context,
        has_handle: bool,
        args: &'s [Expr],
    ) -> Result<()> {
        let mut handle = None;
        for (i, arg) in args.iter().enumerate() {
            if i == 0 && has_handle {
                handle = Some(self.expression(ctx, arg)?);
            } else {
                self.discard_function_operand(ctx, arg)?;
            }
        }
        if let Some(handle) = handle {
            self.clear_timer(ctx, handle)?;
        }
        Ok(())
    }

    pub(super) fn iterator_call(
        &mut self,
        ctx: &mut Context,
        method: Value,
        object: Value,
        args: &[Value],
    ) -> Result<Value> {
        let packed = self.packed_values(ctx, args)?;
        let result = self.dispatch_packed(ctx, method, Some(object), packed, false)?;
        self.intrinsic_void(ctx, Intrinsic::JsonCheckObject, vec![result]);
        Ok(result)
    }

    fn delegate(
        &mut self,
        ctx: &mut Context,
        iter: &'s Expr,
        op: hir_compat::Delegate<'s>,
    ) -> Result<Value> {
        use hir_compat::Delegate;
        let iter = self.dynamic_operand(ctx, iter)?;
        let (name, input) = match op {
            Delegate::Kind(kind) => {
                self.dynamic_operand(ctx, kind)?;
                return Ok(self.number(ctx, 2.0));
            }
            Delegate::Step(method, value) => {
                let method = self.dynamic_operand(ctx, method)?;
                let value = self.dynamic_operand(ctx, value)?;
                return self.iterator_call(ctx, method, iter, &[value]);
            }
            Delegate::Return(value) => ("return", value),
            Delegate::Throw(value) => ("throw", value),
        };
        let value = self.dynamic_operand(ctx, input)?;
        let method = self.named_property(ctx, iter, name)?;
        let absent = self.is_nullish(ctx, method)?;
        self.choose(
            ctx,
            iter.get_type(ctx),
            absent,
            |b, ctx| {
                if matches!(op, Delegate::Throw(_)) {
                    let close = b.named_property(ctx, iter, "return")?;
                    let missing = b.is_nullish(ctx, close)?;
                    let present = b.not(ctx, missing);
                    let fail = b.enter_case(ctx, present);
                    b.iterator_call(ctx, close, iter, &[])?;
                    b.jump(ctx, fail);
                    b.switch_to(fail);
                    b.raise_error(ctx, ErrorKind::TypeError, "Iterator has no throw method");
                }
                Ok(b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]))
            },
            |b, ctx| b.iterator_call(ctx, method, iter, &[value]),
        )
    }

    pub(super) fn call(
        &mut self,
        ctx: &mut Context,
        callee: &'s Expr,
        args: &'s [Expr],
        byte_offset: u32,
    ) -> Result<Option<Value>> {
        if let Some((local, value)) = hir_compat::checked_local(callee, args) {
            let value = value.map(|value| self.expression(ctx, value)).transpose()?;
            self.load(ctx, self.local(local)?)?;
            return Ok(value);
        }
        if let Some(call) = hir_compat::runtime_call(callee, args) {
            return match call {
                RuntimeCall::AppendArraySlot(array, value) => {
                    let array = self.defined_operand(ctx, array)?;
                    self.append_slot(ctx, array, value)?;
                    Ok(None)
                }
                RuntimeCall::CopyArraySlots(first, rest) => {
                    let first = self.defined_operand(ctx, first)?;
                    let element = self.array_element(ctx, first)?;
                    let mut sources = Vec::with_capacity(rest.len() + 1);
                    sources.push(first);
                    for source in rest {
                        let source = self.defined_operand(ctx, source)?;
                        sources.push(self.array_of(ctx, source, element)?);
                    }
                    Ok(Some(
                        self.emit_value(ConcatOp::from_sources(ctx, sources), ctx),
                    ))
                }
                RuntimeCall::Delegate(iter, op) => self.delegate(ctx, iter, op).map(Some),
                RuntimeCall::Literal(op, args) => self.literal_operation(ctx, op, args),
                RuntimeCall::Unresolved(ident) => Err(self.shapes.annotate_byte_offset(
                    diag!(codes::TYPE_MISMATCH, "cannot find name '{ident}'"),
                    byte_offset,
                    ident.len() as u32,
                )),
                RuntimeCall::Uninitialized(name) => {
                    self.raise_error(
                        ctx,
                        ErrorKind::ReferenceError,
                        &format!("Cannot access '{name}' before initialization"),
                    );
                    Ok(Some(self.never_value(ctx)))
                }
                RuntimeCall::MapStorage(rows) => {
                    let rows = self.defined_operand(ctx, rows)?;
                    let storage = perry_mir::typed::<ArrayType>(ctx, rows.get_type(ctx))
                        .ok_or_else(|| internal!("expected a Map storage array"))?;
                    let record = perry_mir::typed::<RecordType>(ctx, storage.deref(ctx).element())
                        .ok_or_else(|| internal!("expected a Map storage tuple"))?;
                    let record = record.deref(ctx);
                    let fields = record.fields().to_diag(ctx)?;
                    let [(_, key), (_, value), _, _] = fields else {
                        return Err(internal!("invalid Map storage tuple"));
                    };
                    let entries = super::collections::EntryTypes::Map(*key, *value);
                    drop(record);
                    let layout = self.shapes.collection_type(ctx, entries)?;
                    let len = self.array_length(ctx, rows);
                    let epoch = self.number(ctx, 0.0);
                    Ok(Some(self.emit_value(
                        AllocOp::new(ctx, layout.boxed, vec![rows, len, len, epoch]),
                        ctx,
                    )))
                }
                RuntimeCall::Iterator(source, method, array) => {
                    let source = self.defined_operand(ctx, source)?;
                    let ty = source.get_type(ctx);
                    if kind(ctx, source)? == Kind::Array
                        || self.shapes.collection_box(ctx, ty).is_some()
                    {
                        return self.iterator_method(ctx, source, method).map(Some);
                    }
                    let source = self.box_json(ctx, source)?;
                    use crate::collections::IteratorMethod::*;
                    let index = match method {
                        Values => 0,
                        Keys => 1,
                        Entries => 2,
                    };
                    let index = self.i32(ctx, if array { index } else { index + 4 });
                    Ok(Some(self.intrinsic(
                        ctx,
                        Intrinsic::JsonIterNew,
                        vec![source, index],
                    )))
                }
                RuntimeCall::CollectionEpoch => Ok(Some(self.number(ctx, 0.0))),
                RuntimeCall::CollectionCursor { collection, index } => {
                    let collection = self.expression(ctx, collection)?;
                    let index = self.expression(ctx, index)?;
                    let len = self.array_length(ctx, collection);
                    let in_bounds = self.compare(ctx, CompareKind::Lt, index, len);
                    let absent = self.number(ctx, -1.0);
                    self.choose(
                        ctx,
                        FP64Type::get(ctx).into(),
                        in_bounds,
                        |_, _| Ok(index),
                        |_, _| Ok(absent),
                    )
                    .map(Some)
                }
                RuntimeCall::ExitCode(args) => {
                    let [code] = args else {
                        bail_diag!(codes::TYPE_MISMATCH, "process.exitCode takes one value");
                    };
                    let code = self.expression(ctx, code)?;
                    let code =
                        self.checked_number(ctx, code, "process.exitCode must be a number")?;
                    self.intrinsic_void(ctx, Intrinsic::ExitCodeSet, vec![code]);
                    Ok(None)
                }
                RuntimeCall::Intrinsic(op, args) => self.bridged_intrinsic(ctx, op, args),
                RuntimeCall::Is(..)
                | RuntimeCall::CaptureFree
                | RuntimeCall::NativeTypedArray { .. }
                | RuntimeCall::RepresentedAs
                | RuntimeCall::MatchingArrays => {
                    bail_internal!("type predicate outside a folded site")
                }
            };
        }
        if let Expr::PropertyGet {
            object, property, ..
        } = callee
            && matches!(**object, Expr::GlobalGet(0))
        {
            if property == "fetch" {
                return self.fetch(ctx, args).map(Some);
            }
            let intrinsic = match property.as_str() {
                "log" | "info" | "debug" => Intrinsic::PrintOut,
                "error" | "warn" => Intrinsic::PrintErr,
                other => bail_unsupported!("console.{other} is not supported yet"),
            };
            let line = self.console_line(ctx, args)?;
            self.call_intrinsic(ctx, intrinsic, vec![line]);
            return Ok(None);
        }
        if let Some((object, property)) = hir_compat::member(callee)
            && (property.name().is_some()
                || self
                    .shapes
                    .specialization
                    .instances
                    .expressions()
                    .receiver(object)
                    .is_some())
        {
            return self.method(ctx, object, property.name(), args);
        }
        if hir_compat::is_import_initializer(callee) {
            // Module initialization of a named built-in import (`Writable`): nothing to run.
            return Ok(None);
        }
        if let Expr::ExternFuncRef { name, .. } = callee {
            match self.shapes.symbol(callee).and_then(|s| s.import) {
                Some(Imported::TimeoutPromise) => return self.timer(ctx, args).map(Some),
                Some(Imported::Writable) => {
                    bail_unsupported!("Writable is a class; only Writable.toWeb is supported")
                }
                Some(Imported::WriteFile) => return self.write_file(ctx, args).map(Some),
                Some(Imported::Path(op, label)) => {
                    let path = self.fs_path(ctx, args)?;
                    ensure_unsupported!(
                        args.len() == 1,
                        "{label} options are not supported yet (recursive, withFileTypes)"
                    );
                    return Ok(Some(self.intrinsic(ctx, op, vec![path])));
                }
                Some(Imported::Foreign(signature)) => {
                    return self.import_call(ctx, signature, args, foreign::CallKind::Function);
                }
                _ if let Some(signature) = self.shapes.decls.world.function(name) => {
                    return self.import_call(ctx, signature, args, foreign::CallKind::Function);
                }
                _ => {}
            }
        }
        if let Expr::ExternFuncRef { name, .. } = callee
            && name == "structuredClone"
        {
            let [arg] = args else {
                bail_diag!(
                    codes::TYPE_MISMATCH,
                    "structuredClone requires one argument"
                );
            };
            let val = self.expression(ctx, arg)?;
            return self.clone_structured_value(ctx, val).map(Some);
        }
        if let Expr::FuncRef(id) = callee {
            return self.invoke_arguments(
                ctx,
                self.signature(*id)?,
                std::iter::empty(),
                Arguments::Plain(args),
                None,
            );
        }
        let error = match callee {
            Expr::ExternFuncRef { name, .. } => unsupported!(
                "call to external or unresolved function '{name}' is not supported yet"
            ),
            _ => unsupported!("cannot resolve the target of this call"),
        };
        Err(self.shapes.annotate_call(error, byte_offset))
    }

    pub(super) fn emit_signature_call(
        &mut self,
        ctx: &mut Context,
        signature: &'s Signature<'s>,
        values: Vec<Value>,
        expected: Option<InlineResult>,
    ) -> Result<Option<Value>> {
        if let Body::Inline(function) = signature.body {
            ensure_unsupported!(
                !signature.is_async && !self.inline_functions.contains(&function.id),
                "recursive or async calls to capturing function '{}' require a persistent environment",
                function.name
            );
            self.inline_functions.push(function.id);
            let result =
                self.with_inline_scope(ctx, function.id, self.frame.this_slot, |this, ctx| {
                    for (index, param) in signature.binding_order() {
                        this.bind_argument(ctx, param, values[index])?;
                    }
                    let result = expected.unwrap_or_else(|| {
                        signature
                            .result
                            .map_or(InlineResult::Void, |ty| InlineResult::Declared(ty.carrier))
                    });
                    this.inline_body(
                        ctx,
                        this.shapes.specialization.templates[function.template].body,
                        result,
                    )
                });
            self.inline_functions.pop();
            return result;
        }
        if signature.is_async {
            let result = signature
                .result
                .ok_or_else(|| Diagnostic::internal("async function must settle one result"))?;
            return Ok(Some(self.emit_value(
                AsyncCallOp::new(ctx, signature.name.clone(), values, result.carrier),
                ctx,
            )));
        }
        let op = CallOp::new(
            ctx,
            signature.name.clone(),
            values,
            signature.carrier_results(),
        );
        let op = self.emit(op, ctx);
        let Some(result_ty) = signature.result else {
            return Ok(None);
        };
        let mut value = op.get_operation().deref(ctx).get_result(0);
        if let Some(int_ty) = result_ty.integer {
            value = self.wrap_integer(ctx, value, int_ty, result_ty.carrier);
        }
        if signature.returns_never {
            self.never_values.insert(value);
        }
        Ok(Some(value))
    }

    pub(super) fn clone_structured_value(
        &mut self,
        ctx: &mut Context,
        val: Value,
    ) -> Result<Value> {
        let ty = val.get_type(ctx);
        if perry_mir::typed::<ArrayType>(ctx, ty).is_some() {
            return Ok(self.emit_value(ConcatOp::from_sources(ctx, vec![val]), ctx));
        }
        if let Some(rec) = perry_mir::typed::<RecordType>(ctx, ty) {
            return self.copy_record(ctx, val, rec, |b, ctx, value, _| {
                b.clone_structured_value(ctx, value)
            });
        }
        Ok(val)
    }

    fn narrow_result_expected(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: TypeHandle,
    ) -> Result<Option<TypeHandle>> {
        let Some(record) = perry_mir::typed::<RecordType>(ctx, expected) else {
            return Ok(None);
        };
        let fields = {
            let binding = record.deref(ctx);
            let Ok(fields) = binding.fields() else {
                return Ok(None);
            };
            fields.to_vec()
        };
        let has_ok = fields.iter().any(|(name, ty)| {
            name == perry_mir::RESULT_TAG
                && ty
                    .deref(ctx)
                    .downcast_ref::<IntegerType>()
                    .is_some_and(|int| int.width() == 1)
        });
        if !has_ok
            || !fields.iter().all(|(name, _)| {
                name == perry_mir::RESULT_TAG || perry_mir::RESULT_PAYLOADS.contains(&name.as_str())
            })
        {
            return Ok(None);
        }
        let Some(pairs) = self.object_literal_pairs(expr) else {
            return Ok(None);
        };
        let present: Vec<&str> = pairs.map(|(k, _)| k).collect();
        if present.len() >= fields.len() {
            return Ok(None);
        }
        let mut narrowed = Vec::with_capacity(present.len());
        for (name, ty) in fields {
            if present.contains(&name.as_str()) {
                narrowed.push((name, ty));
            } else if !absence(ctx, ty).is_some_and(|abs| abs.admits_undefined()) {
                return Ok(None);
            }
        }
        if narrowed.len() != present.len() {
            return Ok(None);
        }
        Ok(Some(self.shapes.mir_record(ctx, narrowed)?.into()))
    }

    pub(super) fn static_call(
        &mut self,
        ctx: &mut Context,
        method: crate::source::StaticMethod,
        args: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        use crate::source::StaticMethod::*;
        let expected_settled = expected.and_then(|ty| {
            perry_mir::typed::<PromiseType>(ctx, present_type(ctx, ty))
                .map(|p| p.deref(ctx).value())
        });
        match method {
            PerformanceNow => {
                for arg in args {
                    self.expression(ctx, arg)?;
                }
                Ok(self.intrinsic(ctx, Intrinsic::PerformanceNow, vec![]))
            }
            Resolve if args.is_empty() => {
                let undef = self.absent_literal(ctx, false, expected_settled)?;
                Ok(self.emit_value(PromiseResolvedOp::new(ctx, undef), ctx))
            }
            Resolve | Reject => {
                let [value] = args else {
                    let name = if matches!(method, Resolve) {
                        "resolve"
                    } else {
                        "reject"
                    };
                    bail_unsupported!("Promise.{name} is not supported yet")
                };
                if matches!(method, Resolve) {
                    let narrowed = match expected_settled {
                        Some(target) => self.narrow_result_expected(ctx, value, target)?,
                        None => None,
                    };
                    let value = self.expression_with(ctx, value, narrowed.or(expected_settled))?;
                    let value = match expected_settled {
                        Some(target)
                            if !present_type(ctx, value.get_type(ctx))
                                .deref(ctx)
                                .is::<PromiseType>()
                                && !perry_mir::accepts_import_input(
                                    ctx,
                                    value.get_type(ctx),
                                    target,
                                ) =>
                        {
                            self.fit(ctx, value, target)?
                        }
                        _ => value,
                    };
                    self.as_promise_value(ctx, value)
                } else {
                    let reason = self.throw_operand(ctx, value)?;
                    let settled = expected_settled.unwrap_or_else(|| void_type(ctx));
                    Ok(self.emit_value(PromiseRejectedOp::new(ctx, reason, settled), ctx))
                }
            }
            Combine(combinator) => {
                let [inputs] = args else {
                    let name = match combinator {
                        Combinator::All => "all",
                        Combinator::AllSettled => "allSettled",
                        Combinator::Race => "race",
                    };
                    bail_diag!(codes::TYPE_MISMATCH, "Promise.{name} takes one array");
                };
                let inputs = self.combinator_inputs(ctx, inputs)?;
                let op = PromiseCombinatorOp::new(ctx, combinator, inputs).ok_or_else(|| {
                    unsupported!("Promise combinators take an array of promises of one type")
                })?;
                Ok(self.emit_value(op, ctx))
            }
            Unsupported(id) => Err(Diagnostic::unsupported(
                self.shapes.types.source.name_str(id).to_owned(),
            )),
        }
    }

    fn combinator_inputs(&mut self, ctx: &mut Context, inputs: &'s Expr) -> Result<Value> {
        use crate::lower::control_flow::{ArrayOutput, Holes, Input};
        let Expr::Array(items, _) = inputs else {
            let array = self.expression(ctx, inputs)?;
            let element = perry_mir::typed::<ArrayType>(ctx, array.get_type(ctx))
                .map(|a| a.deref(ctx).element());
            if !self.shapes.specialization.sparse_arrays
                && element.is_some_and(|e| e.deref(ctx).is::<PromiseType>())
            {
                return Ok(array);
            }
            let (input, target) = if let Some(elem) = element {
                (Input::Array(array, Holes::Dense), Some(elem))
            } else {
                (self.iterable_input(ctx, array)?, None)
            };
            return self.collect_items(ctx, input, |b, ctx, item, _, _| {
                let item = match target {
                    Some(ty) => b.fit(ctx, item, ty)?,
                    None => item,
                };
                Ok(ArrayOutput::Item(b.as_promise_value(ctx, item)?))
            });
        };
        let mut inputs = Vec::with_capacity(items.len());
        let mut item_settled = Vec::with_capacity(items.len());
        for item in items {
            if matches!(
                self.site(item)?.resolution,
                Some(crate::engine::solve::SiteResolution::Static(
                    crate::source::StaticMethod::Reject
                ))
            ) && let Some(([reason], _)) = hir_compat::call_arguments(item)
            {
                inputs.push(CombinatorInput::Reject(self.throw_operand(ctx, reason)?));
            } else {
                let value = self.expression(ctx, item)?;
                let ty = value.get_type(ctx);
                let elem_ty = if let Some(promise) =
                    perry_mir::typed::<PromiseType>(ctx, present_type(ctx, ty))
                {
                    let inner = promise.deref(ctx).value();
                    match absence(ctx, ty) {
                        Some(states) => crate::lower::coerce::admitting(ctx, inner, states),
                        None => inner,
                    }
                } else {
                    ty
                };
                item_settled.push(elem_ty);
                inputs.push(CombinatorInput::Lowered(value));
            }
        }
        let settled = if let Some((&first, rest)) = item_settled.split_first() {
            let inner = present_type(ctx, first);
            let mut states = absence(ctx, first);
            let mut uniform = true;
            for &ty in rest {
                let ty_inner = present_type(ctx, ty);
                if ty_inner != inner {
                    uniform = false;
                    break;
                }
                states = perry_mir::Absence::join_optional(states, absence(ctx, ty));
            }
            if uniform {
                states.map_or(inner, |states| {
                    perry_mir::OptionalType::get_with(ctx, inner, states).into()
                })
            } else {
                JsonType::get(ctx).into()
            }
        } else {
            void_type(ctx)
        };
        let promise: TypeHandle = PromiseType::get(ctx, settled).into();
        let mut values = Vec::with_capacity(items.len());
        for input in inputs {
            let value = match input {
                CombinatorInput::Lowered(value) => value,
                CombinatorInput::Reject(reason) => {
                    self.emit_value(PromiseRejectedOp::new(ctx, reason, settled), ctx)
                }
            };
            let value = if value.get_type(ctx) == promise {
                value
            } else if present_type(ctx, value.get_type(ctx))
                .deref(ctx)
                .is::<PromiseType>()
            {
                self.coerce_promise(ctx, value, settled)?
            } else {
                let value = self.fit(ctx, value, settled)?;
                self.emit_value(PromiseResolvedOp::new(ctx, value), ctx)
            };
            values.push(value);
        }
        Ok(self.emit_value(ArrayNewOp::new(ctx, promise, values), ctx))
    }
}

enum CombinatorInput {
    Lowered(Value),
    Reject(Value),
}
