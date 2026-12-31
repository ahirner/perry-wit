//! Calls: module functions, WIT imports, imported built-ins and `Promise` statics.
use super::*;
use crate::engine::decisions::{CallTarget, FunctionTarget};
use crate::engine::types::{BoxedId, InstanceId};
use crate::lower::{hir_compat::RuntimeCall, signature::InlineResult};
use signature::CallArguments;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn invoke(
        &mut self,
        ctx: &mut Context,
        target: CallTarget,
        value: Option<Value>,
        receiver: Option<Value>,
        args: CallArguments<'s, '_>,
    ) -> Result<Option<Value>> {
        let Some(function) = target.callee() else {
            if let CallArguments::Expressions(args) = args {
                for (arg, spread) in Arguments::expand(args) {
                    if spread {
                        self.call_spread_input(ctx, arg, None)?;
                    } else {
                        self.discard_function_operand(ctx, arg)?;
                    }
                }
            }
            return Ok(Some(self.raise_non_callable(ctx)));
        };
        let (signature, callee) = self.bind_callee(ctx, function, value)?;
        if matches!(function, FunctionTarget::Boxed) {
            let callee = callee.ok_or_else(|| internal!("missing dynamic callee"))?;
            let callee = self.box_json(ctx, callee)?;
            if let (Some(receiver), CallArguments::Expressions(Arguments::Plain(items))) =
                (receiver, &args)
                && let Some(result) = self.iterator_invocation(ctx, callee, receiver, items)?
            {
                return Ok(Some(result));
            }
            let packed = match args {
                CallArguments::Expressions(args) => self.pack_arguments(ctx, args)?,
                CallArguments::Values(values) => self.packed_values(ctx, values)?,
            };
            return self
                .dispatch_packed(ctx, callee, packed, Invocation::Call(receiver))
                .map(Some);
        }
        let receiver = if target.needs_receiver() {
            Some(receiver.ok_or_else(|| internal!("missing call receiver"))?)
        } else {
            None
        };
        let prefix = callee.into_iter().chain(receiver);
        match args {
            CallArguments::Expressions(args) => {
                self.invoke_arguments(ctx, signature, prefix, args, None)
            }
            CallArguments::Values(args) => {
                self.invoke_arguments(ctx, signature, prefix.chain(args.iter().copied()), [], None)
            }
        }
    }

    fn bind_callee(
        &mut self,
        ctx: &mut Context,
        target: FunctionTarget,
        value: Option<Value>,
    ) -> Result<(&'s Signature<'s>, Option<Value>)> {
        let signature = self.definitions.solved.callee(target)?;
        let operand = match (target, value) {
            (FunctionTarget::Direct(_), _) => None,
            (FunctionTarget::Dispatcher(_) | FunctionTarget::Boxed, Some(value)) => Some(value),
            (FunctionTarget::Closure(_), Some(value)) => {
                let wrapper = self.defined(ctx, value)?;
                Some(self.capture_field(ctx, wrapper, 0)?)
            }
            _ => bail_internal!("missing callable operand"),
        };
        Ok((signature, operand))
    }

    pub(super) fn call_instance(
        &mut self,
        ctx: &mut Context,
        target: crate::engine::types::InstanceId,
        values: &[Value],
    ) -> Result<Option<Value>> {
        self.invoke(
            ctx,
            CallTarget::Function(FunctionTarget::Direct(target)),
            None,
            None,
            CallArguments::Values(values),
        )
    }

    pub(super) fn packed_values(&mut self, ctx: &mut Context, args: &[Value]) -> Result<Value> {
        let items = (args.iter())
            .map(|&arg| self.box_json(ctx, arg))
            .collect::<Result<_>>()?;
        Ok(self
            .mir
            .emit_value(ArrayNewOp::new(ctx, JsonType::get(ctx).into(), items), ctx))
    }

    pub(super) fn dispatch_packed(
        &mut self,
        ctx: &mut Context,
        callee: Value,
        packed: Value,
        invocation: Invocation,
    ) -> Result<Value> {
        let signature = self.definitions.solved.callee(FunctionTarget::Boxed)?;
        let construct = !matches!(invocation, Invocation::Call(_));
        let mode = self.mir.boolean(ctx, construct);
        let receiver = match invocation {
            Invocation::Call(Some(value)) | Invocation::Super(value) => {
                self.box_json(ctx, value)?
            }
            Invocation::Call(None) => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
            Invocation::Construct(requested) => self.intrinsic(
                ctx,
                Intrinsic::JsonConstructReceiver,
                vec![callee, requested],
            ),
        };
        let value = self
            .emit_signature_call(ctx, signature, vec![callee, receiver, packed, mode], None)?
            .ok_or_else(|| internal!("missing dynamic result"))?;
        let requested = match invocation {
            Invocation::Call(_) => return Ok(value),
            Invocation::Construct(target) => target,
            Invocation::Super(_) => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
        };
        Ok(self.intrinsic(
            ctx,
            Intrinsic::JsonConstructResult,
            vec![callee, requested, receiver, value],
        ))
    }

    pub(super) fn invoke_constructor(
        &mut self,
        ctx: &mut Context,
        constructor: Value,
        args: Arguments<'s>,
        new_target: Option<&'s Expr>,
    ) -> Result<Value> {
        let packed = self.pack_arguments(ctx, args)?;
        let target = match new_target {
            Some(expr) => self.dynamic_operand(ctx, expr)?,
            None => constructor,
        };
        self.dispatch_packed(ctx, constructor, packed, Invocation::Construct(target))
    }

    pub(super) fn pack_arguments(
        &mut self,
        ctx: &mut Context,
        args: Arguments<'s>,
    ) -> Result<Value> {
        let element = JsonType::get(ctx).into();
        if let Arguments::Packed(list) = args {
            let list = self.expression(ctx, list)?;
            return self.array_of(ctx, list, element);
        }
        if let Some(args) = args.plain() {
            let values = self.dynamic_arguments(ctx, args)?;
            return Ok(self
                .mir
                .emit_value(ArrayNewOp::new(ctx, element, values), ctx));
        }
        let packed = self
            .mir
            .emit_value(ArrayNewOp::new(ctx, element, vec![]), ctx);
        self.for_each_spread_arg(ctx, args, element, |b, ctx, value| {
            let value = b.box_json(ctx, value)?;
            b.mir.emit(ArrayPushOp::new(ctx, packed, value), ctx);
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
        self.definitions
            .named
            .get(&id)
            .ok_or_else(|| internal!("unknown function {}", id))
    }

    pub(super) fn bind_value(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        binding: BindingType,
        value: Value,
    ) -> Result<()> {
        if let Some(crate::engine::Storage::Boxed { ty, local }) = self.local_storage(id) {
            let layout = self.shapes.box_layout(ctx, ty, local)?;
            return self.declare_cell(ctx, id, layout, value, true);
        }
        let slot = self.declare_slot(ctx, id, LocalBinding::slot(binding.carrier, binding))?;
        let value = self.fit(ctx, value, binding.carrier)?;
        self.mir.store(ctx, slot, value);
        Ok(())
    }

    pub(super) fn bind_argument(
        &mut self,
        ctx: &mut Context,
        param: &signature::ParamSig<'s>,
        value: Value,
    ) -> Result<()> {
        match param.origin {
            signature::Parameter::Source(source)
            | signature::Parameter::Arguments(source, _)
            | signature::Parameter::Capture(source, _) => {
                self.bind_value(ctx, source.id, param.binding, value)?;
            }
            signature::Parameter::ClassEnvironment(id) => {
                self.frame.class_environment = Some((id, value))
            }
            signature::Parameter::Receiver => {
                self.frame.this = This::Bound(value);
            }
            signature::Parameter::Environment(identity) => {
                let layout = self.shapes.environment(identity)?;
                for (slot, field) in self.definitions.plan.instances.environment_fields
                    [layout.fields]
                    .iter()
                    .enumerate()
                {
                    use crate::engine::EnvironmentField;
                    match *field {
                        EnvironmentField::Receiver(_) => {
                            let receiver = self.capture_field(ctx, value, slot)?;
                            self.frame.this = This::Bound(receiver);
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
                            if cell {
                                binding = binding.captured(self.shapes.box_layout(ctx, ty, local)?);
                            }
                            self.bindings.insert(local, binding)?;
                        }
                        EnvironmentField::Unit | EnvironmentField::Settler(_) => {}
                    }
                }
            }
            signature::Parameter::Native | signature::Parameter::NativeRest => {
                bail_internal!("native argument in source function")
            }
        }
        Ok(())
    }

    fn call_operand(
        &mut self,
        ctx: &mut Context,
        target: CallTarget,
        expr: &'s Expr,
    ) -> Result<Option<Value>> {
        if target.needs_value() {
            return self.expression(ctx, expr).map(Some);
        }
        self.discard_function_operand(ctx, expr)?;
        Ok(None)
    }

    pub(super) fn invoke_site(
        &mut self,
        ctx: &mut Context,
        target: CallTarget,
        call: crate::source::SourceCall<'s>,
    ) -> Result<Option<Value>> {
        use crate::source::Callee;
        let args = CallArguments::Expressions(call.args);
        let callee = match call.callee {
            Callee::Value(callee) => callee,
            Callee::Apply { function, receiver } => {
                return self.invoke_forwarded(ctx, target, function, receiver, call.args);
            }
            Callee::New {
                constructor,
                new_target,
            } => {
                let callee = self.dynamic_operand(ctx, constructor)?;
                return self
                    .invoke_constructor(ctx, callee, call.args, new_target)
                    .map(Some);
            }
            Callee::Builtin(function @ ("bigintAsIntN" | "bigintAsUintN"))
                if let Some([bits, value]) = call.args.plain()
                    && let Some(width @ 1..=64) = hir_compat::literal_count(bits) =>
            {
                let value = self.expression(ctx, value)?;
                if value.get_type(ctx).deref(ctx).is::<BigIntType>() {
                    let signed = function == "bigintAsIntN";
                    return Ok(Some(self.low_bits(ctx, value, width, signed)));
                }
                let bits = self.mir.number(ctx, width.into());
                let args = CallArguments::Values(&[bits, value]);
                return self.invoke(ctx, target, None, None, args);
            }
            _ => return self.invoke_static_callee(ctx, target, call, args),
        };
        let throwing = target == CallTarget::ThrowTypeError;
        let (callable, receiver) = if let Some((object, key)) = hir_compat::member(callee)
            && (throwing || target.needs_receiver())
        {
            let value = self.expression(ctx, object)?;
            let resolution = self.site(callee)?.resolution;
            if let CallTarget::Builtin { direct, original } = target {
                let receiver = self.defined(ctx, value)?;
                let (method, _) = self.read_member(ctx, callee, receiver, key, resolution)?;
                let method = method.ok_or_else(|| internal!("missing built-in method"))?;
                let args = call
                    .args
                    .plain()
                    .ok_or_else(|| internal!("spread arguments of a built-in method"))?;
                return self
                    .invoke_replaceable(ctx, method, (direct, original), receiver, args)
                    .map(Some);
            }
            let (callable, read_base) = if target.needs_value()
                || resolution.is_some_and(|site| site.requires_member_read())
            {
                self.read_member(ctx, callee, value, key, resolution)?
            } else {
                let sites = self.definitions.plan.instances.expressions();
                if let hir_compat::MemberKey::Computed(index, _) = key
                    && !sites.is_dispose_key(index)
                {
                    self.effect(ctx, index)?;
                }
                (None, value)
            };
            let base = match target {
                CallTarget::Method(FunctionTarget::Boxed) => read_base,
                _ => value,
            };
            (callable, Some(self.defined(ctx, base)?))
        } else {
            (self.call_operand(ctx, target, callee)?, None)
        };
        self.invoke(ctx, target, callable, receiver, args)
    }

    fn low_bits(&mut self, ctx: &mut Context, value: Value, width: u32, signed: bool) -> Value {
        let mask = self.bigint_constant(ctx, u64::MAX >> (64 - width));
        let bits = self.mir.binary(ctx, BinaryKind::And, value, mask);
        if !signed {
            return bits;
        }
        let sign = self.bigint_constant(ctx, 1 << (width - 1));
        let flipped = self.mir.binary(ctx, BinaryKind::Xor, bits, sign);
        self.mir.binary(ctx, BinaryKind::Sub, flipped, sign)
    }

    /// Call the built-in `original` through its instance `direct` while `method` still is that
    /// function, and `method` otherwise.
    fn invoke_replaceable(
        &mut self,
        ctx: &mut Context,
        method: Value,
        (direct, original): (InstanceId, BoxedId),
        receiver: Value,
        args: &'s [Expr],
    ) -> Result<Value> {
        let args = (args.iter())
            .map(|arg| self.expression(ctx, arg))
            .collect::<Result<Vec<_>>>()?;
        let slot = self.builtin_slot(ctx, original)?;
        let original = self.load_initialized(ctx, slot)?;
        let unchanged = self.intrinsic(ctx, Intrinsic::JsonStrictEqual, vec![method, original]);
        let json = JsonType::get(ctx).into();
        self.choose(
            ctx,
            json,
            unchanged,
            |b, ctx| match b.call_instance(ctx, direct, &[&[receiver], &*args].concat())? {
                Some(value) => b.box_json(ctx, value),
                None => Ok(b.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
            },
            |b, ctx| {
                let packed = b.packed_values(ctx, &args)?;
                b.dispatch_packed(ctx, method, packed, Invocation::Call(Some(receiver)))
            },
        )
    }

    /// `f.call(receiver, ...)` or `f.apply(receiver, list)` calling the known functions `f`.
    fn invoke_forwarded(
        &mut self,
        ctx: &mut Context,
        target: CallTarget,
        function: &'s Expr,
        receiver: Option<&'s Expr>,
        args: Arguments<'s>,
    ) -> Result<Option<Value>> {
        let callable = self.call_operand(ctx, target, function)?;
        let receiver = match receiver {
            Some(expr) if target.needs_receiver() => Some(self.expression(ctx, expr)?),
            Some(expr) => {
                self.effect(ctx, expr)?;
                None
            }
            None if target.needs_receiver() => {
                Some(self.absent_literal(ctx, Absent::Undefined, None)?)
            }
            None => None,
        };
        self.invoke(
            ctx,
            target,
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
        let values = self.bind_arguments(ctx, signature, 0, implicit.enumerate(), args, None)?;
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

    pub(super) fn call(
        &mut self,
        ctx: &mut Context,
        callee: &'s Expr,
        args: &'s [Expr],
        byte_offset: u32,
    ) -> Result<Option<Value>> {
        if let Some(call) = hir_compat::runtime_call(callee, args) {
            return match call {
                RuntimeCall::ToNumeric(expr) => {
                    let value = self.expression(ctx, expr)?;
                    let [number] = self.map_numeric(ctx, value, |_, _, value, _| Ok([value]))?;
                    Ok(Some(number))
                }
                RuntimeCall::AppendArraySlot(array, value) => {
                    let array = self.defined_operand(ctx, array)?;
                    self.append_slot(ctx, array, value)?;
                    Ok(None)
                }
                RuntimeCall::CopyArraySlots(first, rest) => {
                    let first = self.defined_operand(ctx, first)?;
                    let element = self.mir.array_element(ctx, first)?;
                    let mut sources = Vec::with_capacity(rest.len() + 1);
                    sources.push(first);
                    for source in rest {
                        let source = self.defined_operand(ctx, source)?;
                        sources.push(self.array_of(ctx, source, element)?);
                    }
                    Ok(Some(
                        self.mir
                            .emit_value(ConcatOp::from_sources(ctx, sources), ctx),
                    ))
                }
                RuntimeCall::Literal(op, args) => self.literal_operation(ctx, op, args),
                RuntimeCall::Unresolved(ident, _) => Err(self.shapes.annotate_byte_offset(
                    diag!(codes::TYPE_MISMATCH, "cannot find name '{ident}'"),
                    byte_offset,
                    ident.len() as u32,
                )),
                RuntimeCall::Throw(kind, message) => {
                    Ok(Some(self.raise_error(ctx, kind, &message)))
                }
                RuntimeCall::AppendTextFields(headers, source) => {
                    let headers = self.expression(ctx, headers)?;
                    let source = self.expression(ctx, source)?;
                    let record = perry_mir::typed::<RecordType>(ctx, source.get_type(ctx))
                        .ok_or_else(|| internal!("text fields need a record"))?;
                    let names: Vec<_> = (record.deref(ctx).fields().to_diag(ctx)?.iter())
                        .map(|(name, _)| name.clone())
                        .collect();
                    for name in names {
                        let value = self.record_field(ctx, source, &name)?;
                        let name = self.mir.string(ctx, &name);
                        let operands = vec![headers, name, value];
                        self.intrinsic_void(ctx, VoidIntrinsic::HeadersAppend, operands);
                    }
                    Ok(None)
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
                    let entries = perry_mir::iteration::Yield::Pair(*key, *value);
                    drop(record);
                    let layout = self.shapes.collection_type(ctx, entries)?;
                    let len = self.mir.array_length(ctx, rows);
                    let epoch = self.mir.number(ctx, 0.0);
                    Ok(Some(self.mir.emit_value(
                        AllocOp::new(ctx, layout.boxed, vec![rows, len, len, epoch]),
                        ctx,
                    )))
                }
                RuntimeCall::Iterator(source, view) => {
                    let source = self.defined_operand(ctx, source)?;
                    self.iterator_method(ctx, source, view).map(Some)
                }
                RuntimeCall::ExitCode(args) => {
                    let [code] = args else {
                        bail_diag!(codes::TYPE_MISMATCH, "process.exitCode takes one value");
                    };
                    let code = self.expression(ctx, code)?;
                    let code =
                        self.checked_number(ctx, code, "process.exitCode must be a number")?;
                    self.intrinsic_void(ctx, VoidIntrinsic::ExitCodeSet, vec![code]);
                    Ok(None)
                }
                RuntimeCall::Intrinsic(op, args) => self.bridged_intrinsic(ctx, op, args),
                RuntimeCall::Is(..)
                | RuntimeCall::CaptureFree
                | RuntimeCall::TextFields
                | RuntimeCall::NativeTypedArray
                | RuntimeCall::NativeArrayIterator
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
            let intrinsic = match property.as_str() {
                "log" | "info" | "debug" => VoidIntrinsic::PrintOut,
                "error" | "warn" => VoidIntrinsic::PrintErr,
                other => bail_unsupported!("console.{other} is not supported yet"),
            };
            let line = self.console_line(ctx, args)?;
            self.intrinsic_void(ctx, intrinsic, vec![line]);
            return Ok(None);
        }
        if let Some((object, property)) = hir_compat::member(callee)
            && let Some(method) = property.name()
        {
            if let Expr::ClassRef(class_name) = object {
                bail_diag!(
                    codes::TYPE_MISMATCH,
                    "static method {class_name}.{method} not found"
                );
            }
            let receiver = self.defined_operand(ctx, object)?;
            bail_unsupported!(
                "method {method} is not supported on {} yet",
                kind(ctx, receiver)?.label()
            )
        }
        if hir_compat::is_import_initializer(callee) {
            // Module initialization of a named built-in import (`Writable`): nothing to run.
            return Ok(None);
        }
        if let Expr::ExternFuncRef { .. } = callee {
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
                _ => {}
            }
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
            let result = self.with_inline_scope(ctx, function.id, |this, ctx| {
                for (param, &value) in signature.params.iter().zip(&values) {
                    this.bind_argument(ctx, param, value)?;
                }
                let result = expected.unwrap_or_else(|| {
                    signature
                        .result
                        .map_or(InlineResult::Void, |ty| InlineResult::Declared(ty.carrier))
                });
                this.inline_body(
                    ctx,
                    this.definitions.plan.templates[function.template].body,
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
            return Ok(Some(self.mir.emit_value(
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
        let op = self.mir.emit(op, ctx);
        let Some(result_ty) = signature.result else {
            return Ok(None);
        };
        let mut value = op.get_operation().deref(ctx).get_result(0);
        if let Some(int_ty) = result_ty.integer {
            value = self.mir.wrap_integer(ctx, value, int_ty, result_ty.carrier);
        }
        Ok(Some(value))
    }

    pub(super) fn clone_layout(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let ty = value.get_type(ctx);
        if optional_parts(ctx, ty).is_some() {
            return self.map_present(
                ctx,
                value,
                ty,
                |b, ctx, state| b.absent_literal(ctx, state, Some(ty)),
                |b, ctx, value| {
                    let copy = b.clone_layout(ctx, value)?;
                    b.fit(ctx, copy, ty)
                },
            );
        }
        use perry_mir::CloneMethod;
        let kind = kind(ctx, value)?;
        let copy = match kind.clone_method(perry_mir::TypedArrayOps::of(kind)) {
            CloneMethod::Retain => value,
            CloneMethod::Array => self
                .mir
                .emit_value(ConcatOp::from_sources(ctx, vec![value]), ctx),
            CloneMethod::Record => {
                let record = perry_mir::typed::<RecordType>(ctx, ty)
                    .ok_or_else(|| internal!("expected record layout for a copy"))?;
                let copy = self
                    .copy_record(ctx, value, record, Self::fit)?
                    .ok_or_else(|| internal!("record cannot be copied to its own layout"))?;
                if record.deref(ctx).kind() == RecordKind::Object {
                    self.intrinsic_void(ctx, VoidIntrinsic::JsonSpread, vec![copy, value]);
                }
                copy
            }
            CloneMethod::View(ops) => {
                let view = self.intrinsic(ctx, Intrinsic::TypedArrayBytes, vec![value]);
                let source = self.intrinsic(ctx, Intrinsic::BytesBuffer, vec![view]);
                let bytes = self.intrinsic(ctx, Intrinsic::BytesFromBuffer, vec![source]);
                let copied = self.intrinsic(ctx, Intrinsic::BytesCopy, vec![bytes]);
                let buffer = self.intrinsic(ctx, Intrinsic::BytesBuffer, vec![copied]);
                let buffer = self.optional(ctx, buffer);
                let offset = self.intrinsic(ctx, Intrinsic::BytesOffset, vec![view]);
                let length = self.intrinsic(ctx, ops.length, vec![value]);
                let length = self.optional(ctx, length);
                self.intrinsic(ctx, ops.create, vec![buffer, offset, length])
            }
            CloneMethod::Date => {
                let time = self.intrinsic(ctx, Intrinsic::DateTime, vec![value]);
                self.intrinsic(ctx, Intrinsic::DateFromTime, vec![time])
            }
            CloneMethod::Regex => self.intrinsic(ctx, Intrinsic::RegexClone, vec![value]),
            CloneMethod::Graph => {
                let value = self.box_json(ctx, value)?;
                self.runtime_call(ctx, perry_input::services::Runtime::CloneData, &[value])?
                    .ok_or_else(|| internal!("missing graph copy for a structured clone"))?
            }
        };
        Ok(copy)
    }

    pub(super) fn static_call(
        &mut self,
        ctx: &mut Context,
        method: crate::engine::statics::StaticMethod,
        args: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        use crate::engine::statics::{Settlement, StaticMethod::*};
        let expected_settled = expected.and_then(|ty| {
            perry_mir::typed::<PromiseType>(ctx, present_type(ctx, ty))
                .map(|p| p.deref(ctx).value())
        });
        match (method, args) {
            (PerformanceNow, _) => {
                for arg in args {
                    self.expression(ctx, arg)?;
                }
                Ok(self.intrinsic(ctx, Intrinsic::PerformanceNow, vec![]))
            }
            (Resolve(Settlement::Thenable(target)), [value]) => {
                let value = self.expression(ctx, value)?;
                self.assimilate(ctx, target, value, None)
            }
            (Resolve(_), []) => {
                let undef = self.absent_literal(ctx, Absent::Undefined, expected_settled)?;
                Ok(self.mir.emit_value(PromiseResolvedOp::new(ctx, undef), ctx))
            }
            (Resolve(Settlement::Native(_)), [value]) => {
                let value = self.expression(ctx, value)?;
                self.as_promise_value(ctx, value)
            }
            (Resolve(Settlement::Direct(_)), [value]) => {
                let value = self.expression_with(ctx, value, expected_settled)?;
                let value = match expected_settled {
                    Some(target)
                        if !perry_mir::accepts_import_input(ctx, value.get_type(ctx), target) =>
                    {
                        self.fit(ctx, value, target)?
                    }
                    _ => value,
                };
                Ok(self.mir.emit_value(PromiseResolvedOp::new(ctx, value), ctx))
            }
            (Reject, [value]) => {
                let reason = self.throw_operand(ctx, value)?;
                let settled = expected_settled.unwrap_or_else(|| NeverType::get(ctx).into());
                Ok(self
                    .mir
                    .emit_value(PromiseRejectedOp::new(ctx, reason, settled), ctx))
            }
            (Combine(combinator, value), [inputs]) => {
                let inputs = self.combinator_inputs(ctx, inputs, value)?;
                let op = PromiseCombinatorOp::new(ctx, combinator, inputs).map_err(|_| {
                    unsupported!("Promise combinators take an array of promises of one type")
                })?;
                Ok(self.mir.emit_value(op, ctx))
            }
            (Unsupported(id), _) => Err(Diagnostic::unsupported(
                self.shapes.types.source.name_str(id).to_owned(),
            )),
            _ => bail_internal!("unresolved arguments in a specialized promise call"),
        }
    }

    fn combinator_inputs(
        &mut self,
        ctx: &mut Context,
        inputs: &'s Expr,
        plan: crate::engine::statics::CombinatorInput,
    ) -> Result<Value> {
        use crate::engine::statics::Settlement;
        use crate::lower::control_flow::{ArrayOutput, Holes, Input};
        let settled = self.shapes.resolved_binding(plan.element())?.carrier;
        let promise = PromiseType::get(ctx, settled).into();
        if matches!(inputs, Expr::Array(items, _) if items.is_empty()) {
            return Ok(self
                .mir
                .emit_value(ArrayNewOp::new(ctx, promise, Vec::new()), ctx));
        }
        let array = self.expression(ctx, inputs)?;
        let input = match perry_mir::typed::<ArrayType>(ctx, array.get_type(ctx)) {
            Some(ty) if ty.deref(ctx).element() == promise => return Ok(array),
            Some(_) => Input::Array(array, Holes::Dense),
            None => self.iterable_input(ctx, array, None)?,
        };
        self.collect_items(ctx, input, |b, ctx, item, _, _| {
            let value = match plan {
                Settlement::Native(_) => b.coerce_promise(ctx, item, settled, Adoption::Observe)?,
                Settlement::Direct(_) => {
                    let item = b.fit(ctx, item, settled)?;
                    b.mir.emit_value(PromiseResolvedOp::new(ctx, item), ctx)
                }
            };
            Ok(ArrayOutput::Item(value))
        })
    }
}
