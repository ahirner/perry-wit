//! Calls: module functions, WIT imports, imported built-ins and `Promise` statics.
use super::*;
use crate::engine::decisions::{CallTarget, FunctionTarget};
use crate::engine::types::{BoxedId, InstanceId};
use crate::lower::{hir_compat::RuntimeCall, signature::InlineResult};
use signature::CallArguments;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn invoke(
        &mut self,
        target: CallTarget,
        value: Option<Value>,
        receiver: Option<Value>,
        args: CallArguments<'s, '_>,
    ) -> Result<Option<Value>> {
        let Some(function) = target.callee() else {
            if let CallArguments::Expressions(args) = args {
                for (arg, spread) in Arguments::expand(args) {
                    if spread {
                        self.call_spread_input(arg, None)?;
                    } else {
                        self.discard_function_operand(arg)?;
                    }
                }
            }
            return Ok(Some(self.raise_non_callable()));
        };
        let (signature, callee) = self.bind_callee(function, value)?;
        if matches!(function, FunctionTarget::Boxed) {
            let callee = callee.ok_or_else(|| internal!("missing dynamic callee"))?;
            let callee = self.box_json(callee)?;
            if let (Some(receiver), CallArguments::Expressions(Arguments::Plain(items))) =
                (receiver, &args)
                && let Some(result) = self.iterator_invocation(callee, receiver, items)?
            {
                return Ok(Some(result));
            }
            let packed = match args {
                CallArguments::Expressions(args) => self.pack_arguments(args)?,
                CallArguments::Values(values) => self.packed_values(values)?,
            };
            return self
                .dispatch_packed(callee, packed, Invocation::Call(receiver))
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
                self.invoke_arguments(signature, prefix, args, None)
            }
            CallArguments::Values(args) => {
                self.invoke_arguments(signature, prefix.chain(args.iter().copied()), [], None)
            }
        }
    }

    fn bind_callee(
        &mut self,
        target: FunctionTarget,
        value: Option<Value>,
    ) -> Result<(&'s Signature<'s>, Option<Value>)> {
        let signature = self.definitions.solved.callee(target)?;
        let operand = match (target, value) {
            (FunctionTarget::Direct(_), _) => None,
            (FunctionTarget::Dispatcher(_) | FunctionTarget::Boxed, Some(value)) => Some(value),
            (FunctionTarget::Closure(_), Some(value)) => {
                let wrapper = self.defined(value)?;
                Some(self.capture_field(wrapper, 0)?)
            }
            _ => bail_internal!("missing callable operand"),
        };
        Ok((signature, operand))
    }

    pub(super) fn call_instance(
        &mut self,
        target: crate::engine::types::InstanceId,
        values: &[Value],
    ) -> Result<Option<Value>> {
        self.invoke(
            CallTarget::Function(FunctionTarget::Direct(target)),
            None,
            None,
            CallArguments::Values(values),
        )
    }

    pub(super) fn packed_values(&mut self, args: &[Value]) -> Result<Value> {
        let items = (args.iter())
            .map(|&arg| self.box_json(arg))
            .collect::<Result<_>>()?;
        Ok(self.mir.emit_value(
            ArrayNewOp::new(self.ctx, JsonType::get(self.ctx).into(), items),
            self.ctx,
        ))
    }

    pub(super) fn dispatch_packed(
        &mut self,
        callee: Value,
        packed: Value,
        invocation: Invocation,
    ) -> Result<Value> {
        let signature = self.definitions.solved.callee(FunctionTarget::Boxed)?;
        let construct = !matches!(invocation, Invocation::Call(_));
        let mode = self.mir.boolean(self.ctx, construct);
        let receiver = match invocation {
            Invocation::Call(Some(value)) | Invocation::Super(value) => self.box_json(value)?,
            Invocation::Call(None) => self.intrinsic(Intrinsic::JsonUndefined, vec![]),
            Invocation::Construct(requested) => {
                self.intrinsic(Intrinsic::JsonConstructReceiver, vec![callee, requested])
            }
        };
        let value = self
            .emit_signature_call(signature, vec![callee, receiver, packed, mode], None)?
            .ok_or_else(|| internal!("missing dynamic result"))?;
        let requested = match invocation {
            Invocation::Call(_) => return Ok(value),
            Invocation::Construct(target) => target,
            Invocation::Super(_) => self.intrinsic(Intrinsic::JsonUndefined, vec![]),
        };
        Ok(self.intrinsic(
            Intrinsic::JsonConstructResult,
            vec![callee, requested, receiver, value],
        ))
    }

    pub(super) fn invoke_constructor(
        &mut self,
        constructor: Value,
        args: Arguments<'s>,
        new_target: Option<&'s Expr>,
    ) -> Result<Value> {
        let packed = self.pack_arguments(args)?;
        let target = match new_target {
            Some(expr) => self.dynamic_operand(expr)?,
            None => constructor,
        };
        self.dispatch_packed(constructor, packed, Invocation::Construct(target))
    }

    pub(super) fn pack_arguments(&mut self, args: Arguments<'s>) -> Result<Value> {
        let element = JsonType::get(self.ctx).into();
        if let Arguments::Packed(list) = args {
            let list = self.expression(list)?;
            return self.array_of(list, element);
        }
        if let Some(args) = args.plain() {
            let values = self.dynamic_arguments(args)?;
            return Ok(self
                .mir
                .emit_value(ArrayNewOp::new(self.ctx, element, values), self.ctx));
        }
        let packed = self
            .mir
            .emit_value(ArrayNewOp::new(self.ctx, element, vec![]), self.ctx);
        self.for_each_spread_arg(args, element, |b, value| {
            let value = b.box_json(value)?;
            b.mir.emit(ArrayPushOp::new(b.ctx, packed, value), b.ctx);
            Ok(())
        })?;
        Ok(packed)
    }

    pub(super) fn dynamic_arguments(&mut self, args: &'s [Expr]) -> Result<Vec<Value>> {
        args.iter().map(|arg| self.dynamic_operand(arg)).collect()
    }
    pub(super) fn signature(&self, id: FuncId) -> Result<&'s Signature<'s>> {
        self.definitions
            .named
            .get(&id)
            .ok_or_else(|| internal!("unknown function {}", id))
    }

    pub(super) fn bind_value(
        &mut self,
        id: LocalId,
        binding: BindingType,
        value: Value,
    ) -> Result<()> {
        if let Some(crate::engine::Storage::Boxed { ty, local }) = self.local_storage(id) {
            let layout = self.shapes.box_layout(self.ctx, ty, local)?;
            return self.declare_cell(id, layout, value, true);
        }
        let slot = self.declare_slot(id, LocalBinding::slot(binding.carrier, binding))?;
        let value = self.fit(value, binding.carrier)?;
        self.mir.store(self.ctx, slot, value);
        Ok(())
    }

    pub(super) fn bind_argument(
        &mut self,
        param: &signature::ParamSig<'s>,
        value: Value,
    ) -> Result<()> {
        match param.origin {
            signature::Parameter::Source(_)
                if StaticFunctionType::is(self.ctx, param.binding.carrier) => {}
            signature::Parameter::Source(source)
            | signature::Parameter::Arguments(source, _)
            | signature::Parameter::Capture(source, _) => {
                self.bind_value(source.id, param.binding, value)?;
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
                            let receiver = self.capture_field(value, slot)?;
                            self.frame.this = This::Bound(receiver);
                        }
                        EnvironmentField::ClassEnvironment(id) => {
                            self.frame.class_environment =
                                Some((id, self.capture_field(value, slot)?));
                        }
                        EnvironmentField::GeneratorProperties(_) => {
                            self.frame.generator_properties =
                                Some(self.capture_field(value, slot)?);
                        }
                        EnvironmentField::Capture { local, ty, cell } => {
                            let captured = self.capture_field(value, slot)?;
                            let mut binding = self.initialized_local(captured);
                            if cell {
                                binding =
                                    binding.captured(self.shapes.box_layout(self.ctx, ty, local)?);
                            }
                            self.bindings.insert(local, binding)?;
                        }
                        EnvironmentField::Unit
                        | EnvironmentField::Function { .. }
                        | EnvironmentField::Settler(_) => {}
                    }
                }
            }
            signature::Parameter::Native | signature::Parameter::NativeRest => {
                bail_internal!("native argument in source function")
            }
        }
        Ok(())
    }

    fn call_operand(&mut self, target: CallTarget, expr: &'s Expr) -> Result<Option<Value>> {
        if target.needs_value() {
            return self.expression(expr).map(Some);
        }
        self.discard_function_operand(expr)?;
        Ok(None)
    }

    pub(super) fn invoke_site(
        &mut self,
        target: CallTarget,
        call: crate::source::SourceCall<'s>,
    ) -> Result<Option<Value>> {
        use crate::source::Callee;
        let args = CallArguments::Expressions(call.args);
        let callee = match call.callee {
            Callee::Value(callee) => callee,
            Callee::Apply { function, receiver } => {
                return self.invoke_forwarded(target, function, receiver, call.args);
            }
            Callee::New {
                constructor,
                new_target,
            } => {
                let callee = self.dynamic_operand(constructor)?;
                return self
                    .invoke_constructor(callee, call.args, new_target)
                    .map(Some);
            }
            Callee::Builtin(function @ ("bigintAsIntN" | "bigintAsUintN"))
                if let Some([bits, value]) = call.args.plain()
                    && let Some(width @ 1..=64) = hir_compat::literal_count(bits) =>
            {
                let value = self.expression(value)?;
                if value.get_type(self.ctx).deref(self.ctx).is::<BigIntType>() {
                    let signed = function == "bigintAsIntN";
                    return Ok(Some(self.low_bits(value, width, signed)));
                }
                let bits = self.mir.number(self.ctx, width.into());
                let args = CallArguments::Values(&[bits, value]);
                return self.invoke(target, None, None, args);
            }
            _ => return self.invoke_static_callee(target, call, args),
        };
        let throwing = target == CallTarget::ThrowTypeError;
        let (callable, receiver) = if let Some((object, key)) = hir_compat::member(callee)
            && (throwing || target.needs_receiver())
        {
            let value = self.expression(object)?;
            let resolution = self.site(callee)?.resolution;
            if let CallTarget::Builtin { direct, original } = target {
                let receiver = self.defined(value)?;
                let (method, _) = self.read_member(callee, receiver, key, resolution)?;
                let method = method.ok_or_else(|| internal!("missing built-in method"))?;
                let args = call
                    .args
                    .plain()
                    .ok_or_else(|| internal!("spread arguments of a built-in method"))?;
                return self
                    .invoke_replaceable(method, (direct, original), receiver, args)
                    .map(Some);
            }
            let (callable, read_base) = if target.needs_value()
                || resolution.is_some_and(|site| site.requires_member_read())
            {
                self.read_member(callee, value, key, resolution)?
            } else {
                let sites = self.definitions.plan.instances.expressions();
                if let hir_compat::MemberKey::Computed(index, _) = key
                    && !sites.is_dispose_key(index)
                {
                    self.effect(index)?;
                }
                (None, value)
            };
            let base = match target {
                CallTarget::Method(FunctionTarget::Boxed) => read_base,
                _ => value,
            };
            (callable, Some(self.defined(base)?))
        } else {
            (self.call_operand(target, callee)?, None)
        };
        self.invoke(target, callable, receiver, args)
    }

    fn low_bits(&mut self, value: Value, width: u32, signed: bool) -> Value {
        let mask = self.bigint_constant(u64::MAX >> (64 - width));
        let bits = self.mir.binary(self.ctx, BinaryKind::And, value, mask);
        if !signed {
            return bits;
        }
        let sign = self.bigint_constant(1 << (width - 1));
        let flipped = self.mir.binary(self.ctx, BinaryKind::Xor, bits, sign);
        self.mir.binary(self.ctx, BinaryKind::Sub, flipped, sign)
    }

    /// Call the built-in `original` through its instance `direct` while `method` still is that
    /// function, and `method` otherwise.
    fn invoke_replaceable(
        &mut self,
        method: Value,
        (direct, original): (InstanceId, BoxedId),
        receiver: Value,
        args: &'s [Expr],
    ) -> Result<Value> {
        let args = (args.iter())
            .map(|arg| self.expression(arg))
            .collect::<Result<Vec<_>>>()?;
        let slot = self.builtin_slot(original)?;
        let original = self.load_initialized(slot)?;
        let unchanged = self.intrinsic(Intrinsic::JsonStrictEqual, vec![method, original]);
        let json = JsonType::get(self.ctx).into();
        self.choose(
            json,
            unchanged,
            |b| match b.call_instance(direct, &[&[receiver], &*args].concat())? {
                Some(value) => b.box_json(value),
                None => Ok(b.intrinsic(Intrinsic::JsonUndefined, vec![])),
            },
            |b| {
                let packed = b.packed_values(&args)?;
                b.dispatch_packed(method, packed, Invocation::Call(Some(receiver)))
            },
        )
    }

    /// `f.call(receiver, ...)` or `f.apply(receiver, list)` calling the known functions `f`.
    fn invoke_forwarded(
        &mut self,
        target: CallTarget,
        function: &'s Expr,
        receiver: Option<&'s Expr>,
        args: Arguments<'s>,
    ) -> Result<Option<Value>> {
        let callable = self.call_operand(target, function)?;
        let receiver = match receiver {
            Some(expr) if target.needs_receiver() => Some(self.expression(expr)?),
            Some(expr) => {
                self.effect(expr)?;
                None
            }
            None if target.needs_receiver() => Some(self.absent_literal(Absent::Undefined, None)?),
            None => None,
        };
        self.invoke(target, callable, receiver, CallArguments::Expressions(args))
    }

    pub(super) fn invoke_arguments(
        &mut self,
        signature: &'s Signature<'s>,
        implicit: impl Iterator<Item = Value>,
        args: impl IntoIterator<Item = (&'s Expr, bool)>,
        result: Option<InlineResult>,
    ) -> Result<Option<Value>> {
        let values = self.bind_arguments(signature, 0, implicit.enumerate(), args, None)?;
        self.emit_signature_call(signature, values, result)
    }

    pub(super) fn clear_timer_args(&mut self, has_handle: bool, args: &'s [Expr]) -> Result<()> {
        let mut handle = None;
        for (i, arg) in args.iter().enumerate() {
            if i == 0 && has_handle {
                handle = Some(self.expression(arg)?);
            } else {
                self.discard_function_operand(arg)?;
            }
        }
        if let Some(handle) = handle {
            self.clear_timer(handle)?;
        }
        Ok(())
    }

    pub(super) fn call(
        &mut self,
        callee: &'s Expr,
        args: &'s [Expr],
        byte_offset: u32,
    ) -> Result<Option<Value>> {
        if let Some(call) = hir_compat::runtime_call(callee, args) {
            return match call {
                RuntimeCall::ToNumeric(expr) => {
                    let value = self.expression(expr)?;
                    self.numeric_operand(value).map(Some)
                }
                RuntimeCall::AppendArraySlot(array, value) => {
                    let array = self.defined_operand(array)?;
                    self.append_slot(array, value)?;
                    Ok(None)
                }
                RuntimeCall::CopyArraySlots(first, rest) => {
                    let first = self.defined_operand(first)?;
                    let element = self.mir.array_element(self.ctx, first)?;
                    let mut sources = Vec::with_capacity(rest.len() + 1);
                    sources.push(first);
                    for source in rest {
                        let source = self.defined_operand(source)?;
                        sources.push(self.array_of(source, element)?);
                    }
                    Ok(Some(self.mir.emit_value(
                        ConcatOp::from_sources(self.ctx, sources),
                        self.ctx,
                    )))
                }
                RuntimeCall::Literal(op, args) => self.literal_operation(op, args),
                RuntimeCall::Unresolved(ident, _) => Err(self.shapes.annotate_byte_offset(
                    diag!(codes::TYPE_MISMATCH, "cannot find name '{ident}'"),
                    byte_offset,
                    ident.len() as u32,
                )),
                RuntimeCall::Throw(kind, message) => Ok(Some(self.raise_error(kind, &message))),
                RuntimeCall::AppendTextFields(headers, source) => {
                    let headers = self.expression(headers)?;
                    let source = self.expression(source)?;
                    let width = perry_mir::record_type(self.ctx, source)
                        .to_diag(self.ctx)?
                        .fields()
                        .to_diag(self.ctx)?
                        .len();
                    for i in 0..width {
                        let load = FieldGetOp::indexed(self.ctx, source, i).to_diag(self.ctx)?;
                        let value = self.field_read(load)?;
                        let name = self.mir.string(self.ctx, &load.field(self.ctx));
                        let operands = vec![headers, name, value];
                        self.intrinsic_void(VoidIntrinsic::HeadersAppend, operands);
                    }
                    Ok(None)
                }
                RuntimeCall::MapStorage(rows) => {
                    let rows = self.defined_operand(rows)?;
                    let storage = perry_mir::typed::<ArrayType>(self.ctx, rows.get_type(self.ctx))
                        .ok_or_else(|| internal!("expected a Map storage array"))?;
                    let record =
                        perry_mir::typed::<RecordType>(self.ctx, storage.deref(self.ctx).element())
                            .ok_or_else(|| internal!("expected a Map storage tuple"))?;
                    let record = record.deref(self.ctx);
                    let fields = record.fields().to_diag(self.ctx)?;
                    let [(_, key), (_, value), _, _] = fields else {
                        return Err(internal!("invalid Map storage tuple"));
                    };
                    let entries = perry_mir::iteration::Yield::Pair(*key, *value);
                    drop(record);
                    let layout = self.shapes.collection_type(self.ctx, entries)?;
                    let len = self.mir.array_length(self.ctx, rows);
                    let epoch = self.mir.number(self.ctx, 0.0);
                    Ok(Some(self.mir.emit_value(
                        AllocOp::new(self.ctx, layout.boxed, vec![rows, len, len, epoch]),
                        self.ctx,
                    )))
                }
                RuntimeCall::Iterator(source, view) => {
                    let source = self.defined_operand(source)?;
                    self.iterator_method(source, view).map(Some)
                }
                RuntimeCall::ExitCode(args) => {
                    let [code] = args else {
                        bail_diag!(codes::TYPE_MISMATCH, "process.exitCode takes one value");
                    };
                    let code = self.expression(code)?;
                    let code = self.checked_number(code, "process.exitCode must be a number")?;
                    self.intrinsic_void(VoidIntrinsic::ExitCodeSet, vec![code]);
                    Ok(None)
                }
                RuntimeCall::Intrinsic(op, args) => self.bridged_intrinsic(op, args),
                RuntimeCall::Is(..)
                | RuntimeCall::CaptureFree
                | RuntimeCall::TextFields
                | RuntimeCall::NativeTypedArray
                | RuntimeCall::NativeArrayIterator
                | RuntimeCall::RepresentedAs
                | RuntimeCall::BufferViews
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
            let line = self.console_line(args)?;
            self.intrinsic_void(intrinsic, vec![line]);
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
            let receiver = self.defined_operand(object)?;
            bail_unsupported!(
                "method {method} is not supported on {} yet",
                kind(self.ctx, receiver)?.label()
            )
        }
        if hir_compat::is_import_initializer(callee) {
            // Module initialization of a named built-in import (`Writable`): nothing to run.
            return Ok(None);
        }
        if let Expr::ExternFuncRef { .. } = callee {
            match self.shapes.symbol(callee).and_then(|s| s.import) {
                Some(Imported::TimeoutPromise) => return self.timer(args).map(Some),
                Some(Imported::Writable) => {
                    bail_unsupported!("Writable is a class; only Writable.toWeb is supported")
                }
                Some(Imported::WriteFile) => return self.write_file(args).map(Some),
                Some(Imported::Path(op, label)) => {
                    let path = self.fs_path(args)?;
                    ensure_unsupported!(
                        args.len() == 1,
                        "{label} options are not supported yet (recursive, withFileTypes)"
                    );
                    return Ok(Some(self.intrinsic(op, vec![path])));
                }
                _ => {}
            }
        }
        if let Expr::FuncRef(id) = callee {
            return self.invoke_arguments(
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
            let result = self.with_inline_scope(function.id, |this| {
                for (param, &value) in signature.params.iter().zip(&values) {
                    this.bind_argument(param, value)?;
                }
                let result = expected.unwrap_or_else(|| {
                    (signature.result.map(|result| result.carrier))
                        .filter(|&ty| !StaticFunctionType::is(this.ctx, ty))
                        .map_or(InlineResult::Void, InlineResult::Declared)
                });
                this.inline_body(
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
            let op = AsyncCallOp::new(self.ctx, signature.name.clone(), values, result.carrier);
            if let Some(instance) = signature.instance(self.definitions.plan) {
                instance.attach(self.ctx, &op);
            }
            return Ok(Some(self.mir.emit_value(op, self.ctx)));
        }
        let results = signature.result.iter().map(|result| result.carrier);
        let op = CallOp::new(self.ctx, signature.name.clone(), values, results.collect());
        if let Some(instance) = signature.instance(self.definitions.plan) {
            instance.attach(self.ctx, &op);
        }
        let op = self.mir.emit(op, self.ctx);
        let Some(result_ty) = signature.result else {
            return Ok(None);
        };
        let mut value = op.get_operation().deref(self.ctx).get_result(0);
        if let Some(int_ty) = result_ty.integer {
            value = self
                .mir
                .wrap_integer(self.ctx, value, int_ty, result_ty.carrier);
        }
        Ok(Some(value))
    }

    pub(super) fn clone_layout(&mut self, value: Value) -> Result<Value> {
        let ty = value.get_type(self.ctx);
        if optional_parts(self.ctx, ty).is_some() {
            return self.map_present(
                value,
                ty,
                |b, state| b.absent_literal(state, Some(ty)),
                |b, value| {
                    let copy = b.clone_layout(value)?;
                    b.fit(copy, ty)
                },
            );
        }
        use perry_mir::CloneMethod;
        let kind = kind(self.ctx, value)?;
        let copy = match kind.clone_method() {
            CloneMethod::Retain => value,
            CloneMethod::Array => self
                .mir
                .emit_value(ConcatOp::from_sources(self.ctx, vec![value]), self.ctx),
            CloneMethod::Record => {
                let record = perry_mir::typed::<RecordType>(self.ctx, ty)
                    .ok_or_else(|| internal!("expected record layout for a copy"))?;
                let copy = self
                    .copy_record(value, record, Self::fit)?
                    .ok_or_else(|| internal!("record cannot be copied to its own layout"))?;
                if record.deref(self.ctx).kind() == RecordKind::Object {
                    self.intrinsic_void(VoidIntrinsic::JsonSpread, vec![copy, value]);
                }
                copy
            }
            CloneMethod::View(element) => {
                let ops = perry_mir::TypedArrayOps::for_element(element);
                let view = self.intrinsic(Intrinsic::TypedArrayBytes, vec![value]);
                let source = self.intrinsic(Intrinsic::BytesBuffer, vec![view]);
                let bytes = self.intrinsic(Intrinsic::BytesFromBuffer, vec![source]);
                let copied = self.intrinsic(Intrinsic::BytesCopy, vec![bytes]);
                let buffer = self.intrinsic(Intrinsic::BytesBuffer, vec![copied]);
                let buffer = self.optional(buffer);
                let offset = self.intrinsic(Intrinsic::BytesOffset, vec![view]);
                let length = self.intrinsic(ops.length, vec![value]);
                let length = self.optional(length);
                self.intrinsic(ops.create, vec![buffer, offset, length])
            }
            CloneMethod::Date => {
                let time = self.intrinsic(Intrinsic::DateTime, vec![value]);
                self.intrinsic(Intrinsic::DateFromTime, vec![time])
            }
            CloneMethod::Regex => self.intrinsic(Intrinsic::RegexClone, vec![value]),
            CloneMethod::Graph => {
                let value = self.box_json(value)?;
                self.runtime_call(perry_input::services::Runtime::CloneData, &[value])?
                    .ok_or_else(|| internal!("missing graph copy for a structured clone"))?
            }
        };
        Ok(copy)
    }

    pub(super) fn static_call(
        &mut self,
        method: crate::engine::statics::StaticMethod,
        args: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        use crate::engine::statics::{Settlement, StaticMethod::*};
        let expected_settled = expected.and_then(|ty| {
            perry_mir::typed::<PromiseType>(self.ctx, present_type(self.ctx, ty))
                .map(|p| p.deref(self.ctx).value())
        });
        match (method, args) {
            (PerformanceNow, _) => {
                for arg in args {
                    self.expression(arg)?;
                }
                Ok(self.intrinsic(Intrinsic::PerformanceNow, vec![]))
            }
            (Resolve(Settlement::Thenable(target)), [value]) => {
                let value = self.expression(value)?;
                self.assimilate(target, value, None)
            }
            (Resolve(_), []) => {
                let undef = self.absent_literal(Absent::Undefined, expected_settled)?;
                Ok(self
                    .mir
                    .emit_value(PromiseResolvedOp::new(self.ctx, undef), self.ctx))
            }
            (Resolve(Settlement::Native(_)), [value]) => {
                let value = self.expression(value)?;
                self.as_promise_value(value)
            }
            (Resolve(Settlement::Direct(_)), [value]) => {
                let value = self.expression_with(value, expected_settled)?;
                let value = match expected_settled {
                    Some(target)
                        if !perry_mir::accepts_import_input(
                            self.ctx,
                            value.get_type(self.ctx),
                            target,
                        ) =>
                    {
                        self.fit(value, target)?
                    }
                    _ => value,
                };
                Ok(self
                    .mir
                    .emit_value(PromiseResolvedOp::new(self.ctx, value), self.ctx))
            }
            (Reject, [value]) => {
                let reason = self.throw_operand(value)?;
                let settled = expected_settled.unwrap_or_else(|| NeverType::get(self.ctx).into());
                Ok(self
                    .mir
                    .emit_value(PromiseRejectedOp::new(self.ctx, reason, settled), self.ctx))
            }
            (Combine(combinator, value), [inputs]) => {
                let inputs = self.combinator_inputs(inputs, value)?;
                let op = PromiseCombinatorOp::new(self.ctx, combinator, inputs).map_err(|_| {
                    unsupported!("Promise combinators take an array of promises of one type")
                })?;
                Ok(self.mir.emit_value(op, self.ctx))
            }
            (Unsupported(id), _) => Err(Diagnostic::unsupported(
                self.shapes.types.source.name_str(id).to_owned(),
            )),
            _ => bail_internal!("unresolved arguments in a specialized promise call"),
        }
    }

    fn combinator_inputs(
        &mut self,
        inputs: &'s Expr,
        plan: crate::engine::statics::CombinatorInput,
    ) -> Result<Value> {
        use crate::engine::statics::Settlement;
        use crate::lower::control_flow::{ArrayOutput, Holes, Input};
        let settled = self.shapes.resolved_binding(plan.element())?.carrier;
        let promise = PromiseType::get(self.ctx, settled).into();
        if matches!(inputs, Expr::Array(items, _) if items.is_empty()) {
            return Ok(self
                .mir
                .emit_value(ArrayNewOp::new(self.ctx, promise, Vec::new()), self.ctx));
        }
        let array = self.expression(inputs)?;
        let input = match perry_mir::typed::<ArrayType>(self.ctx, array.get_type(self.ctx)) {
            Some(ty) if ty.deref(self.ctx).element() == promise => return Ok(array),
            Some(_) => Input::Array(array, Holes::Dense),
            None => self.iterable_input(array, None)?,
        };
        self.collect_items(input, |b, item, _, _| {
            let value = match plan {
                Settlement::Native(_) => b.as_promise_value(item)?,
                Settlement::Direct(_) => {
                    let item = b.fit(item, settled)?;
                    b.mir.emit_value(PromiseResolvedOp::new(b.ctx, item), b.ctx)
                }
            };
            Ok(ArrayOutput::Item(value))
        })
    }
}
