//! Expressions: the dispatch over HIR expressions, and locals, literals and member reads.
use super::*;
use crate::lower::json::JSON_CALLBACKS;
use crate::lower::methods::Call;

mod instances;
mod members;
pub(super) use members::{Assigned, Member};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn expression(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        self.expression_with(ctx, expr, None)
    }

    /// Lower `expr`, using `expected` to type literals whose own type is not determined by their
    /// operands (such as empty arrays or object literals widened to a declared shape).
    pub(super) fn expression_with(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        match self.instance_operand(ctx, expr, expected, true)? {
            Some(value) => Ok(value),
            None => self.absent_literal(ctx, false, expected),
        }
    }

    pub(super) fn source_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        required: bool,
    ) -> Result<Option<Value>> {
        if !required && self.shapes.specialization.instances.locals.is_release(expr) {
            return Ok(None);
        }
        if let Some(value) = hir_compat::non_null_assertion(expr) {
            let value = self.expression_with(ctx, value, expected)?;
            return Ok(Some(if self.is_optional(ctx, value) {
                self.emit_value(OptionalCastOp::assert_present(ctx, value), ctx)
            } else {
                value
            }));
        }
        let locals = &self.shapes.specialization.instances.locals;
        if let Expr::Compare {
            op: CompareOp::Lt,
            right,
            ..
        } = expr
            && let Some(hir_compat::RecordExpr::Length(source)) = locals.expression(right)
            && let Some(pattern) = self.frame.pattern(source)
        {
            let position = self.load(ctx, pattern.position)?;
            let current = self.dynamic_step(ctx, pattern.input, position)?;
            let one = self.number(ctx, 1.0);
            let next = self.binary(ctx, BinaryKind::Add, current, one);
            self.store(ctx, pattern.position, next);
            let end = self.number(ctx, f64::INFINITY);
            return Ok(Some(self.compare(ctx, CompareKind::Lt, current, end)));
        }
        if let Some(record) = locals.expression(expr) {
            return match record {
                hir_compat::RecordExpr::Value(value) => self.expression_with(ctx, value, expected),
                hir_compat::RecordExpr::Payload(payload, expr) => {
                    let value = self.expression(ctx, expr)?;
                    let ty = value.get_type(ctx);
                    if matches!(
                        Kind::of(ctx, present_type(ctx, ty)),
                        Some(Kind::Json | Kind::String)
                    ) || self.shapes.iterable_record(ctx, ty)
                    {
                        let json = JsonType::get(ctx).into();
                        let source = self.fit(ctx, value, json)?;
                        let input = self.dynamic_input(ctx, source, false)?;
                        let zero = self.number(ctx, 0.0);
                        let position = self.entry_slot(ctx, zero.get_type(ctx));
                        self.store(ctx, position, zero);
                        self.frame.patterns.push(frame::PatternIterator {
                            payload,
                            input,
                            position,
                        });
                    }
                    Ok(value)
                }
                hir_compat::RecordExpr::RequireObject(value) => {
                    let v = self.expression_with(ctx, value, expected)?;
                    self.defined(ctx, v)
                }
                hir_compat::RecordExpr::Length(source) => {
                    let source = self.expression(ctx, source)?;
                    // A value that never exists has no length to read.
                    if self.never_values.contains(&source) {
                        return Ok(Some(source));
                    }
                    let source = self.defined(ctx, source)?;
                    if let Some(record) = perry_mir::typed::<RecordType>(ctx, source.get_type(ctx))
                        && record.deref(ctx).kind() == RecordKind::Tuple
                    {
                        let length = record.deref(ctx).fields().to_diag(ctx)?.len();
                        Ok(self.number(ctx, length as f64))
                    } else {
                        Ok(self.array_length(ctx, source))
                    }
                }
                hir_compat::RecordExpr::Close {
                    source,
                    done,
                    abrupt,
                } => {
                    if let Some(pattern) = self.frame.pattern(source)
                        && let control_flow::DynamicInput::Runtime(state) = pattern.input
                    {
                        let done = self.expression(ctx, done)?;
                        let done = self.truthy(ctx, done)?;
                        let close = self.new_block(ctx, "pattern_close");
                        let after = self.new_block(ctx, "pattern_close_done");
                        self.emit(CondBrOp::new(ctx, done, after, vec![], close, vec![]), ctx);
                        self.switch_to(close);
                        let flag = self.boolean(ctx, abrupt);
                        self.runtime_call(
                            ctx,
                            crate::engine::solve::Runtime::CloseIterator,
                            &[state, flag],
                        )?;
                        self.jump(ctx, after);
                        self.switch_to(after);
                    }
                    self.absent_literal(ctx, false, expected)
                }
                hir_compat::RecordExpr::RestAppend(array, item) => {
                    let array = self.expression(ctx, array)?;
                    self.push_values(ctx, array, std::slice::from_ref(item))?;
                    Ok(array)
                }
            }
            .map(Some);
        }
        if let Some(value) = self.url_expression(ctx, expr)? {
            return Ok(Some(value));
        }
        if let Some(value) = self.collection_expression(ctx, expr, expected)? {
            return self
                .narrow_value(ctx, || crate::narrowing::path(expr), value)
                .map(Some);
        }
        if let Some((receiver, call)) = Call::expression(expr) {
            let receiver = match receiver {
                crate::lower::methods::CallReceiver::Expression(expr) => {
                    self.expression(ctx, expr)?
                }
                crate::lower::methods::CallReceiver::Local(id) => {
                    let value = self
                        .load_local(ctx, id)
                        .map_err(|error| self.shapes.annotate_local(error, id))?;
                    self.narrow_value(ctx, || Some(crate::narrowing::Path::local(id)), value)?
                }
            };
            let receiver = self.defined(ctx, receiver)?;
            return match call.lower(self, ctx, receiver, None)? {
                Some(value) => self
                    .narrow_value(ctx, || crate::narrowing::path(expr), value)
                    .map(Some),
                None if required => Err(diag!(
                    codes::TYPE_MISMATCH,
                    "method expression produces no value"
                )),
                None => Ok(None),
            };
        }
        let value = match expr {
            expr if let Some((op, inputs)) =
                crate::engine::builtins::hir_intrinsic(expr, self.shapes.is_builtin(expr)) =>
            {
                use crate::engine::builtins::IntrinsicInput::*;
                let predicate = crate::engine::builtins::number_predicate(op);
                let mut op = op;
                let values: Vec<Value> = inputs
                    .map(|input| match input {
                        // A number predicate tests a number operand unboxed, and boxes any other,
                        // such as an element read that may be `undefined`.
                        Dynamic(Some(expr)) if let Some(predicate) = predicate => {
                            let value = self.expression(ctx, expr)?;
                            if Kind::of(ctx, value.get_type(ctx)) == Some(Kind::Number) {
                                op = predicate;
                                return Ok(value);
                            }
                            Ok(self.box_json(ctx, value)?)
                        }
                        Dynamic(Some(expr)) => self.dynamic_operand(ctx, expr),
                        Dynamic(None) => Ok(self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
                        Length(expr) => self.number_or(ctx, expr, 0.0),
                        Number(expr) => self.number_operand(ctx, expr),
                        CoerceNumber(expr) => {
                            self.number_coerce(ctx, expr, Intrinsic::JsonToNumber)
                        }
                        Required(expr, kind, label) => self.typed_operand(ctx, expr, kind, label),
                        Display(expr) => {
                            let value = self.expression(ctx, expr)?;
                            self.display(ctx, value)
                        }
                        Literal(text) => Ok(self.string(ctx, text)),
                        ErrorMessage(expr) => self.optional_error_message(ctx, expr),
                    })
                    .collect::<Result<_>>()?;
                if let Expr::New { args, .. } = expr {
                    for extra in args.iter().skip(values.len()) {
                        self.effect(ctx, extra)?;
                    }
                }
                self.guest_intrinsic(ctx, op, values)?
            }
            Expr::PrivateGuard { kind: 0, .. }
            | Expr::PrivateBrandCheck { .. }
            | Expr::RegisterClassCaptures { .. }
            | Expr::RefreshClassExprCaptures { .. }
            | Expr::ClassCaptureValue { .. }
            | Expr::ClassEnvGet { .. }
            | Expr::ClassEnvSet { .. } => match self.class_expression(ctx, expr, expected)? {
                Some(value) => value,
                None => return Ok(None),
            },
            Expr::LinkGeneratorPrototype {
                obj,
                fixed_state: true,
                ..
            } => {
                let resume = self.dynamic_operand(ctx, obj)?;
                self.generator_object(ctx, resume)?
            }
            Expr::ObjectFreeze(value)
            | Expr::ObjectSeal(value)
            | Expr::ObjectPreventExtensions(value) => {
                let level = match expr {
                    Expr::ObjectFreeze(_) => perry_mir::integrity::FROZEN,
                    Expr::ObjectSeal(_) => perry_mir::integrity::SEALED,
                    _ => perry_mir::integrity::NON_EXTENSIBLE,
                };
                let value = self.expression_with(ctx, value, expected)?;
                self.set_integrity(ctx, value, level)?;
                value
            }
            Expr::ObjectSpread { parts } => self.object_spread(ctx, parts, expected, None)?,
            Expr::ObjectRest {
                object,
                exclude_keys,
            } => self.object_rest(ctx, object, exclude_keys, expected)?,
            Expr::BigInt(text) => self.bigint_literal(ctx, text)?,
            Expr::BigIntCoerce(expr) => self.bigint_coerce(ctx, expr)?,
            Expr::NumberCoerce(expr) => self.number_coerce(ctx, expr, Intrinsic::JsonNumberCall)?,
            Expr::StringCoerce(expr) => {
                let value = self.expression(ctx, expr)?;
                self.display_as(ctx, value, coerce::DisplayMode::StringCall)?
            }
            Expr::TemplateStringCoerce(expr) => {
                let value = self.expression(ctx, expr)?;
                self.display(ctx, value)?
            }
            Expr::SymbolFor(key) => {
                let name = self.dynamic_operand(ctx, key)?;
                self.intern_symbol(ctx, name, true)?
            }
            Expr::WellKnownSymbol(name) => self.well_known_symbol(ctx, name)?,
            Expr::ReflectApply {
                func,
                this_arg,
                args,
            } => self.reflect_apply(ctx, func, this_arg, args)?,
            Expr::GetIterator(input) => {
                let object = self.dynamic_operand(ctx, input)?;
                let key = self.well_known_symbol(ctx, "iterator")?;
                let method = self.dynamic_property(ctx, object, key, None)?;
                self.iterator_call(ctx, method, object, &[])?
            }
            Expr::SetFunctionPrototype { func, proto, .. } => {
                let target = self.dynamic_operand(ctx, func)?;
                let key = self.string(ctx, "prototype");
                let value = self.dynamic_operand(ctx, proto)?;
                self.define_member(ctx, target, key, value, None, 0);
                value
            }
            Expr::ObjectAssign { target, sources } => {
                let target = self.dynamic_operand(ctx, target)?;
                let sources = self.dynamic_arguments(ctx, sources)?;
                if self
                    .runtime_target(crate::engine::solve::Runtime::Assign)
                    .is_some()
                {
                    let packed = self.packed_values(ctx, &sources)?;
                    self.runtime_call(
                        ctx,
                        crate::engine::solve::Runtime::Assign,
                        &[target, packed],
                    )?
                    .ok_or_else(|| internal!("missing runtime assign"))?
                } else {
                    // Each call checks the target, so without sources one skipped `undefined`
                    // source checks it.
                    let sources = match sources.is_empty() {
                        true => vec![self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])],
                        false => sources,
                    };
                    for source in sources {
                        self.intrinsic_void(ctx, Intrinsic::JsonAssign, vec![target, source]);
                    }
                    target
                }
            }
            Expr::Number(value) => self.number(ctx, *value),
            Expr::Integer(value) => self.number(ctx, *value as f64),
            Expr::Bool(value) => self.boolean(ctx, *value),
            Expr::String(text) => self.string(ctx, text),
            Expr::ScopedTemp { id, value, body } => {
                return self.with_temp(ctx, *id, value, |this, ctx| {
                    this.instance_operand(ctx, body, expected, required)
                });
            }
            Expr::Void(operand) => {
                self.effect(ctx, operand)?;
                self.absent_literal(ctx, false, expected)?
            }
            Expr::Sequence(parts) => {
                let Some((last, effects)) = parts.split_last() else {
                    return Ok(None);
                };
                for part in effects {
                    self.effect(ctx, part)?;
                }
                return self.instance_operand(ctx, last, expected, required);
            }
            Expr::Undefined if !required => return Ok(None),
            Expr::Call {
                callee,
                args,
                byte_offset,
                ..
            } => {
                return self
                    .call(ctx, callee, args, *byte_offset)
                    .map_err(|error| self.shapes.annotate_call(error, *byte_offset));
            }
            Expr::StaticMethodCall {
                class_name,
                method_name,
                ..
            } => bail_diag!(
                codes::TYPE_MISMATCH,
                "static method {class_name}.{method_name} not found"
            ),
            Expr::ProcessExit(code) => {
                let code = match code {
                    Some(code) => {
                        let code = self.expression(ctx, code)?;
                        self.checked_number(ctx, code, "process.exit takes a number")?
                    }
                    None => self.number(ctx, 0.0),
                };
                let status = self.emit_value(ExitOp::new(ctx, code), ctx);
                self.propagate(ctx, status);
                self.after_terminator(ctx);
                return Ok(None);
            }
            Expr::LocalGet(id) => self
                .load_local(ctx, *id)
                .map_err(|error| self.shapes.annotate_local(error, *id))?,
            Expr::Null | Expr::Undefined => {
                self.absent_literal(ctx, matches!(expr, Expr::Null), expected)?
            }
            // A local that holds one known function, which may be a module binding another
            // function assigns, stores nothing.
            Expr::LocalSet(id, value)
                if [self.frame.owner, crate::engine::BodyOwner::Initializer]
                    .into_iter()
                    .any(|owner| {
                        matches!(
                            self.shapes.specialization.instances.storage(owner, *id),
                            Some(crate::engine::Storage::ErasedFunction(_))
                        )
                    }) =>
            {
                self.discard_function_operand(ctx, value)?;
                return Ok(None);
            }
            Expr::LocalSet(id, value) => self
                .local_set(ctx, *id, value)
                .map_err(|error| self.shapes.annotate_local(error, *id))?,
            Expr::Update { id, op, prefix } => {
                let op = match op {
                    UpdateOp::Increment => BinaryOp::Add,
                    UpdateOp::Decrement => BinaryOp::Sub,
                };
                self.update(ctx, *id, &op, *prefix)
                    .map_err(|error| self.shapes.annotate_local(error, *id))?
            }
            Expr::Binary {
                op, left, right, ..
            } => self.binary_expression(ctx, op, [left, right], [None; 2])?,
            Expr::Compare {
                op, left, right, ..
            } => self.comparison(ctx, op, [left, right], [None; 2])?,
            Expr::IsUndefinedOrBareNan(value) => {
                let value = self.expression(ctx, value)?;
                self.is_undefined(ctx, value)?
            }
            Expr::Logical {
                op, left, right, ..
            } => self.logical(ctx, op, left, right, expected)?,
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => self.conditional(ctx, condition, then_expr, else_expr, expected)?,
            Expr::Unary { op, operand } => self.unary(ctx, op, operand, [None; 2])?,

            Expr::ArrayPushSpread { array_id, source } => {
                let array = self.load_local(ctx, *array_id)?;
                let array = self.defined(ctx, array)?;
                let elem = self.array_element(ctx, array)?;
                self.array_argument(ctx, elem, (source, true))?
                    .append_to(self, ctx, array);
                self.array_length(ctx, array)
            }
            Expr::CallSpread { callee, args, .. } => self.array_push_spread(ctx, callee, args)?,
            Expr::MathHypot(values) => self.math_hypot(ctx, values)?,
            Expr::MathMin(values) => self.math_extremum(ctx, false, Arguments::Plain(values))?,
            Expr::MathMax(values) => self.math_extremum(ctx, true, Arguments::Plain(values))?,
            Expr::MathMinSpread(array) => {
                self.math_extremum(ctx, false, Arguments::OneSpread(array))?
            }
            Expr::MathMaxSpread(array) => {
                self.math_extremum(ctx, true, Arguments::OneSpread(array))?
            }
            Expr::StructuredClone { value, .. } => {
                let val = self.expression_with(ctx, value, expected)?;
                self.clone_structured_value(ctx, val)?
            }
            Expr::ParseInt { string, radix } => {
                let value = self.expression(ctx, string)?;
                let text = self.display(ctx, value)?;
                let radix = self.number_or(ctx, radix.as_deref(), 0.0)?;
                self.intrinsic(ctx, Intrinsic::ParseInt, vec![text, radix])
            }
            Expr::Uint8ArraySet {
                array,
                index,
                value,
            } => {
                let bytes = self.typed_operand(ctx, array, Kind::Bytes, "a Uint8Array")?;
                self.set_byte_index(ctx, bytes, index, value)?
            }
            Expr::TextDecoderNew {
                label,
                fatal,
                ignore_bom,
            } => self.text_decoder(ctx, label, fatal, ignore_bom)?,
            Expr::TextDecoderDecode { decoder, input } => {
                let decoder = self.typed_operand(ctx, decoder, Kind::Decoder, "a TextDecoder")?;
                self.decode(ctx, decoder, Some(input), None)?
            }
            Expr::TextDecoderEncoding(decoder) => {
                self.typed_operand(ctx, decoder, Kind::Decoder, "a TextDecoder")?;
                self.string(ctx, "utf-8")
            }
            Expr::StringFromCharCode(_) | Expr::StringFromCharCodeSpread(_) => {
                bail_unsupported!("fromCharCode uses UTF-16 code units; use fromCodePoint")
            }
            Expr::JsonParse(text) => {
                let text = self.string_operand(ctx, text)?;
                self.parse_json_text(ctx, text, expected)?
            }
            Expr::JsonParseTyped { text, ty, .. } => {
                let text = self.string_operand(ctx, text)?;
                let target = if matches!(ty, HirType::Any | HirType::Unknown) {
                    expected.unwrap_or_else(|| JsonType::get(ctx).into())
                } else {
                    self.shapes
                        .resolved_binding(
                            self.shapes
                                .specialization
                                .instances
                                .expressions()
                                .annotation(expr)?,
                        )?
                        .expected_type(ctx)
                };
                let parsed = self.parse_json_text(ctx, text, Some(target))?;
                let decoded = self.fit(ctx, parsed, target)?;
                if expected != Some(target) {
                    self.bigint_view(ctx, decoded)
                } else {
                    decoded
                }
            }
            Expr::JsonStringify(value) => {
                let value = self.stringify_operand(ctx, value)?;
                self.stringify(ctx, value)?
            }
            Expr::JsonStringifyFull(value, replacer, space) => {
                ensure_unsupported!(
                    matches!(&**space, Expr::Null | Expr::Undefined),
                    "{JSON_CALLBACKS}"
                );
                let value = self.stringify_operand(ctx, value)?;
                self.effect(ctx, replacer)?;
                self.stringify(ctx, value)?
            }
            Expr::JsonParseWithReviver(text, reviver) => {
                ensure_unsupported!(
                    matches!(&**reviver, Expr::Null | Expr::Undefined),
                    "{JSON_CALLBACKS}"
                );
                let text = self.string_operand(ctx, text)?;
                self.parse_json_text(ctx, text, expected)?
            }
            Expr::TypeOf(value) => {
                let value = self.expression(ctx, value)?;
                self.type_of(ctx, value)?
            }
            Expr::ErrorNew(message) => {
                let message = match message {
                    Some(message) => self.error_message(ctx, message)?,
                    None => self.no_error_message(ctx),
                };
                self.emit_value(ErrorNewOp::new(ctx, ErrorKind::Any, message), ctx)
            }
            Expr::TypeErrorNew(message)
            | Expr::RangeErrorNew(message)
            | Expr::ReferenceErrorNew(message)
            | Expr::SyntaxErrorNew(message) => {
                let kind = match expr {
                    Expr::TypeErrorNew(_) => ErrorKind::TypeError,
                    Expr::RangeErrorNew(_) => ErrorKind::RangeError,
                    Expr::ReferenceErrorNew(_) => ErrorKind::ReferenceError,
                    _ => ErrorKind::SyntaxError,
                };
                let message = self.error_message(ctx, message)?;
                self.emit_value(ErrorNewOp::new(ctx, kind, message), ctx)
            }
            // Literal causes keep their authored value through the shared cause conversion.
            Expr::ErrorNewWithCause { message, cause } => {
                self.error_with_cause(ctx, ErrorKind::Any, message, cause)?
            }
            Expr::ErrorNewWithOptions {
                kind: error_kind,
                message,
                options,
            } => self.error_with_options(ctx, *error_kind, message, options)?,
            Expr::InstanceOf {
                expr: value,
                ty,
                ty_expr,
                ..
            } => {
                let (class, binding) = hir_compat::instance_class(ty, ty_expr.as_deref());
                self.instance_of(ctx, value, class, binding)?
            }
            Expr::Await(promise, _) => self.await_(ctx, promise)?,
            Expr::New {
                class_name,
                args,
                byte_offset,
                ..
            } if class_name == "DataView" && self.shapes.is_builtin(expr) => self
                .data_view(ctx, args)
                .map_err(|error| self.shapes.annotate_call(error, *byte_offset))?,
            Expr::New {
                class_name, args, ..
            } if class_name == "AbortController" && self.shapes.is_builtin(expr) => {
                ensure_diag!(
                    args.is_empty(),
                    codes::TYPE_MISMATCH,
                    "new AbortController takes no arguments"
                );
                self.intrinsic(ctx, Intrinsic::AbortNew, vec![])
            }
            Expr::New {
                class_name, args, ..
            } if matches!(class_name.as_str(), "Headers" | "Response" | "Request")
                && self.shapes.is_builtin(expr) =>
            {
                self.web_new(ctx, class_name, args)?
            }
            Expr::NativeMethodCall { args, .. } if hir_compat::is_response_json(expr) => {
                self.response_json(ctx, args)?
            }
            Expr::NativeMethodCall { args, .. } if hir_compat::is_writable_to_web(expr) => {
                self.writable_to_web(ctx, args)?
            }
            Expr::NativeMethodCall {
                object: Some(object),
                method,
                args,
                ..
            } => self.web_method(ctx, object, method, args)?,
            _ if let Some(args) = hir_compat::super_arguments(expr) => {
                let BodyOwner::Function(id) = self.frame.owner else {
                    bail_internal!("super outside constructor")
                };
                let Body::Constructor(class, _) = self.signature(id)?.body else {
                    bail_internal!("super outside constructor")
                };
                let slot = self
                    .frame
                    .this_slot
                    .ok_or_else(|| internal!("missing super receiver"))?;
                let env = self.frame.class_env()?;
                let constructor = self.json_get(ctx, env, "class");
                let base = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![constructor]);
                let this = self.load(ctx, slot)?;
                let packed = self.pack_arguments(ctx, args)?;
                let instance = self.construct_parent(ctx, base, this, packed)?;
                self.store(ctx, slot, instance);
                self.initialize_class_fields(ctx, instance, class)?;
                instance
            }
            _ if let Some((method, args)) = hir_compat::super_method(expr) => {
                let home = if let Expr::ObjectSuperMethodCall { home, .. } = expr {
                    self.dynamic_operand(ctx, home)?
                } else {
                    let env = self.frame.class_env()?;
                    let class = self.json_get(ctx, env, "class");
                    self.json_get(ctx, class, "prototype")
                };
                let key = self.string(ctx, method);
                let base = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![home]);
                let callee = self.dynamic_property(ctx, base, key, None)?;
                let receiver = self.class_this(ctx)?;
                let packed = self.pack_arguments(ctx, Arguments::Plain(args))?;
                self.dispatch_packed(ctx, callee, Some(receiver), packed, false)?
            }
            Expr::This => self.class_this(ctx)?,
            Expr::ThisProvenClass(class_name) => {
                self.boolean(ctx, self.is_proven_this_class(ctx, class_name))
            }
            Expr::StaticFieldGet { field_name, .. } | Expr::StaticFieldSet { field_name, .. }
                if let Some(class) = self.value_class(expr) =>
            {
                let constructor = self.class_object(ctx, class)?;
                let key = self.string(ctx, field_name);
                let assigned = match expr {
                    Expr::StaticFieldSet { value, .. } => Some(self.dynamic_operand(ctx, value)?),
                    _ => None,
                };
                let read = self.dynamic_property(ctx, constructor, key, assigned)?;
                assigned.unwrap_or(read)
            }
            Expr::StaticFieldGet { field_name, .. } | Expr::StaticFieldSet { field_name, .. }
                if self
                    .shapes
                    .specialization
                    .instances
                    .expressions()
                    .static_field(expr)
                    .is_none() =>
            {
                let id = self
                    .shapes
                    .symbol(expr)
                    .and_then(|s| s.class_id())
                    .ok_or_else(|| internal!("missing class for computed field"))?;
                let env = self.shared_class_environment(ctx, id.0)?;
                self.class_slot(ctx, env, field_name, expr)?
            }
            // A field holding one known function stores nothing.
            Expr::StaticFieldSet { value, .. } if self.shapes.erased_static(expr) => {
                self.discard_function_operand(ctx, value)?;
                return Ok(None);
            }
            Expr::StaticFieldGet {
                class_name,
                field_name,
            } => self.load_local(ctx, self.shapes.static_field(expr, class_name, field_name)?)?,
            Expr::StaticFieldSet {
                class_name,
                field_name,
                value,
                ..
            } => self.local_set(
                ctx,
                self.shapes.static_field(expr, class_name, field_name)?,
                value,
            )?,
            Expr::New {
                args, byte_offset, ..
            } if let Some(class) = self.shapes.symbol(expr).and_then(|s| s.instance()) => self
                .class_new(ctx, class, args)
                .map_err(|error| self.shapes.annotate_call(error, *byte_offset))?,
            Expr::New {
                class_name, args, ..
            } if class_name == "Array" && self.shapes.is_builtin(expr) => {
                self.array_constructor(ctx, args, expected)?
            }
            Expr::New { class_name, .. } => {
                let fields = self
                    .object_literal_pairs(expr)
                    .ok_or_else(|| unsupported!("class {class_name} is not supported yet"))?
                    .collect::<Vec<_>>();
                self.record_literal(ctx, &fields, expected, RecordKind::Object)?
            }
            // `[a, b]` where a tuple is expected: its record `{ _0: a, _1: b }`.
            Expr::Array(items, _)
                if expected.is_some_and(|ty| {
                    perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))
                        .is_some_and(|record| record.deref(ctx).kind() == RecordKind::Tuple)
                }) =>
            {
                let names: Vec<String> = (0..items.len()).map(|i| format!("_{i}")).collect();
                let fields: Vec<(&str, &'s Expr)> =
                    names.iter().map(String::as_str).zip(items).collect();
                self.record_literal(ctx, &fields, expected, RecordKind::Tuple)?
            }
            Expr::Array(items, _) => self.array_literal(ctx, items, expected)?,
            Expr::ArraySpread(items) => self.array_spread(ctx, items, expected)?,
            Expr::ArrayFrom(iterable, _) => self.array_from(ctx, iterable, None, None, expected)?,
            Expr::ArrayFromMapped {
                iterable,
                map_fn,
                this_arg,
            } => self.array_from(ctx, iterable, Some(map_fn), this_arg.as_deref(), expected)?,
            Expr::Object(fields) => {
                let pairs: Vec<(&str, &'s Expr)> =
                    fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
                self.record_literal(ctx, &pairs, expected, RecordKind::Object)?
            }
            _ => return Err(unsupported_expression(expr)),
        };
        self.narrow_value(ctx, || crate::narrowing::path(expr), value)
            .map(Some)
    }

    /// A bigint literal (`0x…n`, `1_000n`), independent of WIT transport widths.
    pub(super) fn with_temp<T>(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        expr: &'s Expr,
        body: impl FnOnce(&mut Self, &mut Context) -> Result<T>,
    ) -> Result<T> {
        let value = self.expression(ctx, expr)?;
        let binding = self.initialized_local(ctx, value);
        let previous = self.locals.replace(id, Some(binding))?;
        let result = body(self, ctx);
        self.locals.replace(id, previous)?;
        result
    }

    /// Raises the integrity level of `value` to the one the node flag `level` records.
    pub(super) fn set_integrity(
        &mut self,
        ctx: &mut Context,
        value: Value,
        level: u32,
    ) -> Result<()> {
        let set = self.weak_table(ctx, "closed")?;
        let level = self.i32(ctx, u64::from(level));
        self.intrinsic_void(ctx, Intrinsic::JsonSetIntegrity, vec![set, value, level]);
        Ok(())
    }

    fn intern_symbol(&mut self, ctx: &mut Context, name: Value, registered: bool) -> Result<Value> {
        let table = if registered {
            "registered_symbols"
        } else {
            "well_known_symbols"
        };
        let registry = self.cached_json(ctx, table.into(), |b, ctx| {
            Ok(b.intrinsic(ctx, Intrinsic::JsonObject, vec![]))
        })?;
        let registered = self.boolean(ctx, registered);
        Ok(self.intrinsic(
            ctx,
            Intrinsic::SymbolIntern,
            vec![registry, name, registered],
        ))
    }

    pub(super) fn well_known_symbol(&mut self, ctx: &mut Context, name: &str) -> Result<Value> {
        let text = self.string(ctx, &format!("Symbol.{name}"));
        self.intern_symbol(ctx, text, false)
    }

    fn bigint_literal(&mut self, ctx: &mut Context, text: &str) -> Result<Value> {
        use pliron::utils::apint::{APInt, bw};
        let text = text.trim_end_matches('n').replace('_', "");
        let (radix, digits) =
            if let Some(n) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
                (16, n)
            } else if let Some(n) = text.strip_prefix("0o").or_else(|| text.strip_prefix("0O")) {
                (8, n)
            } else if let Some(n) = text.strip_prefix("0b").or_else(|| text.strip_prefix("0B")) {
                (2, n)
            } else {
                (10, text.as_str())
            };
        let value = match u64::from_str_radix(digits, radix) {
            Ok(value) => APInt::from_u64(value, bw(64)),
            Err(_) => {
                let width = digits
                    .len()
                    .checked_mul(4)
                    .ok_or_else(|| Diagnostic::unsupported("bigint literal too large"))?;
                APInt::from_str(digits, width, radix as u8)
                    .map_err(|_| Diagnostic::new(codes::PARSE_ERROR, "invalid bigint literal"))?
            }
        };
        let width = u32::try_from(value.bw())
            .map_err(|_| Diagnostic::unsupported("bigint literal too large"))?;
        let ty = IntegerType::get(ctx, width, Signedness::Unsigned);
        let magnitude = IntegerAttr::new(ty, value);
        Ok(self.emit_value(perry_mir::BigIntConstOp::new(ctx, magnitude), ctx))
    }

    /// Emit an absent literal in an optional or unknown type, defaulting to an optional number when unconstrained.
    pub(super) fn absent_literal(
        &mut self,
        ctx: &mut Context,
        null: bool,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if expected.is_some_and(|ty| ty.deref(ctx).is::<JsonType>()) {
            let intrinsic = if null {
                Intrinsic::JsonNull
            } else {
                Intrinsic::JsonUndefined
            };
            return Ok(self.intrinsic(ctx, intrinsic, vec![]));
        }
        let ty = match expected {
            Some(ty) => ty,
            None => {
                let number = FP64Type::get(ctx).into();
                let kind = if null {
                    perry_mir::Absence::Null
                } else {
                    perry_mir::Absence::Undefined
                };
                perry_mir::OptionalType::get_with(ctx, number, kind).into()
            }
        };
        let allowed = absence(ctx, ty).is_some_and(|a| {
            if null {
                a.admits_null()
            } else {
                a.admits_undefined()
            }
        });
        ensure_diag!(
            allowed,
            codes::TYPE_MISMATCH,
            "{} is not admitted by the declared type",
            if null { "null" } else { "undefined" }
        );
        Ok(if null {
            self.emit_value(NullOp::new(ctx, ty), ctx)
        } else {
            self.emit_value(UndefinedOp::with_type(ctx, ty), ctx)
        })
    }

    /// `local = value`, fitted to the local's type.
    pub(super) fn local_set(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        value: &'s Expr,
    ) -> Result<Value> {
        let local = self.local_binding(id)?;
        let writes = local.writes;
        let assigned = self.expression_with(ctx, value, Some(writes.expected_type(ctx)))?;
        if writes.carrier.deref(ctx).is::<JsonType>()
            && local.cell.is_none()
            && self
                .shapes
                .specialization
                .instances
                .local(id)?
                .flags
                .contains(crate::engine::types::LocalFlags::INFERRED_DEFERRED)
            && !perry_mir::JsonSchema::supports_boxing(ctx, assigned.get_type(ctx))
        {
            let name = self.shapes.local_name(id).unwrap_or("<unknown>");
            let kind = kind(ctx, assigned)?.label();
            bail_diag!(
                codes::UNSUPPORTED_TYPE,
                "local '{name}' cannot store {kind} together with its other assigned types"
            );
        }
        let result = self.assign_local(ctx, local, assigned)?;
        self.assignment_narrowing(ctx, id, (value, assigned), writes.carrier);
        Ok(result)
    }

    /// `++local`, `local--` and their relatives.
    pub(super) fn update(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        op: &BinaryOp,
        prefix: bool,
    ) -> Result<Value> {
        let local = self.local_binding(id)?;
        let old = self.load_local(ctx, id)?;
        let (old, new) = self.numeric_update(ctx, old, op)?;
        let stored = self.assign_local(ctx, local, new)?;
        self.variant_guards.assign(id);
        Ok(if prefix { stored } else { old })
    }

    pub(super) fn branch_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        solved: TypeHandle,
    ) -> Result<Value> {
        let context = match expr {
            Expr::Null
            | Expr::Undefined
            | Expr::Void(_)
            | Expr::Array(..)
            | Expr::ArraySpread(_)
            | Expr::Object(_)
            | Expr::ObjectSpread { .. }
            | Expr::Sequence(_) => true,
            Expr::New { .. } => self.object_literal_pairs(expr).is_some(),
            _ => false,
        };
        self.expression_with(ctx, expr, context.then_some(solved))
    }

    pub(super) fn conditional(
        &mut self,
        ctx: &mut Context,
        condition: &'s Expr,
        then_expr: &'s Expr,
        else_expr: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let solved = expected
            .ok_or_else(|| Diagnostic::internal("emitter omitted the conditional result type"))?;
        let test = self.condition(ctx, condition)?;
        let guard = crate::narrowing::DefinedGuard::of(condition);
        let arm = |b: &mut Self, ctx: &mut Context, truth, expr, opposite: &Expr| {
            b.variant_guards.condition(condition, truth);
            let value = b.branch_operand(ctx, expr, solved)?;
            if guard.as_ref().is_some_and(|g| g.proves(truth, expr))
                && !matches!(opposite, Expr::Undefined)
            {
                b.strip_undefined(ctx, value)
            } else {
                Ok(value)
            }
        };
        let branch = self.variant_guards.branch();
        let mut then_arm = None;
        let value = self.choose_with(
            ctx,
            test,
            |b, ctx| {
                let value = arm(b, ctx, true, then_expr, else_expr);
                then_arm = Some(b.variant_guards.other_arm(branch));
                value
            },
            |b, ctx| arm(b, ctx, false, else_expr, then_expr),
            |ctx, values| crate::lower::coerce::result_carrier(ctx, solved, &values),
        )?;
        let Some(then_arm) = then_arm else {
            bail_internal!("a conditional lowered without its then arm");
        };
        self.variant_guards.join(branch, then_arm, true, true);
        Ok(value)
    }

    /// `await promise` in an async function.
    fn await_(&mut self, ctx: &mut Context, promise: &'s Expr) -> Result<Value> {
        ensure_unsupported!(self.is_async, "await is only valid in async functions");
        let promise = self.expression(ctx, promise)?;
        let present = present_type(ctx, promise.get_type(ctx));
        ensure_unsupported!(
            present.deref(ctx).is::<PromiseType>()
                || matches!(
                    Kind::of(ctx, present),
                    Some(Kind::Number | Kind::Boolean | Kind::String | Kind::BigInt)
                ),
            "await supports promises and primitive values"
        );
        let promise = self.as_promise_value(ctx, promise)?;
        let op = AwaitOp::new(ctx, promise).to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }
}
