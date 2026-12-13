//! Expressions: the dispatch over HIR expressions, and locals, literals and member reads.
use super::*;
use crate::lower::{classes::StaticField, json::JSON_CALLBACKS};

mod instances;
mod members;
pub(super) use members::Member;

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
        if hir_compat::redundant_brand(expr) {
            return Ok(None);
        }
        if !required && self.shapes.specialization.instances.locals.is_release(expr) {
            return Ok(None);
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
                    let json = JsonType::get(ctx).into();
                    let input = if let Some(record) = collections::iterable_record(ctx, ty) {
                        let source = self.defined(ctx, value)?;
                        let cursor = collections::LiveCursor::open(self, ctx, source, record)?;
                        Some(control_flow::DynamicInput::Cursor {
                            cursor,
                            output: self.entry_slot(ctx, json),
                        })
                    } else if matches!(
                        Kind::of(ctx, present_type(ctx, ty)),
                        Some(Kind::Json | Kind::String)
                    ) {
                        let source = self.fit(ctx, value, json)?;
                        Some(self.dynamic_input(ctx, source, false)?)
                    } else {
                        None
                    };
                    if let Some(input) = input {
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
                    let v = self.defined(ctx, v)?;
                    if v.get_type(ctx).deref(ctx).is::<JsonType>() {
                        self.intrinsic_void(ctx, Intrinsic::JsonRequireCoercible, vec![v]);
                    }
                    Ok(v)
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
                        && let control_flow::DynamicInput::Runtime(iterator) = pattern.input
                    {
                        let done = self.expression(ctx, done)?;
                        let done = self.truthy(ctx, done)?;
                        let close = self.new_block(ctx, "pattern_close");
                        let after = self.new_block(ctx, "pattern_close_done");
                        self.emit(CondBrOp::new(ctx, done, after, vec![], close, vec![]), ctx);
                        self.switch_to(close);
                        iterator.close(self, ctx, abrupt)?;
                        self.jump(ctx, after);
                        self.switch_to(after);
                    }
                    self.absent_literal(ctx, false, expected)
                }
                hir_compat::RecordExpr::RestAppend(array, item) => {
                    let array = self.expression(ctx, array)?;
                    self.append_slot(ctx, array, item)?;
                    Ok(array)
                }
            }
            .map(Some);
        }
        if let Some(value) = self.url_expression(ctx, expr)? {
            return Ok(Some(value));
        }
        let value = match expr {
            Expr::ObjectKeys(obj) if matches!(**obj, Expr::ProcessEnv) => {
                self.intrinsic(ctx, Intrinsic::EnvKeys, vec![])
            }
            Expr::ForInKeys(obj) => {
                let view = self.dynamic_operand(ctx, obj)?;
                self.intrinsic(ctx, Intrinsic::JsonForInKeys, vec![view])
            }
            Expr::ObjectIs(a, b) => {
                if let Some(value) = self.absence_test(ctx, CompareKind::Eq, false, a, b)? {
                    return Ok(Some(value));
                }
                let lhs = self.expression(ctx, a)?;
                let rhs = self.expression(ctx, b)?;
                self.same_value(ctx, lhs, rhs, crate::lower::operators::Equality::SameValue)?
            }
            Expr::Delete(inner) => {
                self.discard_function_operand(ctx, inner)?;
                self.boolean(ctx, true)
            }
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
            Expr::PrivateGuard { .. }
            | Expr::PrivateBrandCheck { .. }
            | Expr::RegisterClassCaptures { .. }
            | Expr::RefreshClassExprCaptures { .. }
            | Expr::ClassCaptureValue { .. }
            | Expr::ClassEnvGet { .. }
            | Expr::ClassEnvSet { .. } => match self.class_expression(ctx, expr)? {
                Some(value) => value,
                None => return Ok(None),
            },
            Expr::LinkGeneratorPrototype {
                obj,
                fixed_state: true,
                ..
            } => {
                use crate::engine::builtins::GeneratorKind;
                let step = self.dynamic_operand(ctx, obj)?;
                match self.runtime_call(
                    ctx,
                    crate::engine::solve::Runtime::AsyncGenerator,
                    &[step],
                )? {
                    Some(resume) => self.generator_object(ctx, resume, GeneratorKind::Async)?,
                    None => self.generator_object(ctx, step, GeneratorKind::Sync)?,
                }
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
                self.set_integrity(ctx, value, level);
                value
            }
            Expr::ObjectSpread { parts } => self.object_spread(ctx, parts, expected, None)?,
            Expr::ObjectRest {
                object,
                exclude_keys,
                computed_keys,
            } => self.object_rest(ctx, object, exclude_keys, computed_keys, expected)?,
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
                let packed = self.packed_values(ctx, &sources)?;
                self.runtime_call(
                    ctx,
                    crate::engine::solve::Runtime::Assign,
                    &[target, packed],
                )?
                .ok_or_else(|| internal!("missing runtime assign"))?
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
            Expr::LocalSet(id, value) => {
                return self
                    .assign_binding(ctx, *id, value)
                    .map_err(|error| self.shapes.annotate_local(error, *id));
            }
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
            } => self.binary_expression(
                ctx,
                op,
                [left, right],
                [None; 2],
                crate::engine::types::Ty::NUMBER,
            )?,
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

            Expr::ArrayPush {
                array_id, value, ..
            } => {
                let array = self.load_local(ctx, *array_id)?;
                let array = self.defined(ctx, array)?;
                self.append_slot(ctx, array, value)?;
                self.array_length(ctx, array)
            }
            Expr::ArrayPushSpread { array_id, source } => {
                let array = self.load_local(ctx, *array_id)?;
                let array = self.defined(ctx, array)?;
                let elem = self.array_element(ctx, array)?;
                self.array_argument(ctx, elem, (source, true))?
                    .append_to(self, ctx, array);
                self.array_length(ctx, array)
            }
            Expr::CallSpread { callee, args, .. } => self.call_spread(ctx, callee, args)?,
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
            Expr::TextDecoderNew {
                label,
                fatal,
                ignore_bom,
            } => self.text_decoder(ctx, label, fatal, ignore_bom)?,
            Expr::StringFromCharCode(_) | Expr::StringFromCharCodeSpread(_) => {
                bail_unsupported!("fromCharCode uses UTF-16 code units; use fromCodePoint")
            }
            Expr::JsonParse(text) => self.parse_json_text(ctx, text, expected)?,
            Expr::JsonParseTyped { text, ty, .. } => {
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
                self.intrinsic(ctx, Intrinsic::AbortControllerNew, vec![])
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
                object: Some(_),
                method,
                ..
            } => {
                bail_unsupported!("{method} is not supported on this receiver");
            }
            _ if let Some(args) = hir_compat::super_arguments(expr) => {
                let BodyOwner::Function(id) = self.frame.owner else {
                    bail_internal!("super outside constructor")
                };
                let Body::Constructor(class, _) = self.signature(id)?.body else {
                    bail_internal!("super outside constructor")
                };
                let This::Derived { allocation, slot } = self.frame.this else {
                    bail_internal!("super outside derived constructor")
                };
                let env = self.frame.class_env()?;
                let constructor = self.json_get(ctx, env, "class");
                let base = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![constructor]);
                let packed = self.pack_arguments(ctx, args)?;
                let instance = self.construct_parent(ctx, base, allocation, packed)?;
                let current = self.load(ctx, slot)?;
                let missing = self.is_undefined(ctx, current)?;
                let duplicate = self.not(ctx, missing);
                let next = self.enter_case(ctx, duplicate);
                self.raise_error(
                    ctx,
                    ErrorKind::ReferenceError,
                    "Super constructor may only be called once",
                );
                self.switch_to(next);
                self.store(ctx, slot, instance);
                self.initialize_class_fields(ctx, instance, class)?;
                instance
            }
            _ if let Some(member) = hir_compat::super_member(expr) => {
                use crate::engine::solve::Runtime;
                use hir_compat::SuperAccess;
                let (home, receiver) = if let Some((home, receiver)) = member.home {
                    let receiver = self.dynamic_operand(ctx, receiver)?;
                    (self.dynamic_operand(ctx, home)?, receiver)
                } else if let Some(class) = self.shapes.symbol(expr).and_then(|s| s.reflective) {
                    let constructor = if class.per_evaluation {
                        let env = self.frame.class_env()?;
                        self.json_get(ctx, env, "class")
                    } else {
                        self.class_object(ctx, class)?
                    };
                    (constructor, constructor)
                } else {
                    let env = self.frame.class_env()?;
                    let class = self.json_get(ctx, env, "class");
                    let this = self.class_this(ctx)?;
                    (
                        self.json_get(ctx, class, "prototype"),
                        self.box_json(ctx, this)?,
                    )
                };
                let key = self.member_key(ctx, member.key)?;
                let base = self.intrinsic(ctx, Intrinsic::JsonGetPrototype, vec![home]);
                let value = if let SuperAccess::Set(rhs) = member.access {
                    let value = self.dynamic_operand(ctx, rhs)?;
                    self.runtime_call(ctx, Runtime::SetSuper, &[base, key, value, receiver])?
                } else {
                    let key = self.primitive_operand(ctx, key, "string")?;
                    self.runtime_call(ctx, Runtime::OrdinaryGet, &[base, key, receiver])?
                }
                .ok_or_else(|| internal!("missing super member operation"))?;
                if let SuperAccess::Call(args) = member.access {
                    let packed = self.pack_arguments(ctx, Arguments::Plain(args))?;
                    self.dispatch_packed(ctx, value, Some(receiver), packed, false)?
                } else {
                    value
                }
            }
            Expr::This => self.class_this(ctx)?,
            Expr::ThisProvenClass(class_name) => {
                self.boolean(ctx, self.is_proven_this_class(ctx, class_name))
            }
            Expr::StaticFieldGet { field_name, .. } | Expr::StaticFieldSet { field_name, .. } => {
                match self.static_field(expr) {
                    Some(StaticField::Class(class, definition)) => {
                        let constructor = self.class_object(ctx, class)?;
                        let assigned = match expr {
                            Expr::StaticFieldSet { value, .. } => {
                                Some(self.dynamic_operand(ctx, value)?)
                            }
                            _ => None,
                        };
                        if let (Some(field), Some(value)) = (definition, assigned) {
                            self.define_field(
                                ctx,
                                class,
                                constructor,
                                hir_compat::FieldKey::of(field),
                                value,
                            )?;
                            value
                        } else {
                            let key = self.string(ctx, field_name);
                            let read = self.dynamic_property(ctx, constructor, key, assigned)?;
                            assigned.unwrap_or(read)
                        }
                    }
                    Some(StaticField::Local(id)) => {
                        if let Expr::StaticFieldSet { value, .. } = expr {
                            return self.assign_binding(ctx, id, value);
                        }
                        self.load_local(ctx, id)?
                    }
                    None => {
                        let id = self
                            .shapes
                            .symbol(expr)
                            .and_then(|s| s.class_id())
                            .ok_or_else(|| internal!("missing class for computed field"))?;
                        let env = self.shared_class_environment(ctx, id.0)?;
                        self.class_slot(ctx, env, field_name, expr)?
                    }
                }
            }
            Expr::New { byte_offset, .. }
                if let Some(class) = self.shapes.symbol(expr).and_then(|s| s.instance()) =>
            {
                self.class_new(ctx, class, expr)
                    .map_err(|error| self.shapes.annotate_call(error, *byte_offset))?
            }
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
            Expr::Object(fields) => {
                let pairs: Vec<(&str, &'s Expr)> =
                    fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
                self.record_literal(ctx, &pairs, expected, RecordKind::Object)?
            }
            _ => return Err(unsupported_expression(expr)),
        };
        Ok(Some(value))
    }

    pub(super) fn with_temp<T>(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        expr: &'s Expr,
        body: impl FnOnce(&mut Self, &mut Context) -> Result<T>,
    ) -> Result<T> {
        let value = self.expression(ctx, expr)?;
        let binding = self.initialized_local(ctx, value);
        let scope = self.shapes.bindings.scope();
        self.shapes.bindings.insert(id, binding)?;
        let result = body(self, ctx);
        self.shapes.bindings.restore(scope);
        result
    }

    /// Raises the integrity level of `value` to the one the node flag `level` records.
    pub(super) fn set_integrity(&mut self, ctx: &mut Context, value: Value, level: u32) {
        let level = self.i32(ctx, u64::from(level));
        self.intrinsic_void(ctx, Intrinsic::JsonSetIntegrity, vec![value, level]);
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

    pub(super) fn bigint_literal(&mut self, ctx: &mut Context, text: &str) -> Result<Value> {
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

    fn assign_binding(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        value: &'s Expr,
    ) -> Result<Option<Value>> {
        if matches!(
            self.local_storage(id),
            Some(crate::engine::Storage::ErasedFunction(_))
        ) {
            self.discard_function_operand(ctx, value)?;
            return Ok(None);
        }
        self.local_set(ctx, id, value).map(Some)
    }

    /// `local = value`, fitted to the local's type.
    pub(super) fn local_set(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        value: &'s Expr,
    ) -> Result<Value> {
        let local = self.local_binding(ctx, id)?;
        let writes = local.writes;
        let assigned = self.expression_with(ctx, value, Some(writes.expected_type(ctx)))?;
        if writes.carrier.deref(ctx).is::<JsonType>()
            && !local.cell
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
        self.assign_local(ctx, local, assigned)
    }

    /// `++local`, `local--` and their relatives.
    pub(super) fn update(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        op: &BinaryOp,
        prefix: bool,
    ) -> Result<Value> {
        let local = self.local_binding(ctx, id)?;
        let old = self.load_local(ctx, id)?;
        let (old, new) = self.numeric_update(ctx, old, op)?;
        self.assign_local(ctx, local, new)?;
        Ok(if prefix { new } else { old })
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
        self.choose_with(
            ctx,
            test,
            |b, ctx| b.branch_operand(ctx, then_expr, solved),
            |b, ctx| b.branch_operand(ctx, else_expr, solved),
            |ctx, values| crate::lower::coerce::result_carrier(ctx, solved, &values),
        )
    }

    /// `await promise` in an async function.
    fn await_(&mut self, ctx: &mut Context, promise: &'s Expr) -> Result<Value> {
        ensure_unsupported!(self.is_async, "await is only valid in async functions");
        let promise = self.expression(ctx, promise)?;
        let present = present_type(ctx, promise.get_type(ctx));
        ensure_unsupported!(
            !present.deref(ctx).is::<JsonType>(),
            "await does not support dynamic values yet"
        );
        if !present.deref(ctx).is::<PromiseType>() {
            return Ok(promise);
        }
        let promise = self.as_promise_value(ctx, promise)?;
        let op = AwaitOp::new(ctx, promise).to_diag(ctx)?;
        Ok(self.emit_value(op, ctx))
    }
}
