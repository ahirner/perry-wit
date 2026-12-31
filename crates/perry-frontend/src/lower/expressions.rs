//! Expressions: the dispatch over HIR expressions, and locals, literals and member reads.
use super::*;
use crate::engine::decisions::SiteResolution;
use perry_mir::Holder;

mod instances;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Demand {
    Value,
    Effect,
}

pub(super) enum Store {
    Initialize,
    Assign,
}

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
        match self.instance_operand(ctx, expr, expected, Demand::Value)? {
            Some(value) => Ok(value),
            None if expected.is_some_and(|ty| ty.deref(ctx).is::<NeverType>()) => {
                Ok(self.never_value(ctx))
            }
            None => self.absent_literal(ctx, Absent::Undefined, expected),
        }
    }

    pub(super) fn source_operand(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        demand: Demand,
    ) -> Result<Option<Value>> {
        if let Some((local, name, value)) = hir_compat::checked_local(expr) {
            let result = match value {
                Some(value) => self.instance_operand(ctx, value, expected, demand)?,
                None => None,
            };
            let binding = self.local_binding(ctx, local)?;
            if let Some(guard) = binding.cell.and_then(|cell| cell.guard) {
                let cell = self.mir.load(ctx, binding.slot)?;
                self.check_initialized(ctx, guard, cell)?;
            } else {
                let ready = self
                    .mir
                    .emit_value(perry_mir::GlobalInitializedOp::new(ctx, binding.slot), ctx);
                let missing = self.not(ctx, ready);
                self.raise_if(
                    ctx,
                    missing,
                    ErrorKind::ReferenceError,
                    &hir_compat::tdz_message(name),
                );
            }
            return Ok(result);
        }
        if hir_compat::redundant_brand(expr) {
            return Ok(None);
        }
        if demand == Demand::Effect && self.definitions.plan.instances.locals.is_release(expr) {
            return Ok(None);
        }
        let locals = &self.definitions.plan.instances.locals;
        if let Expr::Compare {
            op: CompareOp::Lt,
            right,
            ..
        } = expr
            && let Some(crate::engine::iteration::RecordExpr::Length(source)) =
                locals.expression(right)
            && let Some(pattern) = self.frame.pattern(source)
        {
            let position = self.mir.load(ctx, pattern.position)?;
            let current = self.dynamic_step(ctx, pattern.input, position)?;
            let one = self.mir.number(ctx, 1.0);
            let next = self.mir.binary(ctx, BinaryKind::Add, current, one);
            self.mir.store(ctx, pattern.position, next);
            let end = self.mir.number(ctx, f64::INFINITY);
            return Ok(Some(self.mir.compare(ctx, CompareKind::Lt, current, end)));
        }
        if let Some(record) = locals.expression(expr) {
            return match record {
                crate::engine::iteration::RecordExpr::Value(value) => {
                    self.expression_with(ctx, value, expected)
                }
                crate::engine::iteration::RecordExpr::Payload(payload, expr) => {
                    let value = self.expression(ctx, expr)?;
                    let ty = value.get_type(ctx);
                    let json = JsonType::get(ctx).into();
                    let input = if let Some(record) = shapes::iterable_record(ctx, ty) {
                        let source = self.defined(ctx, value)?;
                        let cursor = self.open_cursor(ctx, source, record)?;
                        Some(frame::DynamicInput::Cursor {
                            cursor,
                            output: self.mir.entry_slot(ctx, json),
                        })
                    } else if matches!(Kind::of(ctx, present_type(ctx, ty)), Some(Kind::Array))
                        || perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))
                            .is_some_and(|r| r.deref(ctx).kind() == RecordKind::Tuple)
                    {
                        self.defined(ctx, value)?;
                        None
                    } else {
                        let source = self.fit(ctx, value, json)?;
                        Some(self.dynamic_input(ctx, source)?)
                    };
                    if let Some(input) = input {
                        let zero = self.mir.number(ctx, 0.0);
                        let position = self.mir.entry_slot(ctx, zero.get_type(ctx));
                        self.mir.store(ctx, position, zero);
                        self.frame.patterns.push(frame::PatternIterator {
                            payload,
                            input,
                            position,
                        });
                    }
                    Ok(value)
                }
                crate::engine::iteration::RecordExpr::RequireObject(value) => {
                    let v = self.defined_operand(ctx, value)?;
                    if v.get_type(ctx).deref(ctx).is::<JsonType>() {
                        self.intrinsic_void(ctx, VoidIntrinsic::JsonRequireCoercible, vec![v]);
                    }
                    Ok(v)
                }
                crate::engine::iteration::RecordExpr::Length(source) => {
                    let source = self.expression(ctx, source)?;
                    // A value that never exists has no length to read.
                    if source.get_type(ctx).deref(ctx).is::<NeverType>() {
                        return Ok(Some(source));
                    }
                    let source = self.defined(ctx, source)?;
                    if let Some(record) = perry_mir::typed::<RecordType>(ctx, source.get_type(ctx))
                        && record.deref(ctx).kind() == RecordKind::Tuple
                    {
                        let length = record.deref(ctx).fields().to_diag(ctx)?.len();
                        Ok(self.mir.number(ctx, length as f64))
                    } else {
                        Ok(self.mir.array_length(ctx, source))
                    }
                }
                crate::engine::iteration::RecordExpr::Close {
                    source,
                    done,
                    abrupt,
                } => {
                    if let Some(pattern) = self.frame.pattern(source)
                        && let frame::DynamicInput::Runtime(iterator) = pattern.input
                    {
                        let done = self.expression(ctx, done)?;
                        let done = self.truthy(ctx, done)?;
                        let close = self.mir.new_block(ctx, "pattern_close");
                        let after = self.mir.new_block(ctx, "pattern_close_done");
                        self.mir
                            .emit(CondBrOp::new(ctx, done, after, vec![], close, vec![]), ctx);
                        self.mir.switch_to(close);
                        self.close_iterator(iterator, ctx, abrupt)?;
                        self.mir.jump(ctx, after);
                        self.mir.switch_to(after);
                    }
                    self.absent_literal(ctx, Absent::Undefined, expected)
                }
                crate::engine::iteration::RecordExpr::RestAppend(array, item) => {
                    let array = self.defined_operand(ctx, array)?;
                    self.append_slot(ctx, array, item)?;
                    Ok(array)
                }
            }
            .map(Some);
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
                let lhs = self.expression(ctx, a)?;
                let rhs = self.expression(ctx, b)?;
                self.same_value(ctx, lhs, rhs, crate::lower::carriers::Equality::SameValue)?
            }
            Expr::Delete(inner) => {
                self.discard_function_operand(ctx, inner)?;
                self.mir.boolean(ctx, true)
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
                        CoerceNumber(expr) => {
                            self.number_coerce(ctx, expr, Intrinsic::JsonToNumber)
                        }
                        Required(expr, kind, label) => self.typed_operand(ctx, expr, kind, label),
                        Display(expr) => {
                            let value = self.expression(ctx, expr)?;
                            self.display(ctx, value)
                        }
                        Literal(text) => Ok(self.mir.string(ctx, text)),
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
            Expr::Object(_) | Expr::ObjectSpread { .. } | Expr::New { .. }
                if let Some(fields) = self.object_literal_pairs(expr) =>
            {
                self.record_literal(
                    ctx,
                    &fields.collect::<Vec<_>>(),
                    expected,
                    RecordKind::Object,
                )?
            }
            Expr::ObjectSpread { parts } => self.object_spread(ctx, parts, expected)?,
            Expr::ObjectRest {
                object,
                exclude_keys,
                computed_keys,
            } => self.object_rest(ctx, object, exclude_keys, computed_keys, expected)?,
            Expr::BigInt(text) => self.bigint_literal(ctx, text)?,
            Expr::BigIntCoerce(expr) => self.bigint_coerce(ctx, expr)?,
            Expr::BooleanCoerce(expr) => self.condition(ctx, expr)?,
            Expr::NumberCoerce(expr) => self.number_coerce(ctx, expr, Intrinsic::JsonNumberCall)?,
            Expr::StringCoerce(expr) => {
                let value = self.expression(ctx, expr)?;
                self.display_as(ctx, value, carriers::DisplayMode::StringCall)?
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
            Expr::SetFunctionPrototype { func, proto, .. } => {
                let target = self.dynamic_operand(ctx, func)?;
                let key = self.mir.string(ctx, "prototype");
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
                    perry_input::services::Runtime::Assign,
                    &[target, packed],
                )?
                .ok_or_else(|| internal!("missing runtime assign"))?
            }
            Expr::Number(value) => self.mir.number(ctx, *value),
            Expr::Integer(value) => self.mir.number(ctx, *value as f64),
            Expr::Bool(value) => self.mir.boolean(ctx, *value),
            Expr::String(text) => self.mir.string(ctx, text),
            Expr::ScopedTemp { id, value, body } => {
                let value = self.expression(ctx, value)?;
                let binding = self.initialized_local(ctx, value);
                let scope = self.bindings.scope();
                self.bindings.insert(*id, binding)?;
                let result = self.instance_operand(ctx, body, expected, demand);
                self.bindings.restore(scope);
                return result;
            }
            Expr::Void(operand) => {
                self.effect(ctx, operand)?;
                self.absent_literal(ctx, Absent::Undefined, expected)?
            }
            Expr::Sequence(parts) => {
                let Some((last, effects)) = parts.split_last() else {
                    return Ok(None);
                };
                for part in effects {
                    if let Some(value) = self.effect(ctx, part)? {
                        return Ok(Some(value));
                    }
                }
                return self.instance_operand(ctx, last, expected, demand);
            }
            Expr::Undefined | Expr::Closure { .. } if demand == Demand::Effect => return Ok(None),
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
                    None => self.mir.number(ctx, 0.0),
                };
                let status = self.mir.emit_value(ExitOp::new(ctx, code), ctx);
                self.propagate(ctx, status);
                self.mir.after_terminator(ctx);
                return Ok(None);
            }
            Expr::LocalGet(id) => self
                .load_local(ctx, *id)
                .map_err(|error| self.shapes.annotate_local(error, *id))?,
            Expr::Null => self.absent_literal(ctx, Absent::Null, expected)?,
            Expr::Undefined => self.absent_literal(ctx, Absent::Undefined, expected)?,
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

            expr if let Some((op, args)) = perry_input::builtin::numeric_call(expr) => {
                if matches!(args, Arguments::OneSpread(_)) {
                    let packed = self.pack_arguments(ctx, args)?;
                    return self.numeric_array(ctx, op, packed).map(Some);
                }
                let values = args
                    .map(|(arg, _)| self.expression(ctx, arg))
                    .collect::<Result<_>>()?;
                self.numeric_values(ctx, op, values)?
            }
            Expr::TextDecoderNew {
                label,
                fatal,
                ignore_bom,
            } => self.text_decoder(ctx, label, fatal, ignore_bom)?,
            Expr::StringFromCharCode(_) | Expr::StringFromCharCodeSpread(_) => {
                bail_unsupported!("fromCharCode uses UTF-16 code units; use fromCodePoint")
            }
            Expr::JsonParse(text)
            | Expr::JsonParseTyped { text, .. }
            | Expr::JsonParseWithReviver(text, _) => {
                if let Expr::JsonParseWithReviver(_, reviver) = expr {
                    ensure_unsupported!(
                        matches!(&**reviver, Expr::Null | Expr::Undefined),
                        "JSON revivers are not supported; parse into a typed shape and transform it in code"
                    );
                }
                let site = self.site(expr)?;
                let target = match site.resolution {
                    Some(SiteResolution::ResultType(schema))
                        if schema != crate::engine::types::Ty::DYNAMIC =>
                    {
                        let storage = site.object.unwrap_or(schema);
                        Some((
                            self.shapes.resolved_binding(schema)?.expected_type(ctx),
                            self.shapes.resolved_binding(storage)?.expected_type(ctx),
                        ))
                    }
                    _ => expected.map(|ty| (ty, ty)),
                };
                let parsed = self.parse_json_text(ctx, text, target)?;
                if let Some((_, storage)) = target
                    && matches!(expr, Expr::JsonParseTyped { .. })
                {
                    let decoded = self.fit(ctx, parsed, storage)?;
                    if expected != Some(storage) {
                        self.bigint_view(ctx, decoded)
                    } else {
                        decoded
                    }
                } else {
                    parsed
                }
            }
            Expr::JsonStringify(value) | Expr::JsonStringifyFull(value, ..) => {
                let value = self.stringify_operand(ctx, value)?;
                let [replacer, space] = hir_compat::stringify_options(expr);
                let replacer = replacer.map(|arg| self.expression(ctx, arg)).transpose()?;
                let space = space.map(|arg| self.expression(ctx, arg)).transpose()?;
                self.stringify(ctx, value, replacer, space)?
            }
            Expr::TypeOf(value) => {
                let value = self.expression(ctx, value)?;
                self.type_of(ctx, value)?
            }
            Expr::ErrorNew(message, _) => {
                let message = match message {
                    Some(message) => self.error_message(ctx, message)?,
                    None => self.no_error_message(ctx),
                };
                self.mir
                    .emit_value(ErrorNewOp::new(ctx, ErrorKind::Any, message), ctx)
            }
            Expr::TypeErrorNew(message, _)
            | Expr::RangeErrorNew(message, _)
            | Expr::ReferenceErrorNew(message, _)
            | Expr::SyntaxErrorNew(message, _) => {
                let kind = match expr {
                    Expr::TypeErrorNew(..) => ErrorKind::TypeError,
                    Expr::RangeErrorNew(..) => ErrorKind::RangeError,
                    Expr::ReferenceErrorNew(..) => ErrorKind::ReferenceError,
                    _ => ErrorKind::SyntaxError,
                };
                let message = self.error_message(ctx, message)?;
                self.mir
                    .emit_value(ErrorNewOp::new(ctx, kind, message), ctx)
            }
            // Literal causes keep their authored value through the shared cause conversion.
            Expr::ErrorNewWithCause { message, cause, .. } => {
                self.error_with_cause(ctx, ErrorKind::Any, message, cause)?
            }
            Expr::ErrorNewWithOptions {
                kind: error_kind,
                message,
                options,
                ..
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
                class_name, args, ..
            } if class_name == "AbortController" && self.shapes.is_builtin(expr) => {
                ensure_diag!(
                    args.is_empty(),
                    codes::TYPE_MISMATCH,
                    "new AbortController takes no arguments"
                );
                self.intrinsic(ctx, Intrinsic::AbortControllerNew, vec![])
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
            Expr::This => self.class_this(ctx)?,
            Expr::ThisProvenClass(class_name) => self
                .mir
                .boolean(ctx, self.is_proven_this_class(ctx, class_name)),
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
                            let key = self.mir.string(ctx, field_name);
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
                if let Some(id) = self.shapes.symbol(expr).and_then(|s| s.instance) =>
            {
                let class = &self.definitions.plan.bodies.classes[id];
                self.class_new(ctx, class, expr)
                    .map_err(|error| self.shapes.annotate_call(error, *byte_offset))?
            }
            Expr::New {
                class_name, args, ..
            } if class_name == "Array" && self.shapes.is_builtin(expr) => {
                self.array_constructor(ctx, args, expected)?
            }
            Expr::New { class_name, .. } => {
                bail_unsupported!("class {class_name} is not supported yet")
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
            _ => return Err(unsupported_expression(expr)),
        };
        Ok(Some(value))
    }

    /// Raises the integrity level of `value` to the one the node flag `level` records.
    pub(super) fn set_integrity(&mut self, ctx: &mut Context, value: Value, level: u32) {
        let level = self.mir.i32(ctx, u64::from(level));
        self.intrinsic_void(ctx, VoidIntrinsic::JsonSetIntegrity, vec![value, level]);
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
        let registered = self.mir.boolean(ctx, registered);
        Ok(self.intrinsic(
            ctx,
            Intrinsic::SymbolIntern,
            vec![registry, name, registered],
        ))
    }

    pub(super) fn well_known_symbol(&mut self, ctx: &mut Context, name: &str) -> Result<Value> {
        let text = self.mir.string(ctx, &format!("Symbol.{name}"));
        self.intern_symbol(ctx, text, false)
    }

    pub(super) fn bigint_literal(&mut self, ctx: &mut Context, digits: &str) -> Result<Value> {
        if let Ok(value) = digits.parse() {
            return Ok(self.bigint_constant(ctx, value));
        }
        let width = u32::try_from(digits.len() * 4)
            .map_err(|_| Diagnostic::unsupported("bigint literal too large"))?;
        let value = pliron::utils::apint::APInt::from_str(digits, width as usize, 10)
            .map_err(|_| Diagnostic::new(codes::PARSE_ERROR, "invalid bigint literal"))?;
        Ok(self.bigint_magnitude(ctx, width, value))
    }

    pub(super) fn bigint_constant(&mut self, ctx: &mut Context, value: u64) -> Value {
        use pliron::utils::apint::{APInt, bw};
        self.bigint_magnitude(ctx, u64::BITS, APInt::from_u64(value, bw(64)))
    }

    fn bigint_magnitude(
        &mut self,
        ctx: &mut Context,
        width: u32,
        value: pliron::utils::apint::APInt,
    ) -> Value {
        let ty = IntegerType::get(ctx, width, Signedness::Unsigned);
        let magnitude = IntegerAttr::new(ty, value);
        self.mir
            .emit_value(perry_mir::BigIntConstOp::new(ctx, magnitude), ctx)
    }

    /// Without a contextual type, the literal has no present payload.
    pub(super) fn absent_literal(
        &mut self,
        ctx: &mut Context,
        marker: Absent,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let ty = expected.unwrap_or_else(|| {
            let state = Absence::matching(marker, false);
            perry_mir::OptionalType::get_with(ctx, NeverType::get(ctx).into(), state).into()
        });
        match perry_mir::absence_holder(ctx, ty, marker) {
            Some(Holder::Marker) => {
                let op = perry_mir::new_absent(ctx, marker, ty);
                self.mir.append_operation(ctx, op);
                Ok(op.deref(ctx).get_result(0))
            }
            Some(Holder::Payload) => {
                let literal = match marker {
                    Absent::Null => Intrinsic::JsonNull,
                    Absent::Undefined | Absent::Omitted => Intrinsic::JsonUndefined,
                };
                let value = self.intrinsic(ctx, literal, vec![]);
                self.fit(ctx, value, ty)
            }
            None => bail_diag!(
                codes::TYPE_MISMATCH,
                "{} is not admitted by the declared type",
                marker.text()
            ),
        }
    }

    pub(super) fn assign_binding(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        value: &'s Expr,
    ) -> Result<Option<Value>> {
        if matches!(
            self.local_storage(id),
            Some(crate::engine::Storage::ErasedFunction { .. })
        ) {
            self.discard_function_operand(ctx, value)?;
            return Ok(None);
        }
        self.local_set(ctx, id, value, Store::Assign).map(Some)
    }

    /// `local = value`, fitted to the local's type.
    pub(super) fn local_set(
        &mut self,
        ctx: &mut Context,
        id: LocalId,
        value: &'s Expr,
        action: Store,
    ) -> Result<Value> {
        let local = self.local_binding(ctx, id)?;
        let writes = local.writes;
        let assigned = self.expression_with(ctx, value, Some(writes.expected_type(ctx)))?;
        if writes.carrier.deref(ctx).is::<JsonType>()
            && local.cell.is_none()
            && self
                .definitions
                .plan
                .instances
                .local(id)?
                .infers_assignments()
            && !perry_mir::JsonSchema::supports_boxing(ctx, assigned.get_type(ctx))
        {
            let name = self.shapes.local_name(id).unwrap_or("<unknown>");
            let kind = kind(ctx, assigned)?.label();
            bail_diag!(
                codes::UNSUPPORTED_TYPE,
                "local '{name}' cannot store {kind} together with its other assigned types"
            );
        }
        let Some(name) = local.cell.and_then(|layout| layout.guard) else {
            return self.assign_local(ctx, local, assigned);
        };
        match action {
            Store::Initialize => {
                let value = self.assign_local(ctx, local, assigned)?;
                self.initialize_cell(ctx, local)?;
                Ok(value)
            }
            Store::Assign => {
                let cell = self.mir.load(ctx, local.slot)?;
                self.check_initialized(ctx, name, cell)?;
                self.assign_local(ctx, local, assigned)
            }
        }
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
            |ctx, values| crate::lower::carriers::result_carrier(ctx, solved, &values),
        )
    }

    /// `await promise` in an async function.
    fn await_(&mut self, ctx: &mut Context, promise: &'s Expr) -> Result<Value> {
        ensure_unsupported!(self.is_async, "await is only valid in async functions");
        let promise = self.expression(ctx, promise)?;
        let promise = self.as_promise_value(ctx, promise)?;
        self.adopt(ctx, promise)
    }
}
