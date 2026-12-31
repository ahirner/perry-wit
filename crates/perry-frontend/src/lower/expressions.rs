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
    pub(super) fn expression(&mut self, expr: &'s Expr) -> Result<Value> {
        self.expression_with(expr, None)
    }

    /// Lower `expr`, using `expected` to type literals whose own type is not determined by their
    /// operands (such as empty arrays or object literals widened to a declared shape).
    pub(super) fn expression_with(
        &mut self,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        match self.instance_operand(expr, expected, Demand::Value)? {
            Some(value) => Ok(value),
            None if expected.is_some_and(|ty| ty.deref(self.ctx).is::<NeverType>()) => {
                Ok(self.never_value())
            }
            None => self.absent_literal(Absent::Undefined, expected),
        }
    }

    pub(super) fn source_operand(
        &mut self,
        expr: &'s Expr,
        expected: Option<TypeHandle>,
        demand: Demand,
    ) -> Result<Option<Value>> {
        if let Some((local, name, value)) = hir_compat::checked_local(expr) {
            let result = match value {
                Some(value) => self.instance_operand(value, expected, demand)?,
                None => None,
            };
            let binding = self.local_binding(local)?;
            if let Some(guard) = binding.cell.and_then(|cell| cell.guard) {
                let cell = self.mir.load(self.ctx, binding.slot)?;
                self.check_initialized(guard, cell)?;
            } else {
                let ready = self.mir.emit_value(
                    perry_mir::GlobalInitializedOp::new(self.ctx, binding.slot),
                    self.ctx,
                );
                let missing = self.not(ready);
                self.raise_if(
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
            let position = self.mir.load(self.ctx, pattern.position)?;
            let current = self.dynamic_step(pattern.input, position)?;
            let one = self.mir.number(self.ctx, 1.0);
            let next = self.mir.binary(self.ctx, BinaryKind::Add, current, one);
            self.mir.store(self.ctx, pattern.position, next);
            let end = self.mir.number(self.ctx, f64::INFINITY);
            return Ok(Some(self.mir.compare(
                self.ctx,
                CompareKind::Lt,
                current,
                end,
            )));
        }
        if let Some(record) = locals.expression(expr) {
            return match record {
                crate::engine::iteration::RecordExpr::Value(value) => {
                    self.expression_with(value, expected)
                }
                crate::engine::iteration::RecordExpr::Payload(payload, expr) => {
                    let value = self.expression(expr)?;
                    let ty = value.get_type(self.ctx);
                    let json = JsonType::get(self.ctx).into();
                    let input = if let Some(record) = shapes::iterable_record(self.ctx, ty) {
                        let source = self.defined(value)?;
                        let cursor = self.open_cursor(source, record)?;
                        Some(frame::DynamicInput::Cursor {
                            cursor,
                            output: self.mir.entry_slot(self.ctx, json),
                        })
                    } else if matches!(
                        Kind::of(self.ctx, present_type(self.ctx, ty)),
                        Some(Kind::Array)
                    ) || perry_mir::typed::<RecordType>(
                        self.ctx,
                        present_type(self.ctx, ty),
                    )
                    .is_some_and(|r| r.deref(self.ctx).kind() == RecordKind::Tuple)
                    {
                        self.defined(value)?;
                        None
                    } else {
                        let source = self.fit(value, json)?;
                        Some(self.dynamic_input(source)?)
                    };
                    if let Some(input) = input {
                        let zero = self.mir.number(self.ctx, 0.0);
                        let position = self.mir.entry_slot(self.ctx, zero.get_type(self.ctx));
                        self.mir.store(self.ctx, position, zero);
                        self.frame.patterns.push(frame::PatternIterator {
                            payload,
                            input,
                            position,
                        });
                    }
                    Ok(value)
                }
                crate::engine::iteration::RecordExpr::RequireObject(value) => {
                    let v = self.defined_operand(value)?;
                    if v.get_type(self.ctx).deref(self.ctx).is::<JsonType>() {
                        self.intrinsic_void(VoidIntrinsic::JsonRequireCoercible, vec![v]);
                    }
                    Ok(v)
                }
                crate::engine::iteration::RecordExpr::Length(source) => {
                    let source = self.expression(source)?;
                    // A value that never exists has no length to read.
                    if source.get_type(self.ctx).deref(self.ctx).is::<NeverType>() {
                        return Ok(Some(source));
                    }
                    let source = self.defined(source)?;
                    if let Some(record) =
                        perry_mir::typed::<RecordType>(self.ctx, source.get_type(self.ctx))
                        && record.deref(self.ctx).kind() == RecordKind::Tuple
                    {
                        let length = record.deref(self.ctx).fields().to_diag(self.ctx)?.len();
                        Ok(self.mir.number(self.ctx, length as f64))
                    } else {
                        Ok(self.mir.array_length(self.ctx, source))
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
                        let done = self.expression(done)?;
                        let done = self.truthy(done)?;
                        let close = self.mir.new_block(self.ctx, "pattern_close");
                        let after = self.mir.new_block(self.ctx, "pattern_close_done");
                        self.mir.emit(
                            CondBrOp::new(self.ctx, done, after, vec![], close, vec![]),
                            self.ctx,
                        );
                        self.mir.switch_to(close);
                        self.close_iterator(iterator, abrupt)?;
                        self.mir.jump(self.ctx, after);
                        self.mir.switch_to(after);
                    }
                    self.absent_literal(Absent::Undefined, expected)
                }
                crate::engine::iteration::RecordExpr::RestAppend(array, item) => {
                    let array = self.defined_operand(array)?;
                    self.append_slot(array, item)?;
                    Ok(array)
                }
            }
            .map(Some);
        }
        let value = match expr {
            Expr::ObjectKeys(obj) if matches!(**obj, Expr::ProcessEnv) => {
                self.intrinsic(Intrinsic::EnvKeys, vec![])
            }
            Expr::ForInKeys(obj) => {
                let view = self.dynamic_operand(obj)?;
                self.intrinsic(Intrinsic::JsonForInKeys, vec![view])
            }
            Expr::ObjectIs(a, b) => {
                let lhs = self.expression(a)?;
                let rhs = self.expression(b)?;
                self.same_value(lhs, rhs, crate::lower::carriers::Equality::SameValue)?
            }
            Expr::Delete(inner) => {
                self.discard_function_operand(inner)?;
                self.mir.boolean(self.ctx, true)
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
                            let value = self.expression(expr)?;
                            if Kind::of(self.ctx, value.get_type(self.ctx)) == Some(Kind::Number) {
                                op = predicate;
                                return Ok(value);
                            }
                            Ok(self.box_json(value)?)
                        }
                        Dynamic(Some(expr)) => self.dynamic_operand(expr),
                        Dynamic(None) => Ok(self.intrinsic(Intrinsic::JsonUndefined, vec![])),
                        Length(expr) => self.number_or(expr, 0.0),
                        CoerceNumber(expr) => self.number_coerce(expr, Intrinsic::JsonToNumber),
                        Required(expr, kind, label) => self.typed_operand(expr, kind, label),
                        Display(expr) => {
                            let value = self.expression(expr)?;
                            self.display(value)
                        }
                        Literal(text) => Ok(self.mir.string(self.ctx, text)),
                        ErrorMessage(expr) => self.optional_error_message(expr),
                    })
                    .collect::<Result<_>>()?;
                if let Expr::New { args, .. } = expr {
                    for extra in args.iter().skip(values.len()) {
                        self.effect(extra)?;
                    }
                }
                self.guest_intrinsic(op, values)?
            }
            Expr::PrivateGuard { .. }
            | Expr::PrivateBrandCheck { .. }
            | Expr::RegisterClassCaptures { .. }
            | Expr::RefreshClassExprCaptures { .. }
            | Expr::ClassCaptureValue { .. }
            | Expr::ClassEnvGet { .. }
            | Expr::ClassEnvSet { .. } => match self.class_expression(expr)? {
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
                let value = self.expression_with(value, expected)?;
                self.set_integrity(value, level);
                value
            }
            Expr::Object(_) | Expr::ObjectSpread { .. } | Expr::New { .. }
                if let Some(fields) = self.object_literal_pairs(expr) =>
            {
                self.record_literal(&fields.collect::<Vec<_>>(), expected, RecordKind::Object)?
            }
            Expr::ObjectSpread { parts } => self.object_spread(parts, expected)?,
            Expr::ObjectRest {
                object,
                exclude_keys,
                computed_keys,
            } => self.object_rest(object, exclude_keys, computed_keys, expected)?,
            Expr::BigInt(text) => self.bigint_literal(text)?,
            Expr::BigIntCoerce(expr) => self.bigint_coerce(expr)?,
            Expr::BooleanCoerce(expr) => self.condition(expr)?,
            Expr::NumberCoerce(expr) => self.number_coerce(expr, Intrinsic::JsonNumberCall)?,
            Expr::StringCoerce(expr) => {
                let value = self.expression(expr)?;
                self.display_as(value, carriers::DisplayMode::StringCall)?
            }
            Expr::TemplateStringCoerce(expr) => {
                let value = self.expression(expr)?;
                self.display(value)?
            }
            Expr::SymbolFor(key) => {
                let name = self.dynamic_operand(key)?;
                self.intern_symbol(name, true)?
            }
            Expr::WellKnownSymbol(name) => self.well_known_symbol(name)?,
            Expr::SetFunctionPrototype { func, proto, .. } => {
                let target = self.dynamic_operand(func)?;
                let key = self.mir.string(self.ctx, "prototype");
                let value = self.dynamic_operand(proto)?;
                self.define_member(target, key, value, None, 0);
                value
            }
            Expr::ObjectAssign { target, sources } => {
                let target = self.dynamic_operand(target)?;
                let sources = self.dynamic_arguments(sources)?;
                let packed = self.packed_values(&sources)?;
                self.runtime_call(perry_input::services::Runtime::Assign, &[target, packed])?
                    .ok_or_else(|| internal!("missing runtime assign"))?
            }
            Expr::Number(value) => self.mir.number(self.ctx, *value),
            Expr::Integer(value) => self.mir.number(self.ctx, *value as f64),
            Expr::Bool(value) => self.mir.boolean(self.ctx, *value),
            Expr::String(text) => self.mir.string(self.ctx, text),
            Expr::ScopedTemp { id, value, body } => {
                let value = self.expression(value)?;
                let binding = self.initialized_local(value);
                let scope = self.bindings.scope();
                self.bindings.insert(*id, binding)?;
                let result = self.instance_operand(body, expected, demand);
                self.bindings.restore(scope);
                return result;
            }
            Expr::Void(operand) => {
                self.effect(operand)?;
                self.absent_literal(Absent::Undefined, expected)?
            }
            Expr::Sequence(parts) => {
                let Some((last, effects)) = parts.split_last() else {
                    return Ok(None);
                };
                for part in effects {
                    if let Some(value) = self.effect(part)? {
                        return Ok(Some(value));
                    }
                }
                return self.instance_operand(last, expected, demand);
            }
            Expr::Undefined | Expr::Closure { .. } if demand == Demand::Effect => return Ok(None),
            Expr::Call {
                callee,
                args,
                byte_offset,
                ..
            } => {
                return self
                    .call(callee, args, *byte_offset)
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
                        let code = self.expression(code)?;
                        self.checked_number(code, "process.exit takes a number")?
                    }
                    None => self.mir.number(self.ctx, 0.0),
                };
                let status = self.mir.emit_value(ExitOp::new(self.ctx, code), self.ctx);
                self.propagate(status);
                self.mir.after_terminator(self.ctx);
                return Ok(None);
            }
            Expr::LocalGet(id) => self
                .load_local(*id)
                .map_err(|error| self.shapes.annotate_local(error, *id))?,
            Expr::Null => self.absent_literal(Absent::Null, expected)?,
            Expr::Undefined => self.absent_literal(Absent::Undefined, expected)?,
            Expr::LocalSet(id, value) => {
                return self
                    .assign_binding(*id, value)
                    .map_err(|error| self.shapes.annotate_local(error, *id));
            }
            Expr::Update { id, op, prefix } => {
                let op = match op {
                    UpdateOp::Increment => BinaryOp::Add,
                    UpdateOp::Decrement => BinaryOp::Sub,
                };
                self.update(*id, &op, *prefix)
                    .map_err(|error| self.shapes.annotate_local(error, *id))?
            }
            Expr::Binary {
                op, left, right, ..
            } => self.binary_expression(
                op,
                [left, right],
                [None; 2],
                crate::engine::types::Ty::NUMBER,
            )?,
            Expr::Compare {
                op, left, right, ..
            } => self.comparison(op, [left, right], [None; 2])?,
            Expr::Logical {
                op, left, right, ..
            } => self.logical(op, left, right, expected)?,
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => self.conditional(condition, then_expr, else_expr, expected)?,
            Expr::Unary { op, operand } => self.unary(op, operand, [None; 2])?,

            expr if let Some((op, args)) = perry_input::builtin::numeric_call(expr) => {
                if matches!(args, Arguments::OneSpread(_)) {
                    let packed = self.pack_arguments(args)?;
                    return self.numeric_array(op, packed).map(Some);
                }
                let values = args
                    .map(|(arg, _)| self.expression(arg))
                    .collect::<Result<_>>()?;
                self.numeric_values(op, values)?
            }
            Expr::TextDecoderNew {
                label,
                fatal,
                ignore_bom,
            } => self.text_decoder(label, fatal, ignore_bom)?,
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
                            self.shapes
                                .resolved_binding(schema)?
                                .expected_type(self.ctx),
                            self.shapes
                                .resolved_binding(storage)?
                                .expected_type(self.ctx),
                        ))
                    }
                    _ => expected.map(|ty| (ty, ty)),
                };
                let parsed = self.parse_json_text(text, target)?;
                if let Some((_, storage)) = target
                    && matches!(expr, Expr::JsonParseTyped { .. })
                {
                    let decoded = self.fit(parsed, storage)?;
                    if expected != Some(storage) {
                        self.bigint_view(decoded)
                    } else {
                        decoded
                    }
                } else {
                    parsed
                }
            }
            Expr::JsonStringify(value) | Expr::JsonStringifyFull(value, ..) => {
                let value = self.stringify_operand(value)?;
                let [replacer, space] = hir_compat::stringify_options(expr);
                let replacer = replacer.map(|arg| self.expression(arg)).transpose()?;
                let space = space.map(|arg| self.expression(arg)).transpose()?;
                self.stringify(value, replacer, space)?
            }
            Expr::TypeOf(value) => {
                let value = self.expression(value)?;
                self.type_of(value)?
            }
            Expr::ErrorNew(message, _) => {
                let message = match message {
                    Some(message) => self.error_message(message)?,
                    None => self.no_error_message(),
                };
                self.mir
                    .emit_value(ErrorNewOp::new(self.ctx, ErrorKind::Any, message), self.ctx)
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
                let message = self.error_message(message)?;
                self.mir
                    .emit_value(ErrorNewOp::new(self.ctx, kind, message), self.ctx)
            }
            // Literal causes keep their authored value through the shared cause conversion.
            Expr::ErrorNewWithCause { message, cause, .. } => {
                self.error_with_cause(ErrorKind::Any, message, cause)?
            }
            Expr::ErrorNewWithOptions {
                kind: error_kind,
                message,
                options,
                ..
            } => self.error_with_options(*error_kind, message, options)?,
            Expr::InstanceOf {
                expr: value,
                ty,
                ty_expr,
                ..
            } => {
                let (class, binding) = hir_compat::instance_class(ty, ty_expr.as_deref());
                self.instance_of(value, class, binding)?
            }
            Expr::Await(promise, _) => self.await_(promise)?,
            Expr::New {
                class_name, args, ..
            } if class_name == "AbortController" && self.shapes.is_builtin(expr) => {
                ensure_diag!(
                    args.is_empty(),
                    codes::TYPE_MISMATCH,
                    "new AbortController takes no arguments"
                );
                self.intrinsic(Intrinsic::AbortControllerNew, vec![])
            }
            Expr::NativeMethodCall { args, .. } if hir_compat::is_writable_to_web(expr) => {
                self.writable_to_web(args)?
            }
            Expr::NativeMethodCall {
                object: Some(_),
                method,
                ..
            } => {
                bail_unsupported!("{method} is not supported on this receiver");
            }
            Expr::This => self.class_this()?,
            Expr::ThisProvenClass(class_name) => self
                .mir
                .boolean(self.ctx, self.is_proven_this_class(class_name)),
            Expr::StaticFieldGet { field_name, .. } | Expr::StaticFieldSet { field_name, .. } => {
                match self.static_field(expr) {
                    Some(StaticField::Class(class, definition)) => {
                        let constructor = self.class_object(class)?;
                        let assigned = match expr {
                            Expr::StaticFieldSet { value, .. } => {
                                Some(self.dynamic_operand(value)?)
                            }
                            _ => None,
                        };
                        if let (Some(field), Some(value)) = (definition, assigned) {
                            self.define_field(
                                class,
                                constructor,
                                hir_compat::FieldKey::of(field),
                                value,
                            )?;
                            value
                        } else {
                            let key = self.mir.string(self.ctx, field_name);
                            let read = self.dynamic_property(constructor, key, assigned)?;
                            assigned.unwrap_or(read)
                        }
                    }
                    Some(StaticField::Local(id)) => {
                        if let Expr::StaticFieldSet { value, .. } = expr {
                            return self.assign_binding(id, value);
                        }
                        self.load_local(id)?
                    }
                    None => {
                        let id = self
                            .shapes
                            .symbol(expr)
                            .and_then(|s| s.class_id())
                            .ok_or_else(|| internal!("missing class for computed field"))?;
                        let env = self.shared_class_environment(id.0)?;
                        self.class_slot(env, field_name, expr)?
                    }
                }
            }
            Expr::New { byte_offset, .. }
                if let Some(id) = self.shapes.symbol(expr).and_then(|s| s.instance) =>
            {
                let class = &self.definitions.plan.bodies.classes[id];
                self.class_new(class, expr)
                    .map_err(|error| self.shapes.annotate_call(error, *byte_offset))?
            }
            Expr::New {
                class_name, args, ..
            } if class_name == "Array" && self.shapes.is_builtin(expr) => {
                self.array_constructor(args, expected)?
            }
            Expr::New { class_name, .. } => {
                bail_unsupported!("class {class_name} is not supported yet")
            }
            // `[a, b]` where a tuple is expected: its record `{ _0: a, _1: b }`.
            Expr::Array(items, _)
                if expected.is_some_and(|ty| {
                    perry_mir::typed::<RecordType>(self.ctx, present_type(self.ctx, ty))
                        .is_some_and(|record| record.deref(self.ctx).kind() == RecordKind::Tuple)
                }) =>
            {
                let names: Vec<String> = (0..items.len()).map(|i| format!("_{i}")).collect();
                let fields: Vec<(&str, &'s Expr)> =
                    names.iter().map(String::as_str).zip(items).collect();
                self.record_literal(&fields, expected, RecordKind::Tuple)?
            }
            Expr::Array(items, _) => self.array_literal(items, expected)?,
            Expr::ArraySpread(items) => self.array_spread(items, expected)?,
            _ => return Err(unsupported_expression(expr)),
        };
        Ok(Some(value))
    }

    /// Raises the integrity level of `value` to the one the node flag `level` records.
    pub(super) fn set_integrity(&mut self, value: Value, level: u32) {
        let level = self.mir.i32(self.ctx, u64::from(level));
        self.intrinsic_void(VoidIntrinsic::JsonSetIntegrity, vec![value, level]);
    }

    fn intern_symbol(&mut self, name: Value, registered: bool) -> Result<Value> {
        let table = if registered {
            "registered_symbols"
        } else {
            "well_known_symbols"
        };
        let registry = self.cached_json(table.into(), |b| {
            Ok(b.intrinsic(Intrinsic::JsonObject, vec![]))
        })?;
        let registered = self.mir.boolean(self.ctx, registered);
        Ok(self.intrinsic(Intrinsic::SymbolIntern, vec![registry, name, registered]))
    }

    pub(super) fn well_known_symbol(&mut self, name: &str) -> Result<Value> {
        let text = self.mir.string(self.ctx, &format!("Symbol.{name}"));
        self.intern_symbol(text, false)
    }

    pub(super) fn bigint_literal(&mut self, digits: &str) -> Result<Value> {
        if let Ok(value) = digits.parse() {
            return Ok(self.bigint_constant(value));
        }
        let width = u32::try_from(digits.len() * 4)
            .map_err(|_| Diagnostic::unsupported("bigint literal too large"))?;
        let value = pliron::utils::apint::APInt::from_str(digits, width as usize, 10)
            .map_err(|_| Diagnostic::new(codes::PARSE_ERROR, "invalid bigint literal"))?;
        Ok(self.bigint_magnitude(width, value))
    }

    pub(super) fn bigint_constant(&mut self, value: u64) -> Value {
        use pliron::utils::apint::{APInt, bw};
        self.bigint_magnitude(u64::BITS, APInt::from_u64(value, bw(64)))
    }

    fn bigint_magnitude(&mut self, width: u32, value: pliron::utils::apint::APInt) -> Value {
        let ty = IntegerType::get(self.ctx, width, Signedness::Unsigned);
        let magnitude = IntegerAttr::new(ty, value);
        self.mir
            .emit_value(perry_mir::BigIntConstOp::new(self.ctx, magnitude), self.ctx)
    }

    /// Without a contextual type, the literal has no present payload.
    pub(super) fn absent_literal(
        &mut self,
        marker: Absent,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let ty = expected.unwrap_or_else(|| {
            let state = Absence::matching(marker, false);
            perry_mir::OptionalType::get_with(self.ctx, NeverType::get(self.ctx).into(), state)
                .into()
        });
        match perry_mir::absence_holder(self.ctx, ty, marker) {
            Some(Holder::Marker) => {
                let op = perry_mir::new_absent(self.ctx, marker, ty);
                self.mir.append_operation(self.ctx, op);
                Ok(op.deref(self.ctx).get_result(0))
            }
            Some(Holder::Payload) => {
                let literal = match marker {
                    Absent::Null => Intrinsic::JsonNull,
                    Absent::Undefined | Absent::Omitted => Intrinsic::JsonUndefined,
                };
                let value = self.intrinsic(literal, vec![]);
                self.fit(value, ty)
            }
            None => bail_diag!(
                codes::TYPE_MISMATCH,
                "{} is not admitted by the declared type",
                marker.text()
            ),
        }
    }

    pub(super) fn assign_binding(&mut self, id: LocalId, value: &'s Expr) -> Result<Option<Value>> {
        if matches!(
            self.local_storage(id),
            Some(crate::engine::Storage::ErasedFunction { .. })
        ) {
            self.discard_function_operand(value)?;
            return Ok(None);
        }
        self.local_set(id, value, Store::Assign).map(Some)
    }

    /// `local = value`, fitted to the local's type.
    pub(super) fn local_set(
        &mut self,
        id: LocalId,
        value: &'s Expr,
        action: Store,
    ) -> Result<Value> {
        let local = self.local_binding(id)?;
        let writes = local.writes;
        let assigned = self.expression_with(value, Some(writes.expected_type(self.ctx)))?;
        if writes.carrier.deref(self.ctx).is::<JsonType>()
            && local.cell.is_none()
            && self
                .definitions
                .plan
                .instances
                .local(id)?
                .infers_assignments()
            && !perry_mir::JsonSchema::supports_boxing(self.ctx, assigned.get_type(self.ctx))
        {
            let name = self.shapes.local_name(id).unwrap_or("<unknown>");
            let kind = kind(self.ctx, assigned)?.label();
            bail_diag!(
                codes::UNSUPPORTED_TYPE,
                "local '{name}' cannot store {kind} together with its other assigned types"
            );
        }
        let Some(name) = local.cell.and_then(|layout| layout.guard) else {
            return self.assign_local(local, assigned);
        };
        match action {
            Store::Initialize => {
                let value = self.assign_local(local, assigned)?;
                self.initialize_cell(local)?;
                Ok(value)
            }
            Store::Assign => {
                let cell = self.mir.load(self.ctx, local.slot)?;
                self.check_initialized(name, cell)?;
                self.assign_local(local, assigned)
            }
        }
    }

    /// `++local`, `local--` and their relatives.
    pub(super) fn update(&mut self, id: LocalId, op: &BinaryOp, prefix: bool) -> Result<Value> {
        let local = self.local_binding(id)?;
        let old = self.load_local(id)?;
        let (old, new) = self.numeric_update(old, op)?;
        self.assign_local(local, new)?;
        Ok(if prefix { new } else { old })
    }

    pub(super) fn branch_operand(&mut self, expr: &'s Expr, solved: TypeHandle) -> Result<Value> {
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
        self.expression_with(expr, context.then_some(solved))
    }

    pub(super) fn conditional(
        &mut self,
        condition: &'s Expr,
        then_expr: &'s Expr,
        else_expr: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let solved = expected
            .ok_or_else(|| Diagnostic::internal("emitter omitted the conditional result type"))?;
        let test = self.condition(condition)?;
        self.choose_with(
            test,
            |b| b.branch_operand(then_expr, solved),
            |b| b.branch_operand(else_expr, solved),
            |ctx, values| crate::lower::carriers::result_carrier(ctx, solved, &values),
        )
    }

    /// `await promise` in an async function.
    fn await_(&mut self, promise: &'s Expr) -> Result<Value> {
        ensure_unsupported!(self.is_async, "await is only valid in async functions");
        let promise = self.expression(promise)?;
        let promise = self.as_promise_value(promise)?;
        self.adopt(promise)
    }
}
