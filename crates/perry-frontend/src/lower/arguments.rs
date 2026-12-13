//! Binding call arguments to a callee's parameters: fixed and rest parameters, spread tuples
//! and spread arrays.
use super::*;
use crate::engine::solve::Runtime;

/// A dispatcher passes only live operands. An erased argument still has
/// a source position and contributes to `arguments.length`.
#[derive(Clone, Copy)]
pub(super) struct Forwarded {
    pub(super) fixed: usize,
    pub(super) spread: Option<Value>,
}

/// An argument after the implicit values.
#[derive(Clone, Copy)]
pub(super) enum Operand<'s> {
    Expr(&'s Expr),
    Value(Value),
    /// A spread tuple: each field is one argument.
    Tuple(Value, usize),
    /// A spread array: each element is one argument.
    Items(Value),
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn call_spread_input(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        element: Option<TypeHandle>,
    ) -> Result<Operand<'s>> {
        let source = self.spread_operand(ctx, expr, element)?;
        let source = self.defined(ctx, source)?;
        if let Some(record) = perry_mir::typed::<RecordType>(ctx, source.get_type(ctx))
            && record.deref(ctx).kind() == RecordKind::Tuple
        {
            return Ok(Operand::Tuple(
                source,
                record.deref(ctx).fields().to_diag(ctx)?.len(),
            ));
        }
        Ok(Operand::Items(self.spread_items(ctx, source, element)?))
    }

    pub(super) fn argument_object(&mut self, ctx: &mut Context, packed: Value) -> Result<Value> {
        self.runtime_call(ctx, Runtime::ArgumentObject, &[packed])?
            .ok_or_else(|| internal!("missing arguments object"))
    }

    pub(super) fn bind_arguments(
        &mut self,
        ctx: &mut Context,
        signature: &'s Signature<'s>,
        reserved: usize,
        implicit: impl Iterator<Item = (usize, Value)>,
        args: impl IntoIterator<Item = (&'s Expr, bool)>,
        mut forwarded: Option<Forwarded>,
    ) -> Result<Vec<Value>> {
        let program::CallParameters {
            fixed,
            rest,
            arguments,
            class_environment,
        } = signature.parameters();
        let argc = matches!(arguments, Some(ArgumentsUse::Count(_)));
        let record = matches!(arguments, Some(ArgumentsUse::Object(_)))
            .then(|| self.emit_value(ArrayNewOp::new(ctx, JsonType::get(ctx).into(), vec![]), ctx));
        let rest_element = rest
            .map(|p| Self::rest_element_type(ctx, p.binding.carrier))
            .transpose()?;
        let mut values = Vec::with_capacity(signature.params.len());
        let mut fixed = fixed.iter().skip(reserved).peekable();
        let mut rest_values = Vec::new();
        let mut known_count = 0usize;
        let mut variable_count = None;
        let mut implicit = implicit.fuse();
        while let Some(&param) = fixed.peek()
            && !matches!(param.origin, program::Parameter::Source(_))
            && let Some((_, value)) = implicit.next()
        {
            values.push(self.fixed_value(ctx, param, value)?);
            fixed.next();
        }
        let callee_name = self
            .shapes
            .locations
            .display_function_name(signature.name.as_ref());
        let start = reserved + values.len();
        let mut argument_index = start;
        let mut rest_array = None;
        let mut args = args
            .into_iter()
            .flat_map(|(expr, spread)| match (expr, spread) {
                (Expr::Array(items, _), true) => Arguments::Plain(items),
                (_, true) => Arguments::OneSpread(expr),
                (_, false) => Arguments::Plain(std::slice::from_ref(expr)),
            })
            .peekable();
        loop {
            let hint = rest_element.or_else(|| fixed.peek().map(|param| param.binding.carrier));
            let operand = if let Some((position, value)) = implicit.next() {
                argument_index = position;
                Operand::Value(value)
            } else if let Some((expr, spread)) = args.next() {
                if spread {
                    self.call_spread_input(ctx, expr, hint)?
                } else {
                    Operand::Expr(expr)
                }
            } else if let Some(tail) = forwarded.take() {
                known_count = tail.fixed;
                argument_index = start + tail.fixed;
                let Some(source) = tail.spread else {
                    break;
                };
                Operand::Items(self.spread_items(ctx, source, hint)?)
            } else {
                break;
            };
            let count = match operand {
                Operand::Expr(_) | Operand::Value(_) => 1,
                Operand::Tuple(_, count) => count,
                Operand::Items(source) => {
                    let source = if fixed.len() > 0 && args.peek().is_some() {
                        let element = rest_element.unwrap_or_else(|| JsonType::get(ctx).into());
                        let packed = self.emit_value(ArrayNewOp::new(ctx, element, vec![]), ctx);
                        let head = self.array_of(ctx, source, element)?;
                        self.emit(perry_mir::ArrayExtendOp::new(ctx, packed, head), ctx);
                        for arg in args.by_ref() {
                            self.array_argument(ctx, element, arg)?
                                .append_to(self, ctx, packed);
                        }
                        packed
                    } else {
                        source
                    };
                    // Each fixed parameter takes the element at its position or
                    // `undefined`, and a rest parameter the elements after them.
                    for param in fixed.by_ref() {
                        let offset = param
                            .position
                            .checked_sub(argument_index)
                            .ok_or_else(|| internal!("a parameter before its argument"))?;
                        let index = self.number(ctx, offset as f64);
                        let read = ArrayGetOp::new(ctx, source, index).to_diag(ctx)?;
                        let item = self.emit_value(read, ctx);
                        values.push(self.fixed_value(ctx, param, item).map_err(|error| {
                            error.with_note(format!(
                                "in argument {} of '{callee_name}'",
                                param.position + 1
                            ))
                        })?);
                    }
                    if let (Some(element), Some(rest)) = (rest_element, rest) {
                        let array = *rest_array.get_or_insert_with(|| {
                            self.emit_value(
                                ArrayNewOp::new(ctx, element, std::mem::take(&mut rest_values)),
                                ctx,
                            )
                        });
                        // The elements the fixed parameters took.
                        let skipped = rest.position.saturating_sub(argument_index);
                        let tail = if skipped == 0 {
                            source
                        } else {
                            let len = self.array_length(ctx, source);
                            let start = self.number(ctx, skipped as f64);
                            let start = self.intrinsic(ctx, Intrinsic::MathMin, vec![start, len]);
                            self.slice_between(ctx, source, start, len, Some(element))?
                        };
                        let tail = self.array_of(ctx, tail, element)?;
                        self.emit(perry_mir::ArrayExtendOp::new(ctx, array, tail), ctx);
                    }
                    if let Some(array) = record {
                        let items = self.array_of(ctx, source, JsonType::get(ctx).into())?;
                        self.emit(perry_mir::ArrayExtendOp::new(ctx, array, items), ctx);
                    }
                    if argc {
                        let len = self.array_length(ctx, source);
                        variable_count = Some(match variable_count {
                            Some(prior) => self.binary(ctx, BinaryKind::Add, prior, len),
                            None => len,
                        });
                    }
                    argument_index += 1;
                    continue;
                }
            };
            known_count += count;
            for field in 0..count {
                let index = argument_index;
                argument_index += 1;
                let param = fixed.peek().copied();
                if record.is_none() && param.or(rest).is_none_or(|next| index < next.position) {
                    if let Operand::Expr(expr) = operand {
                        self.discard_function_operand(ctx, expr)?;
                    }
                    continue;
                }
                let hint = param.map_or(rest_element, |p| {
                    (p.input != program::Input::Never).then_some(p.binding.carrier)
                });
                let value = match operand {
                    Operand::Tuple(source, _) => {
                        self.record_field(ctx, source, &format!("_{field}"))?
                    }
                    Operand::Expr(expr) => self.expression_with(ctx, expr, hint)?,
                    Operand::Value(value) => value,
                    Operand::Items(_) => bail_internal!("spread elements bound one by one"),
                };
                if let Some(array) = record {
                    let item = self.box_json(ctx, value)?;
                    self.emit(ArrayPushOp::new(ctx, array, item), ctx);
                }
                let note = |error: Diagnostic| {
                    error.with_note(format!("in argument {} of '{callee_name}'", index + 1))
                };
                if let Some(param) = fixed.next() {
                    values.push(self.fixed_value(ctx, param, value).map_err(note)?);
                } else if let Some(element) = rest_element {
                    let value = self.fit(ctx, value, element).map_err(note)?;
                    match rest_array {
                        Some(array) => {
                            self.emit(ArrayPushOp::new(ctx, array, value), ctx);
                        }
                        None => rest_values.push(value),
                    }
                }
            }
        }
        for param in fixed {
            let position = param.position + 1;
            values.push(self.missing_argument(ctx, param).map_err(|error| {
                error.with_note(format!("in argument {position} of '{callee_name}'"))
            })?);
        }
        if let Some(element) = rest_element {
            values.push(rest_array.unwrap_or_else(|| {
                self.emit_value(ArrayNewOp::new(ctx, element, rest_values), ctx)
            }));
        }
        if argc {
            let fixed = self.number(ctx, known_count as f64);
            values.push(match variable_count {
                Some(extra) => self.binary(ctx, BinaryKind::Add, fixed, extra),
                None => fixed,
            });
        }
        if let Some(packed) = record {
            values.push(self.argument_object(ctx, packed)?);
        }
        if let Some(id) = class_environment {
            values.push(self.shared_class_environment(ctx, id.0)?);
        }
        Ok(values)
    }

    pub(super) fn rest_element_type(ctx: &Context, carrier: TypeHandle) -> Result<TypeHandle> {
        let array = TypedHandle::<ArrayType>::from_handle(carrier, ctx).map_err(|_| {
            Diagnostic::new(
                codes::TYPE_MISMATCH,
                "rest parameter must have an array type",
            )
        })?;
        Ok(array.deref(ctx).element())
    }

    fn missing_argument(
        &mut self,
        ctx: &mut Context,
        param: &program::ParamSig<'s>,
    ) -> Result<Value> {
        let carrier = param.binding.carrier;
        if admits_undefined(ctx, carrier) {
            return Ok(self.emit_value(UndefinedOp::with_type(ctx, carrier), ctx));
        }
        if carrier.deref(ctx).is::<JsonType>() {
            return self.absent_literal(ctx, false, Some(carrier));
        }
        bail_diag!(codes::TYPE_MISMATCH, "missing required argument")
    }

    pub(super) fn fixed_value(
        &mut self,
        ctx: &mut Context,
        param: &program::ParamSig<'_>,
        value: Value,
    ) -> Result<Value> {
        let carrier = param.binding.carrier;
        if value.get_type(ctx) == carrier {
            return Ok(value);
        }
        match param.input {
            program::Input::Never => Ok(self.emit_value(UndefinedOp::with_type(ctx, carrier), ctx)),
            program::Input::Absent(states) => self.convert_absence(ctx, value, states, carrier),
            _ => self.fit(ctx, value, carrier),
        }
    }
}
