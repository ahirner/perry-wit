//! Binding call arguments to a callee's parameters: fixed and rest parameters, spread tuples
//! and spread arrays.
use super::*;
use perry_input::services::Runtime;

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
        expr: &'s Expr,
        element: Option<TypeHandle>,
    ) -> Result<Operand<'s>> {
        let source = self.spread_operand(expr, element)?;
        let source = self.defined(source)?;
        if let Some(record) = perry_mir::typed::<RecordType>(self.ctx, source.get_type(self.ctx))
            && record.deref(self.ctx).kind() == RecordKind::Tuple
        {
            return Ok(Operand::Tuple(
                source,
                record.deref(self.ctx).fields().to_diag(self.ctx)?.len(),
            ));
        }
        Ok(Operand::Items(self.spread_items(source, element)?))
    }

    pub(super) fn argument_object(&mut self, packed: Value) -> Result<Value> {
        self.runtime_call(Runtime::ArgumentObject, &[packed])?
            .ok_or_else(|| internal!("missing arguments object"))
    }

    pub(super) fn bind_arguments(
        &mut self,
        signature: &'s Signature<'s>,
        reserved: usize,
        implicit: impl Iterator<Item = (usize, Value)>,
        args: impl IntoIterator<Item = (&'s Expr, bool)>,
        mut forwarded: Option<Forwarded>,
    ) -> Result<Vec<Value>> {
        let signature::CallParameters {
            fixed,
            rest,
            arguments,
            class_environment,
        } = signature.parameters();
        let argc = matches!(arguments, Some(ArgumentsUse::Count(_)));
        let record = matches!(arguments, Some(ArgumentsUse::Object(_))).then(|| {
            self.mir.emit_value(
                ArrayNewOp::new(self.ctx, JsonType::get(self.ctx).into(), vec![]),
                self.ctx,
            )
        });
        let rest = rest
            .map(|p| {
                Self::rest_element_type(self.ctx, p.binding.carrier).map(|element| (p, element))
            })
            .transpose()?;
        let mut values = Vec::with_capacity(signature.params.len());
        let mut fixed = fixed.iter().skip(reserved).peekable();
        let mut rest_values = Vec::new();
        let mut known_count = 0usize;
        let mut variable_count = None;
        let mut implicit = implicit.fuse();
        while let Some(&param) = fixed.peek()
            && !matches!(param.origin, signature::Parameter::Source(_))
            && let Some((_, value)) = implicit.next()
        {
            values.push(self.fit(value, param.binding.carrier)?);
            fixed.next();
        }
        let callee_name = self
            .shapes
            .locations
            .display_function_name(signature.name.as_ref());
        let start = reserved + values.len();
        let mut argument_index = start;
        let mut rest_array = None;
        let mut args = Arguments::expand(args).peekable();
        loop {
            let hint = rest
                .map(|(_, element)| element)
                .or_else(|| fixed.peek().map(|param| param.binding.carrier));
            let operand = if let Some((position, value)) = implicit.next() {
                argument_index = position;
                Operand::Value(value)
            } else if let Some((expr, spread)) = args.next() {
                if spread {
                    self.call_spread_input(expr, hint)?
                } else {
                    Operand::Expr(expr)
                }
            } else if let Some(tail) = forwarded.take() {
                known_count = tail.fixed;
                argument_index = start + tail.fixed;
                let Some(source) = tail.spread else {
                    break;
                };
                Operand::Items(self.spread_items(source, hint)?)
            } else {
                break;
            };
            let count = match operand {
                Operand::Expr(_) | Operand::Value(_) => 1,
                Operand::Tuple(_, count) => count,
                Operand::Items(source) => {
                    let source = if fixed.len() > 0 && args.peek().is_some() {
                        let element = rest
                            .map(|(_, element)| element)
                            .unwrap_or_else(|| JsonType::get(self.ctx).into());
                        let packed = self
                            .mir
                            .emit_value(ArrayNewOp::new(self.ctx, element, vec![]), self.ctx);
                        let head = self.array_of(source, element)?;
                        self.mir.emit(
                            perry_mir::ArrayExtendOp::new(self.ctx, packed, head),
                            self.ctx,
                        );
                        for arg in args.by_ref() {
                            self.array_argument(element, arg)?.append_to(
                                &mut self.mir,
                                self.ctx,
                                packed,
                            );
                        }
                        packed
                    } else {
                        source
                    };
                    // Each fixed parameter takes the element at its position or
                    // `undefined`, and a rest parameter the elements after them.
                    for param in fixed.by_ref() {
                        if let Some(function) = self.static_function(param.binding.carrier) {
                            values.push(function);
                            continue;
                        }
                        let offset = param
                            .position
                            .checked_sub(argument_index)
                            .ok_or_else(|| internal!("a parameter before its argument"))?;
                        let index = self.mir.number(self.ctx, offset as f64);
                        let read = ArrayGetOp::new(self.ctx, source, index).to_diag(self.ctx)?;
                        let item = self.mir.emit_value(read, self.ctx);
                        values.push(self.fit(item, param.binding.carrier).map_err(|error| {
                            error.with_note(format!(
                                "in argument {} of '{callee_name}'",
                                param.position + 1
                            ))
                        })?);
                    }
                    if let Some((rest, element)) = rest {
                        let array = *rest_array.get_or_insert_with(|| {
                            self.mir.emit_value(
                                ArrayNewOp::new(
                                    self.ctx,
                                    element,
                                    std::mem::take(&mut rest_values),
                                ),
                                self.ctx,
                            )
                        });
                        // The elements the fixed parameters took.
                        let skipped = rest.position.saturating_sub(argument_index);
                        let tail = if skipped == 0 {
                            source
                        } else {
                            let len = self.mir.array_length(self.ctx, source);
                            let start = self.mir.number(self.ctx, skipped as f64);
                            let start = self.intrinsic(Intrinsic::MathMin, vec![start, len]);
                            self.slice_between(source, start, len, Some(element))?
                        };
                        let tail = self.array_of(tail, element)?;
                        self.mir.emit(
                            perry_mir::ArrayExtendOp::new(self.ctx, array, tail),
                            self.ctx,
                        );
                    }
                    if let Some(array) = record {
                        let items = self.array_of(source, JsonType::get(self.ctx).into())?;
                        self.mir.emit(
                            perry_mir::ArrayExtendOp::new(self.ctx, array, items),
                            self.ctx,
                        );
                    }
                    if argc {
                        let len = self.mir.array_length(self.ctx, source);
                        variable_count = Some(match variable_count {
                            Some(prior) => self.mir.binary(self.ctx, BinaryKind::Add, prior, len),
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
                // A dispatcher does not receive static functions.
                while let Some(param) = fixed.next_if(|param| param.position < index) {
                    values.push(self.missing_argument(param)?);
                }
                let param = fixed.peek().copied();
                if record.is_none()
                    && param
                        .or(rest.map(|(p, _)| p))
                        .is_none_or(|next| index < next.position)
                {
                    if let Operand::Expr(expr) = operand {
                        self.discard_function_operand(expr)?;
                    }
                    continue;
                }
                let hint = param.map_or(rest.map(|(_, element)| element), |p| {
                    let ty = p.binding.carrier;
                    let unused = ty.deref(self.ctx).is::<NeverType>()
                        || record.is_some() && StaticFunctionType::is(self.ctx, ty);
                    (!unused).then_some(ty)
                });
                let value = match operand {
                    Operand::Tuple(source, _) => self.record_field(source, &format!("_{field}"))?,
                    Operand::Expr(expr) => self.expression_with(expr, hint)?,
                    Operand::Value(value) => value,
                    Operand::Items(_) => bail_internal!("spread elements bound one by one"),
                };
                if let Some(array) = record {
                    let item = self.box_json(value)?;
                    self.mir
                        .emit(ArrayPushOp::new(self.ctx, array, item), self.ctx);
                }
                let note = |error: Diagnostic| {
                    error.with_note(format!("in argument {} of '{callee_name}'", index + 1))
                };
                if let Some(param) = fixed.next() {
                    values.push(self.fit(value, param.binding.carrier).map_err(note)?);
                } else if let Some((_, element)) = rest {
                    let value = self.fit(value, element).map_err(note)?;
                    match rest_array {
                        Some(array) => {
                            self.mir
                                .emit(ArrayPushOp::new(self.ctx, array, value), self.ctx);
                        }
                        None => rest_values.push(value),
                    }
                }
            }
        }
        for param in fixed {
            let position = param.position + 1;
            values.push(self.missing_argument(param).map_err(|error| {
                error.with_note(format!("in argument {position} of '{callee_name}'"))
            })?);
        }
        if let Some((rest, element)) = rest {
            let array = rest_array.unwrap_or_else(|| {
                self.mir
                    .emit_value(ArrayNewOp::new(self.ctx, element, rest_values), self.ctx)
            });
            values.push(self.fit(array, rest.binding.carrier)?);
        }
        if argc {
            let fixed = self.mir.number(self.ctx, known_count as f64);
            values.push(match variable_count {
                Some(extra) => self.mir.binary(self.ctx, BinaryKind::Add, fixed, extra),
                None => fixed,
            });
        }
        if let Some(packed) = record {
            values.push(self.argument_object(packed)?);
        }
        if let Some(id) = class_environment {
            values.push(self.shared_class_environment(id.0)?);
        }
        Ok(values)
    }

    pub(super) fn rest_element_type(ctx: &Context, carrier: TypeHandle) -> Result<TypeHandle> {
        let carrier = present_type(ctx, carrier);
        if carrier.deref(ctx).is::<JsonType>() {
            return Ok(carrier);
        }
        let array = TypedHandle::<ArrayType>::from_handle(carrier, ctx).map_err(|_| {
            Diagnostic::new(
                codes::TYPE_MISMATCH,
                "rest parameter must have an array type",
            )
        })?;
        Ok(array.deref(ctx).element())
    }

    fn missing_argument(&mut self, param: &signature::ParamSig<'s>) -> Result<Value> {
        let carrier = param.binding.carrier;
        if let Some(function) = self.static_function(carrier) {
            return Ok(function);
        }
        if admits_undefined(self.ctx, carrier) || carrier.deref(self.ctx).is::<JsonType>() {
            return self.absent_literal(Absent::Undefined, Some(carrier));
        }
        bail_diag!(codes::TYPE_MISMATCH, "missing required argument")
    }
}
