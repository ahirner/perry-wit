//! Binding call arguments to a callee's parameters: fixed and rest parameters, spread tuples
//! and spread arrays.
use super::*;

/// The arguments after the implicit values: a source argument, possibly spread, or the elements
/// of an array as the arguments from a position on.
enum Supplied<'s> {
    Source(&'s Expr, bool),
    Items(usize, Value),
}

/// An argument after the implicit values.
#[derive(Clone, Copy)]
pub(super) enum Operand<'s> {
    Expr(&'s Expr),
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

    pub(super) fn bind_arguments(
        &mut self,
        ctx: &mut Context,
        signature: &'s Signature<'s>,
        reserved: usize,
        implicit: impl Iterator<Item = Value>,
        args: impl IntoIterator<Item = (&'s Expr, bool)>,
        items: Option<(usize, Value)>,
    ) -> Result<Vec<Value>> {
        let program::CallParameters {
            fixed,
            rest,
            argc,
            class_environment,
        } = signature.parameters();
        let rest_element = rest
            .map(|p| Self::rest_element_type(ctx, p.binding.carrier))
            .transpose()?;
        let mut values = Vec::with_capacity(signature.params.len());
        let mut fixed = fixed.iter().skip(reserved).peekable();
        let mut rest_values = Vec::new();
        let mut known_count = 0usize;
        let mut variable_count = None;
        for value in implicit {
            if fixed
                .peek()
                .is_none_or(|param| matches!(param.origin, program::Parameter::Source(..)))
            {
                known_count += 1;
            }
            if let Some(param) = fixed.next() {
                values.push(self.fixed_value(ctx, param, value)?);
            } else if let Some(element) = rest_element {
                rest_values.push(self.fit(ctx, value, element)?);
            }
        }
        let callee_name = self
            .shapes
            .locations
            .display_function_name(signature.name.as_ref());
        let mut argument_index = reserved + values.len();
        let mut rest_array = None;
        // The source arguments, then the elements of `items` as arguments from its position on.
        let mut args = args
            .into_iter()
            .flat_map(|(expr, spread)| match (expr, spread) {
                (Expr::Array(items, _), true) => Arguments::Plain(items),
                (_, true) => Arguments::OneSpread(expr),
                (_, false) => Arguments::Plain(std::slice::from_ref(expr)),
            })
            .map(|(expr, spread)| Supplied::Source(expr, spread))
            .chain(items.map(|(position, source)| Supplied::Items(position, source)))
            .peekable();
        while let Some(argument) = args.next() {
            let hint = rest_element.or_else(|| fixed.peek().map(|param| param.binding.carrier));
            let operand = match argument {
                Supplied::Source(expr, true) => self.call_spread_input(ctx, expr, hint)?,
                Supplied::Source(expr, false) => Operand::Expr(expr),
                Supplied::Items(position, source) => {
                    argument_index = position;
                    Operand::Items(self.spread_items(ctx, source, hint)?)
                }
            };
            let count = match operand {
                Operand::Expr(_) => 1,
                Operand::Tuple(_, count) => count,
                Operand::Items(source) => {
                    let source = if fixed.len() > 0 && args.peek().is_some() {
                        let element = rest_element.unwrap_or_else(|| JsonType::get(ctx).into());
                        let packed = self.emit_value(ArrayNewOp::new(ctx, element, vec![]), ctx);
                        let head = self.array_of(ctx, source, element)?;
                        self.emit(perry_mir::ArrayExtendOp::new(ctx, packed, head), ctx);
                        for arg in args.by_ref() {
                            match arg {
                                Supplied::Source(expr, spread) => self
                                    .array_argument(ctx, element, (expr, spread))?
                                    .append_to(self, ctx, packed),
                                Supplied::Items(_, items) => {
                                    let items = self.spread_items(ctx, items, Some(element))?;
                                    self.emit(
                                        perry_mir::ArrayExtendOp::new(ctx, packed, items),
                                        ctx,
                                    );
                                }
                            }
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
                if param.or(rest).is_none_or(|next| index < next.position) {
                    if let Operand::Expr(expr) = operand {
                        self.discard_function_operand(ctx, expr)?;
                    }
                    continue;
                }
                let hint =
                    param.map_or(rest_element, |p| (!p.is_never).then_some(p.binding.carrier));
                let value = match operand {
                    Operand::Tuple(source, _) => {
                        self.record_field(ctx, source, &format!("_{field}"))?
                    }
                    Operand::Expr(expr) => self.expression_with(ctx, expr, hint)?,
                    Operand::Items(_) => bail_internal!("spread elements bound one by one"),
                };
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
        if let Some((owner, default)) = param.default() {
            let saved = std::mem::replace(&mut self.frame.owner, BodyOwner::Function(owner));
            let value = self.expression_with(ctx, default, Some(carrier));
            self.frame.owner = saved;
            return self.fit(ctx, value?, carrier);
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
        if param.is_never && value.get_type(ctx) != carrier {
            return Ok(self.emit_value(UndefinedOp::with_type(ctx, carrier), ctx));
        }
        self.fit(ctx, value, carrier)
    }
}
