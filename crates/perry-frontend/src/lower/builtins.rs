//! Built-in globals and methods of primitive values: `Math`, `JSON`, errors, strings,
//! bytes, text coding and `console`.
use super::*;
use crate::engine::builtins::GeneratorRequest;
use crate::engine::types::GeneratorKind;
use perry_input::builtin::{BoxedBuiltin, Builtin};

impl<'s> FunctionBuilder<'s, '_> {
    /// Construct an Error with a supported scalar or reference cause.
    pub(super) fn error_with_cause(
        &mut self,
        kind: ErrorKind,
        message: &'s Expr,
        cause: &'s Expr,
    ) -> Result<Value> {
        let message = self.error_message(message)?;
        let error = self
            .mir
            .emit_value(ErrorNewOp::new(self.ctx, kind, message), self.ctx);
        let cause = self.expression(cause)?;
        self.intrinsic_void(VoidIntrinsic::ExceptionSetCause, vec![error, cause]);
        Ok(error)
    }

    /// `new Error(message, options)` and its subclasses, by HIR error-kind code.
    pub(super) fn error_with_options(
        &mut self,
        error_kind: u32,
        message: &'s Expr,
        options: &'s Expr,
    ) -> Result<Value> {
        let error_class = hir_compat::error_class(error_kind)?;
        let message = self.error_message(message)?;
        let options = self.dynamic_operand(options)?;
        let error = self
            .mir
            .emit_value(ErrorNewOp::new(self.ctx, error_class, message), self.ctx);
        self.intrinsic_void(VoidIntrinsic::ExceptionCauseFrom, vec![error, options]);
        Ok(error)
    }

    /// `value instanceof Error` or a supported Error subclass or user-defined class, which
    /// `binding` reads.
    pub(super) fn instance_of(
        &mut self,
        value: &'s Expr,
        ty: &str,
        binding: Option<&'s Expr>,
    ) -> Result<Value> {
        let value = self.expression(value)?;
        // A class that a value holds, such as one that a block or a call makes each time it
        // runs: the value's prototype chain holds its `prototype`.
        if let Some(binding) = binding {
            let value = self.box_json(value)?;
            let class = self.dynamic_operand(binding)?;
            return self
                .runtime_call(
                    perry_input::services::Runtime::OrdinaryInstanceOf,
                    &[value, class],
                )?
                .ok_or_else(|| internal!("missing instanceof runtime"));
        }
        self.test_present(value, |b, v| b.instance_of_class(v, ty))
    }

    fn instance_of_class(&mut self, value: Value, ty: &str) -> Result<Value> {
        let symbol = self
            .shapes
            .decls
            .symbol(crate::shapes::TypeName::new(self.ctx, ty.to_owned()));
        // A caught value holds what was thrown, such as an instance of a subclass of `Error`,
        // which its dynamic value shows.
        let dynamic = value.get_type(self.ctx).deref(self.ctx).is::<JsonType>()
            || Kind::of(self.ctx, value.get_type(self.ctx)) == Some(Kind::Exception);
        if dynamic && let Some(id) = symbol.and_then(|s| s.reflective) {
            let class = &self.definitions.plan.bodies.classes[id];
            let value = self.box_json(value)?;
            let class = self.class_object(class)?;
            let prototype = self.json_get(class, "prototype");
            return Ok(self.intrinsic(Intrinsic::JsonHasPrototype, vec![value, prototype]));
        }
        if let Some(id) = symbol.and_then(|s| s.class_id()) {
            let matches = self
                .shapes
                .class_of_type(self.ctx, value.get_type(self.ctx))
                .and_then(|class| crate::source::ClassId::of(class.declaration))
                == Some(id);
            return Ok(self.mir.boolean(self.ctx, matches));
        }
        let statuses = perry_mir::error_statuses(ty.as_bytes());
        if !perry_mir::BuiltinHome::exposed(ty) && ty != "SharedArrayBuffer" && statuses.is_none() {
            bail_unsupported!("instanceof {ty} is not supported yet");
        }
        if let Some(statuses) = statuses
            && !self.definitions.plan.initializes_builtins()
        {
            let test = match kind(self.ctx, value)? {
                Kind::Exception => Intrinsic::ExceptionIs,
                Kind::Json => Intrinsic::JsonExceptionIs,
                _ => return Ok(self.mir.boolean(self.ctx, false)),
            };
            let bits = self.mir.i32(self.ctx, statuses.into());
            return Ok(self.intrinsic(test, vec![value, bits]));
        }
        let value = self.box_json(value)?;
        let name = self.mir.string(self.ctx, ty);
        Ok(self.intrinsic(Intrinsic::JsonInstanceOf, vec![value, name]))
    }

    /// `BigInt(value)` of a number or bigint.
    pub(super) fn bigint_coerce(&mut self, expr: &'s Expr) -> Result<Value> {
        let value = self.defined_operand(expr)?;
        Ok(match kind(self.ctx, value)? {
            Kind::BigInt => value,
            Kind::Number => self.intrinsic(Intrinsic::BigIntFromNumber, vec![value]),
            _ => self.intrinsic(Intrinsic::JsonToBigInt, vec![value]),
        })
    }

    /// `Number(value)` with `conversion` `JsonNumberCall`, or ToNumber, which `isNaN` and
    /// `isFinite` take, with `JsonToNumber`: ToNumber throws for a BigInt that `Number` converts.
    pub(super) fn number_coerce(&mut self, expr: &'s Expr, conversion: Intrinsic) -> Result<Value> {
        let value = self.expression(expr)?;
        self.convert_number(value, conversion)
    }

    pub(super) fn convert_number(&mut self, value: Value, conversion: Intrinsic) -> Result<Value> {
        let number = FP64Type::get(self.ctx).into();
        if optional_value(self.ctx, value.get_type(self.ctx)) == Some(number) {
            return Ok(self
                .mir
                .emit_value(ToNumberOp::new(self.ctx, value), self.ctx));
        }
        self.map_present(
            value,
            number,
            |b, state| Ok(b.mir.number(b.ctx, state.number())),
            |b, value| match Kind::of(b.ctx, value.get_type(b.ctx)) {
                Some(Kind::Number) => Ok(value),
                Some(Kind::Boolean) => b.choose(
                    number,
                    value,
                    |b| Ok(b.mir.number(b.ctx, 1.0)),
                    |b| Ok(b.mir.number(b.ctx, 0.0)),
                ),
                Some(Kind::String) => Ok(b.intrinsic(Intrinsic::StringToNumber, vec![value])),
                Some(Kind::BigInt) if conversion == Intrinsic::JsonNumberCall => {
                    Ok(b.intrinsic(Intrinsic::BigIntToNumber, vec![value]))
                }
                _ => {
                    let json = b.box_json(value)?;
                    b.guest_intrinsic(conversion, vec![json])
                }
            },
        )
    }

    pub(super) fn raise_error(&mut self, kind: ErrorKind, msg: &str) -> Value {
        let message = self.mir.string(self.ctx, msg);
        let error = self
            .mir
            .emit_value(ErrorNewOp::new(self.ctx, kind, message), self.ctx);
        self.raise_reason(error);
        self.never_value()
    }

    /// `new TextDecoder(label?, { fatal?, ignoreBOM? })`, UTF-8 only.
    pub(super) fn text_decoder(
        &mut self,
        label: &'s Expr,
        fatal: &'s Expr,
        ignore_bom: &'s Expr,
    ) -> Result<Value> {
        let label = if matches!(label, Expr::Undefined) {
            None
        } else {
            Some(self.string_operand(label)?)
        };
        let fatal = match fatal {
            Expr::Undefined => self.mir.boolean(self.ctx, false),
            fatal => self.condition(fatal)?,
        };
        let ignore_bom = match ignore_bom {
            Expr::Undefined => self.mir.boolean(self.ctx, false),
            ignore_bom => self.condition(ignore_bom)?,
        };
        if let Some(label) = label {
            self.intrinsic_void(VoidIntrinsic::DecoderValidateLabel, vec![label]);
        }
        Ok(self.intrinsic(Intrinsic::DecoderNew, vec![fatal, ignore_bom]))
    }

    /// `console.log(a, b, …)`: the arguments' strings joined by spaces.
    pub(super) fn console_line(&mut self, args: &'s [Expr]) -> Result<Value> {
        let mut line: Option<Value> = None;
        for arg in args {
            let value = self.expression(arg)?;
            let text = self.display_as(value, crate::lower::carriers::DisplayMode::Console)?;
            line = Some(match line {
                None => text,
                Some(line) => {
                    let space = self.mir.string(self.ctx, " ");
                    let spaced = self
                        .mir
                        .emit_value(ConcatOp::new(self.ctx, line, space), self.ctx);
                    self.mir
                        .emit_value(ConcatOp::new(self.ctx, spaced, text), self.ctx)
                }
            });
        }
        Ok(match line {
            Some(line) => line,
            None => self.mir.string(self.ctx, ""),
        })
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    /// All argument expressions precede ToNumber, which can run guest code.
    pub(super) fn numeric_values(&mut self, op: Intrinsic, mut args: Vec<Value>) -> Result<Value> {
        for (index, arg) in args.iter_mut().enumerate() {
            *arg = if index == 0
                && op.kind().operand_type(self.ctx, index) == Some(StringType::get(self.ctx).into())
            {
                self.display(*arg)?
            } else {
                self.convert_number(*arg, Intrinsic::JsonToNumber)?
            };
        }
        if op == Intrinsic::ParseInt && args.len() == 1 {
            args.push(self.mir.number(self.ctx, 0.0));
        }
        Ok(match op {
            Intrinsic::MathMin | Intrinsic::MathMax => {
                let initial = self.extremum_identity(op);
                args.into_iter().fold(initial, |previous, item| {
                    self.intrinsic(op, vec![previous, item])
                })
            }
            Intrinsic::MathHypot => {
                let array = self.mir.emit_value(
                    ArrayNewOp::new(self.ctx, FP64Type::get(self.ctx).into(), args),
                    self.ctx,
                );
                self.intrinsic(op, vec![array])
            }
            _ => self.intrinsic(op, args),
        })
    }

    fn extremum_identity(&mut self, op: Intrinsic) -> Value {
        self.mir.number(
            self.ctx,
            if op == Intrinsic::MathMax {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            },
        )
    }

    pub(super) fn numeric_array(&mut self, op: Intrinsic, array: Value) -> Result<Value> {
        match op {
            Intrinsic::MathMin | Intrinsic::MathMax => {
                let initial = self.extremum_identity(op);
                let slot = self.mir.entry_slot(self.ctx, initial.get_type(self.ctx));
                self.mir.store(self.ctx, slot, initial);
                let zero = self.mir.number(self.ctx, 0.0);
                let len = self.mir.array_length(self.ctx, array);
                self.index_loop("extremum", zero, len, |b, i, _, _| {
                    let item = b.element_at(array, i)?;
                    let value = b.convert_number(item, Intrinsic::JsonToNumber)?;
                    let previous = b.mir.load(b.ctx, slot)?;
                    let next = b.intrinsic(op, vec![previous, value]);
                    b.mir.store(b.ctx, slot, next);
                    Ok(())
                })?;
                self.mir.load(self.ctx, slot)
            }
            Intrinsic::MathHypot => {
                let input = self.iterable_input(array, None)?;
                let numbers = self.collect_items(input, |b, item, _, _| {
                    b.convert_number(item, Intrinsic::JsonToNumber)
                        .map(super::control_flow::ArrayOutput::Item)
                })?;
                Ok(self.intrinsic(op, vec![numbers]))
            }
            _ => {
                let args = (0..op.kind().arity())
                    .map(|i| self.packed_argument(array, i))
                    .collect::<Result<_>>()?;
                self.numeric_values(op, args)
            }
        }
    }

    pub(super) fn resume_generator(
        &mut self,
        kind: GeneratorKind,
        mode: GeneratorRequest,
        receiver: Value,
        first: Value,
    ) -> Result<Value> {
        let mode = self.mir.number(self.ctx, f64::from(mode as i32));
        if kind == GeneratorKind::Sync {
            let Some(signature) = self.definitions.solved.generator_resume() else {
                return Ok(self.raise_non_callable());
            };
            let index = self.intrinsic(Intrinsic::JsonGeneratorIndex, vec![receiver]);
            return self.call_resume(signature, receiver, index, mode, first);
        }
        let frame = self.intrinsic(Intrinsic::JsonGeneratorFrame, vec![receiver]);
        let missing = self.absence_match(frame, Absence::Undefined)?;
        let valid = self.mir.enter_case(self.ctx, missing);
        let message = self.mir.string(
            self.ctx,
            "AsyncGenerator method called on incompatible receiver",
        );
        let error = self.mir.emit_value(
            ErrorNewOp::new(self.ctx, ErrorKind::TypeError, message),
            self.ctx,
        );
        let rejected = self.mir.emit_value(
            PromiseRejectedOp::new(self.ctx, error, JsonType::get(self.ctx).into()),
            self.ctx,
        );
        let value = self.box_json(rejected)?;
        self.mir
            .emit(ReturnOp::new(self.ctx, vec![value]), self.ctx);
        self.mir.switch_to(valid);
        let args = self.packed_values(&[mode, first])?;
        self.dispatch_packed(frame, args, Invocation::Call(None))
    }

    pub(super) fn boxed_builtin(
        &mut self,
        row: &Builtin,
        receiver: Value,
        packed: Value,
    ) -> Result<Value> {
        Ok(match row.action {
            BoxedBuiltin::Numeric(op) => return self.numeric_array(op, packed),
            BoxedBuiltin::Throws(message) => {
                self.raise_error(ErrorKind::TypeError, message);
                self.intrinsic(Intrinsic::JsonUndefined, vec![])
            }
            BoxedBuiltin::Data(_) => bail_internal!("a built-in data property is no function"),
            BoxedBuiltin::Script(name) => bail_internal!("`{name}` of builtins.ts is a guest arm"),
            BoxedBuiltin::StringIterator => {
                let receiver = self.defined(receiver)?;
                let text = self.display(receiver)?;
                let text = self.box_json(text)?;
                let subkind = self
                    .mir
                    .i32(self.ctx, u64::from(perry_mir::iteration::STRING_ITERATOR));
                self.intrinsic(Intrinsic::JsonIterNew, vec![text, subkind])
            }
            BoxedBuiltin::Resume(kind, mode) => {
                let first = self.packed_argument(packed, 0)?;
                self.resume_generator(kind, mode, receiver, first)?
            }
            BoxedBuiltin::SetIntegrity(level) => {
                let first = self.packed_argument(packed, 0)?;
                self.set_integrity(first, level);
                first
            }
        })
    }
}
