//! Built-in globals and methods of primitive values: `Math`, `JSON`, errors, strings,
//! bytes, text coding and `console`.
use super::*;
use crate::engine::boundary::{BoxedBuiltin, Builtin};

impl<'s> FunctionBuilder<'s, '_> {
    /// Construct an Error with a supported scalar or reference cause.
    pub(super) fn error_with_cause(
        &mut self,
        ctx: &mut Context,
        kind: ErrorKind,
        message: &'s Expr,
        cause: &'s Expr,
    ) -> Result<Value> {
        let message = self.error_message(ctx, message)?;
        let error = self.emit_value(ErrorNewOp::new(ctx, kind, message), ctx);
        let cause = self.expression(ctx, cause)?;
        self.intrinsic_void(ctx, Intrinsic::ExceptionSetCause, vec![error, cause]);
        Ok(error)
    }

    /// `new Error(message, options)` and its subclasses, by HIR error-kind code.
    pub(super) fn error_with_options(
        &mut self,
        ctx: &mut Context,
        error_kind: u32,
        message: &'s Expr,
        options: &'s Expr,
    ) -> Result<Value> {
        let error_class = hir_compat::error_class(error_kind)?;
        let message = self.error_message(ctx, message)?;
        let options = self.expression(ctx, options)?;
        let error = self.emit_value(ErrorNewOp::new(ctx, error_class, message), ctx);
        // An options object that may lack `cause`, or hold it as `undefined`, gives the error a
        // cause only when it has the property.
        match kind(ctx, options)? {
            Kind::Record => {
                let field = perry_mir::typed::<RecordType>(ctx, options.get_type(ctx))
                    .and_then(|record| record.deref(ctx).field("cause").map(|(_, ty)| ty));
                match field {
                    Some(ty) if !perry_mir::admits_undefined(ctx, ty) => {
                        let cause = FieldGetOp::new(ctx, options, "cause".into()).to_diag(ctx)?;
                        let cause = self.emit_value(cause, ctx);
                        self.intrinsic_void(ctx, Intrinsic::ExceptionSetCause, vec![error, cause]);
                    }
                    Some(_) => self.intrinsic_void(
                        ctx,
                        Intrinsic::ExceptionCauseFrom,
                        vec![error, options],
                    ),
                    None => {}
                }
            }
            Kind::Json => {
                self.intrinsic_void(ctx, Intrinsic::ExceptionCauseFrom, vec![error, options])
            }
            _ => {}
        }
        Ok(error)
    }

    /// `value instanceof Error` or a supported Error subclass or user-defined class, which
    /// `binding` reads.
    pub(super) fn instance_of(
        &mut self,
        ctx: &mut Context,
        value: &'s Expr,
        ty: &str,
        binding: Option<&'s Expr>,
    ) -> Result<Value> {
        let value = self.expression(ctx, value)?;
        // A class that a value holds, such as one that a block or a call makes each time it
        // runs: the value's prototype chain holds its `prototype`.
        if let Some(binding) = binding {
            let value = self.box_json(ctx, value)?;
            let class = self.dynamic_operand(ctx, binding)?;
            return self
                .runtime_call(
                    ctx,
                    crate::engine::solve::Runtime::OrdinaryInstanceOf,
                    &[value, class],
                )?
                .ok_or_else(|| internal!("missing instanceof runtime"));
        }
        let boolean = IntegerType::get(ctx, 1, Signedness::Signless).into();
        let absent = |b: &mut Self, ctx: &mut Context| Ok(b.boolean(ctx, false));
        self.map_present(ctx, value, boolean, absent, absent, |b, ctx, v| {
            b.instance_of_class(ctx, v, ty)
        })
    }

    fn instance_of_class(&mut self, ctx: &mut Context, value: Value, ty: &str) -> Result<Value> {
        let symbol = self
            .shapes
            .decls
            .symbol(crate::shapes::TypeName::new(ctx, ty.to_owned()));
        // A caught value holds what was thrown, such as an instance of a subclass of `Error`,
        // which its dynamic value shows.
        let dynamic = value.get_type(ctx).deref(ctx).is::<JsonType>()
            || Kind::of(ctx, value.get_type(ctx)) == Some(Kind::Exception);
        if dynamic && let Some(class) = symbol.and_then(|s| s.reflective) {
            let value = self.box_json(ctx, value)?;
            let class = self.class_object(ctx, class)?;
            let prototype = self.json_get(ctx, class, "prototype");
            return Ok(self.intrinsic(ctx, Intrinsic::JsonHasPrototype, vec![value, prototype]));
        }
        if let Some(id) = symbol.and_then(|s| s.class_id()) {
            let matches = self
                .shapes
                .class_of_type(ctx, value.get_type(ctx))
                .and_then(crate::shapes::ClassShape::class_id)
                == Some(id);
            return Ok(self.boolean(ctx, matches));
        }
        let statuses = perry_mir::error_statuses(ty.as_bytes());
        if !perry_mir::BuiltinHome::exposed(ty) && ty != "SharedArrayBuffer" && statuses.is_none() {
            bail_unsupported!("instanceof {ty} is not supported yet");
        }
        if let Some(statuses) = statuses
            && !self.shapes.specialization.initializes_builtins()
        {
            let test = match kind(ctx, value)? {
                Kind::Exception => Intrinsic::ExceptionIs,
                Kind::Json => Intrinsic::JsonExceptionIs,
                _ => return Ok(self.boolean(ctx, false)),
            };
            let bits = self.i32(ctx, statuses.into());
            return Ok(self.intrinsic(ctx, test, vec![value, bits]));
        }
        let value = self.box_json(ctx, value)?;
        let name = self.string(ctx, ty);
        Ok(self.intrinsic(ctx, Intrinsic::JsonInstanceOf, vec![value, name]))
    }

    /// `BigInt(value)` of a number or bigint.
    pub(super) fn bigint_coerce(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let value = self.defined_operand(ctx, expr)?;
        Ok(match kind(ctx, value)? {
            Kind::BigInt => value,
            Kind::Number => self.intrinsic(ctx, Intrinsic::BigIntFromNumber, vec![value]),
            _ => self.intrinsic(ctx, Intrinsic::JsonToBigInt, vec![value]),
        })
    }

    /// `Number(value)` with `conversion` `JsonNumberCall`, or ToNumber, which `isNaN` and
    /// `isFinite` take, with `JsonToNumber`: ToNumber throws for a BigInt that `Number` converts.
    pub(super) fn number_coerce(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        conversion: Intrinsic,
    ) -> Result<Value> {
        let value = self.expression(ctx, expr)?;
        self.convert_number(ctx, value, conversion)
    }

    pub(super) fn convert_number(
        &mut self,
        ctx: &mut Context,
        value: Value,
        conversion: Intrinsic,
    ) -> Result<Value> {
        let number = FP64Type::get(ctx).into();
        if optional_value(ctx, value.get_type(ctx)) == Some(number) {
            return Ok(self.emit_value(ToNumberOp::new(ctx, value), ctx));
        }
        self.map_present(
            ctx,
            value,
            number,
            |b, ctx| Ok(b.number(ctx, f64::NAN)),
            |b, ctx| Ok(b.number(ctx, 0.0)),
            |b, ctx, value| match Kind::of(ctx, value.get_type(ctx)) {
                Some(Kind::Number) => Ok(value),
                Some(Kind::Boolean) => b.choose(
                    ctx,
                    number,
                    value,
                    |b, ctx| Ok(b.number(ctx, 1.0)),
                    |b, ctx| Ok(b.number(ctx, 0.0)),
                ),
                Some(Kind::String) => Ok(b.intrinsic(ctx, Intrinsic::StringToNumber, vec![value])),
                Some(Kind::BigInt) if conversion == Intrinsic::JsonNumberCall => {
                    Ok(b.intrinsic(ctx, Intrinsic::BigIntToNumber, vec![value]))
                }
                _ => {
                    let json = b.box_json(ctx, value)?;
                    b.guest_intrinsic(ctx, conversion, vec![json])
                }
            },
        )
    }

    pub(super) fn data_view(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Value> {
        let Some((buffer, rest)) = args.split_first() else {
            bail_diag!(codes::TYPE_MISMATCH, "DataView requires an ArrayBuffer");
        };
        let buffer = self.typed_operand(ctx, buffer, Kind::ByteBuffer, "an ArrayBuffer")?;
        let offset = self.number_or(ctx, rest.first(), 0.0)?;
        let number = FP64Type::get(ctx).into();
        let optional = perry_mir::OptionalType::get(ctx, number).into();
        let length = match rest.get(1) {
            Some(expr) => self.coerced_operand(ctx, expr, optional)?,
            None => self.emit_value(UndefinedOp::with_type(ctx, optional), ctx),
        };
        for extra in rest.iter().skip(2) {
            self.effect(ctx, extra)?;
        }
        Ok(self.intrinsic(ctx, Intrinsic::DataViewNew, vec![buffer, offset, length]))
    }

    pub(super) fn raise_error(&mut self, ctx: &mut Context, kind: ErrorKind, msg: &str) -> Value {
        let message = self.string(ctx, msg);
        let error = self.emit_value(ErrorNewOp::new(ctx, kind, message), ctx);
        self.raise_reason(ctx, error);
        self.never_value(ctx)
    }

    /// `new TextDecoder(label?, { fatal?, ignoreBOM? })`, UTF-8 only.
    pub(super) fn text_decoder(
        &mut self,
        ctx: &mut Context,
        label: &'s Expr,
        fatal: &'s Expr,
        ignore_bom: &'s Expr,
    ) -> Result<Value> {
        let label = if matches!(label, Expr::Undefined) {
            None
        } else {
            Some(self.string_operand(ctx, label)?)
        };
        let fatal = match fatal {
            Expr::Undefined => self.boolean(ctx, false),
            fatal => self.condition(ctx, fatal)?,
        };
        let ignore_bom = match ignore_bom {
            Expr::Undefined => self.boolean(ctx, false),
            ignore_bom => self.condition(ctx, ignore_bom)?,
        };
        if let Some(label) = label {
            self.intrinsic_void(ctx, Intrinsic::DecoderValidateLabel, vec![label]);
        }
        Ok(self.intrinsic(ctx, Intrinsic::DecoderNew, vec![fatal, ignore_bom]))
    }

    /// `console.log(a, b, …)`: the arguments' strings joined by spaces.
    pub(super) fn console_line(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Value> {
        let mut line: Option<Value> = None;
        for arg in args {
            let value = self.expression(ctx, arg)?;
            let text = self.display_as(ctx, value, crate::lower::coerce::DisplayMode::Console)?;
            line = Some(match line {
                None => text,
                Some(line) => {
                    let space = self.string(ctx, " ");
                    let spaced = self.emit_value(ConcatOp::new(ctx, line, space), ctx);
                    self.emit_value(ConcatOp::new(ctx, spaced, text), ctx)
                }
            });
        }
        Ok(match line {
            Some(line) => line,
            None => self.string(ctx, ""),
        })
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    /// All argument expressions precede ToNumber, which can run guest code.
    pub(super) fn numeric_values(
        &mut self,
        ctx: &mut Context,
        op: Intrinsic,
        mut args: Vec<Value>,
    ) -> Result<Value> {
        for (index, arg) in args.iter_mut().enumerate() {
            *arg = if index == 0 && op.operand_type(ctx, index) == Some(StringType::get(ctx).into())
            {
                self.display(ctx, *arg)?
            } else {
                self.convert_number(ctx, *arg, Intrinsic::JsonToNumber)?
            };
        }
        if op == Intrinsic::ParseInt && args.len() == 1 {
            args.push(self.number(ctx, 0.0));
        }
        Ok(match op {
            Intrinsic::MathMin | Intrinsic::MathMax => {
                let initial = self.extremum_identity(ctx, op);
                args.into_iter().fold(initial, |previous, item| {
                    self.intrinsic(ctx, op, vec![previous, item])
                })
            }
            Intrinsic::MathHypot => {
                let array =
                    self.emit_value(ArrayNewOp::new(ctx, FP64Type::get(ctx).into(), args), ctx);
                self.intrinsic(ctx, op, vec![array])
            }
            _ => self.intrinsic(ctx, op, args),
        })
    }

    fn extremum_identity(&mut self, ctx: &mut Context, op: Intrinsic) -> Value {
        self.number(
            ctx,
            if op == Intrinsic::MathMax {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            },
        )
    }

    pub(super) fn numeric_array(
        &mut self,
        ctx: &mut Context,
        op: Intrinsic,
        array: Value,
    ) -> Result<Value> {
        match op {
            Intrinsic::MathMin | Intrinsic::MathMax => {
                let initial = self.extremum_identity(ctx, op);
                let slot = self.entry_slot(ctx, initial.get_type(ctx));
                self.store(ctx, slot, initial);
                let zero = self.number(ctx, 0.0);
                let len = self.array_length(ctx, array);
                self.index_loop(ctx, "extremum", zero, len, |b, ctx, i, _, _| {
                    let item = b.element_at(ctx, array, i)?;
                    let value = b.convert_number(ctx, item, Intrinsic::JsonToNumber)?;
                    let previous = b.load(ctx, slot)?;
                    let next = b.intrinsic(ctx, op, vec![previous, value]);
                    b.store(ctx, slot, next);
                    Ok(())
                })?;
                self.load(ctx, slot)
            }
            Intrinsic::MathHypot => {
                let input = self.iterable_input(ctx, array)?;
                let numbers = self.collect_items(ctx, input, |b, ctx, item, _, _| {
                    b.convert_number(ctx, item, Intrinsic::JsonToNumber)
                        .map(super::control_flow::ArrayOutput::Item)
                })?;
                Ok(self.intrinsic(ctx, op, vec![numbers]))
            }
            _ => {
                let args = (0..op.arity())
                    .map(|i| self.packed_argument(ctx, array, i as f64))
                    .collect::<Result<_>>()?;
                self.numeric_values(ctx, op, args)
            }
        }
    }

    pub(super) fn boxed_builtin(
        &mut self,
        ctx: &mut Context,
        row: &Builtin,
        receiver: Value,
        packed: Value,
    ) -> Result<Value> {
        Ok(match row.action {
            BoxedBuiltin::Numeric(op) => return self.numeric_array(ctx, op, packed),
            BoxedBuiltin::Throws(message) => {
                self.raise_error(ctx, ErrorKind::TypeError, message);
                self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])
            }
            BoxedBuiltin::Data(_) => bail_internal!("a built-in data property is no function"),
            BoxedBuiltin::Script(name) => bail_internal!("`{name}` of builtins.ts is a guest arm"),
            BoxedBuiltin::StringIterator => {
                let receiver = self.defined(ctx, receiver)?;
                let text = self.display(ctx, receiver)?;
                let text = self.box_json(ctx, text)?;
                let subkind = self.i32(ctx, u64::from(perry_mir::iteration::STRING_ITERATOR));
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![text, subkind])
            }
            BoxedBuiltin::Resume(kind, mode) => {
                use crate::engine::builtins::GeneratorKind;
                let table = self.weak_table(ctx, kind.name())?;
                let frame = self.intrinsic(ctx, Intrinsic::WeakGet, vec![table, receiver]);
                if kind == GeneratorKind::Async {
                    let missing = self.is_undefined(ctx, frame)?;
                    let valid = self.enter_case(ctx, missing);
                    let message =
                        self.string(ctx, "AsyncGenerator method called on incompatible receiver");
                    let error =
                        self.emit_value(ErrorNewOp::new(ctx, ErrorKind::TypeError, message), ctx);
                    let rejected = self.emit_value(
                        PromiseRejectedOp::new(ctx, error, JsonType::get(ctx).into()),
                        ctx,
                    );
                    let value = self.box_json(ctx, rejected)?;
                    self.emit(ReturnOp::new(ctx, vec![value]), ctx);
                    self.switch_to(valid);
                }
                let first = self.packed_argument(ctx, packed, 0.0)?;
                let mode = self.number(ctx, f64::from(mode));
                let args = self.packed_values(ctx, &[mode, first])?;
                self.dispatch_packed(ctx, frame, args, Invocation::Call(None))?
            }
            BoxedBuiltin::SetIntegrity(level) => {
                let first = self.packed_argument(ctx, packed, 0.0)?;
                self.set_integrity(ctx, first, level);
                first
            }
        })
    }
}
