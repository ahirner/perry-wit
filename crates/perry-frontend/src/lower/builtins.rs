//! Built-in globals and methods of primitive values: `Math`, `JSON`, errors, strings,
//! bytes, text coding and `console`.
use super::*;
use crate::lower::methods::Call;
mod regex;

impl<'s> FunctionBuilder<'s, '_> {
    /// `object.method(args)` on built-in values.
    pub(super) fn method(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        method: Option<&str>,
        args: &'s [Expr],
        byte_offset: Option<u32>,
    ) -> Result<Option<Value>> {
        if let Some(method) = method
            && let Expr::ClassRef(class_name) = object
        {
            bail_diag!(
                codes::TYPE_MISMATCH,
                "static method {class_name}.{method} not found"
            );
        }
        let receiver = self.defined_operand(ctx, object)?;
        let resource = perry_mir::typed::<perry_mir::ResourceType>(ctx, receiver.get_type(ctx));
        if let Some(member) = resource.and_then(|ty| {
            self.shapes
                .specialization
                .instances
                .expressions()
                .receiver(object)?
                .member(self.shapes.decls.world, ty.deref(ctx).key())
        }) {
            return self.resource_call(ctx, member, Some(receiver), args);
        }
        let method = method.ok_or_else(|| {
            unsupported!("computed method or element calls are not supported yet")
        })?;
        if method == "push" {
            ensure_unsupported!(
                kind(ctx, receiver)? == Kind::Array,
                "push requires a dense array receiver"
            );
        }
        if let Some(call) = Call::member(
            self.shapes.method_receiver(ctx, receiver)?,
            method,
            Some(args),
        )? {
            return call.lower(self, ctx, receiver, byte_offset);
        }
        bail_unsupported!(
            "method {method} is not supported on {} yet",
            kind(ctx, receiver)?.label()
        )
    }

    pub(super) fn builtin_call(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        method: crate::methods::Method,
        name: Option<&str>,
        args: &'s [Expr],
        byte_offset: Option<u32>,
    ) -> Result<Option<Value>> {
        let receiver = self.defined_operand(ctx, object)?;
        method
            .bind(name, args)?
            .lower(self, ctx, receiver, byte_offset)
    }

    /// Construct an Error with a supported scalar or reference cause.
    pub(super) fn error_with_cause(
        &mut self,
        ctx: &mut Context,
        kind: ErrorKind,
        message: &'s Expr,
        cause: &'s Expr,
    ) -> Result<Value> {
        let message = self.string_operand(ctx, message)?;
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
        let message = self.string_operand(ctx, message)?;
        let options = self.expression(ctx, options)?;
        let cause = match kind(ctx, options)? {
            Kind::Record => FieldGetOp::new(ctx, options, "cause".into())
                .ok()
                .map(|op| self.emit_value(op, ctx)),
            Kind::Json => Some(self.json_get(ctx, options, "cause")),
            _ => None,
        };
        let error = self.emit_value(ErrorNewOp::new(ctx, error_class, message), ctx);
        if let Some(cause) = cause {
            self.intrinsic_void(ctx, Intrinsic::ExceptionSetCause, vec![error, cause]);
        }
        Ok(error)
    }

    /// `value instanceof Error` or a supported Error subclass or user-defined class.
    pub(super) fn instance_of(
        &mut self,
        ctx: &mut Context,
        value: &'s Expr,
        ty: &str,
    ) -> Result<Value> {
        let value = self.expression(ctx, value)?;
        let classes = &self.shapes.specialization.bodies.classes;
        if value.get_type(ctx).deref(ctx).is::<JsonType>()
            && let Some(class) = classes
                .iter()
                .find(|c| c.reflective && c.declaration.name == ty)
        {
            let class = self.class_object(ctx, class)?;
            let prototype = self.json_get(ctx, class, "prototype");
            return Ok(self.intrinsic(ctx, Intrinsic::JsonHasPrototype, vec![value, prototype]));
        }
        if classes
            .iter()
            .any(|c| c.name == ty || c.declaration.name == ty)
        {
            let matches = self
                .shapes
                .class_of_type(ctx, value.get_type(ctx))
                .is_some_and(|class| match class {
                    crate::shapes::ClassShape::Instance(c) => c.declaration.name == ty,
                    crate::shapes::ClassShape::Source(c) => c.name == ty,
                });
            return Ok(self.boolean(ctx, matches));
        }
        // A declared class that the program never constructs has no instances.
        if let Some(crate::shapes::generics::Declaration::Class(_)) = self
            .shapes
            .decls
            .declaration(crate::shapes::TypeName::new(ctx, ty.to_owned()))
        {
            return Ok(self.boolean(ctx, false));
        }
        let Some(statuses) = perry_mir::ErrorStatuses::of(ty) else {
            if matches!(
                ty,
                "Map"
                    | "Set"
                    | "Object"
                    | "Function"
                    | "Date"
                    | "RegExp"
                    | "Array"
                    | "Uint8Array"
                    | "DataView"
                    | "ArrayBuffer"
                    | "SharedArrayBuffer"
            ) {
                let name = self.string(ctx, ty);
                return Ok(self.intrinsic(ctx, Intrinsic::JsonInstanceOf, vec![value, name]));
            }
            bail_unsupported!("instanceof {ty} is not supported yet");
        };
        // A primitive, `null` or `undefined` is an instance of no error class.
        if self.is_optional(ctx, value)
            && matches!(
                Kind::of(ctx, present_type(ctx, value.get_type(ctx))),
                Some(Kind::Number | Kind::String | Kind::Boolean | Kind::BigInt)
            )
        {
            return Ok(self.boolean(ctx, false));
        }
        Ok(match kind(ctx, value)? {
            Kind::Json => {
                let bits = self.i32(ctx, statuses.0.into());
                self.intrinsic(ctx, Intrinsic::JsonExceptionIs, vec![value, bits])
            }
            Kind::Exception => self.emit_value(ExceptionIsOp::new(ctx, statuses, value), ctx),
            _ => self.boolean(ctx, false),
        })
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
        let value = match self.json_operand(ctx, value) {
            Some(json) => self.guest_intrinsic(ctx, conversion, vec![json])?,
            None => self.arithmetic(ctx, value)?,
        };
        let value = self.boolean_number(ctx, value)?;
        ensure_unsupported!(
            kind(ctx, value)? != Kind::ValueUnion,
            "narrow the value union before numeric conversion"
        );
        Ok(match kind(ctx, value)? {
            Kind::BigInt if conversion == Intrinsic::JsonNumberCall => {
                self.intrinsic(ctx, Intrinsic::BigIntToNumber, vec![value])
            }
            // ToNumber of a BigInt throws Node's TypeError, which the dynamic conversion raises.
            Kind::BigInt => {
                let json = self.box_json(ctx, value);
                self.intrinsic(ctx, Intrinsic::JsonToNumber, vec![json])
            }
            Kind::String => self.intrinsic(ctx, Intrinsic::StringToNumber, vec![value]),
            Kind::Number => value,
            _ => {
                bail_unsupported!("Number conversion requires a number, bigint, string or boolean")
            }
        })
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

    /// `new Uint8Array(source)` or `Uint8Array.from(source)`.
    pub(super) fn bytes_from(
        &mut self,
        ctx: &mut Context,
        creation: BytesCreation,
        source: &'s Expr,
    ) -> Result<Value> {
        let number = FP64Type::get(ctx).into();
        let numbers = ArrayType::get(ctx, number).into();
        let expected = matches!(source, Expr::Array(_, _)).then_some(numbers);
        let value = self.expression_with(ctx, source, expected)?;
        let value = self.defined(ctx, value)?;
        // A dynamic value is an object or a length only at run time.
        let value = match kind(ctx, value)? {
            Kind::Json => value,
            _ => self.arithmetic(ctx, value)?,
        };
        Ok(match kind(ctx, value)? {
            Kind::Number if matches!(creation, BytesCreation::Construct) => {
                self.intrinsic(ctx, Intrinsic::BytesNew, vec![value])
            }
            Kind::Json if matches!(creation, BytesCreation::Construct) => {
                let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
                self.guest_intrinsic(ctx, Intrinsic::JsonBytesNew, vec![value, absent, absent])?
            }
            Kind::Array
                if self.shapes.specialization.mutates_iterator
                    && matches!(creation, BytesCreation::Construct) =>
            {
                let boxed = self.box_json(ctx, value);
                let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
                self.guest_intrinsic(ctx, Intrinsic::JsonBytesNew, vec![boxed, absent, absent])?
            }
            Kind::Array => {
                ensure_diag!(
                    value.get_type(ctx) == numbers,
                    codes::TYPE_MISMATCH,
                    "Uint8Array sources must be number arrays"
                );
                self.intrinsic(ctx, Intrinsic::BytesFromArray, vec![value])
            }
            Kind::ByteBuffer => self.intrinsic(ctx, Intrinsic::BytesFromBuffer, vec![value]),
            Kind::Bytes => self.intrinsic(ctx, Intrinsic::BytesCopy, vec![value]),
            _ => bail_unsupported!("new Uint8Array takes a length, a number[] or a Uint8Array"),
        })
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

    pub(super) fn decode(
        &mut self,
        ctx: &mut Context,
        decoder: Value,
        input: Option<&'s Expr>,
        options: Option<&'s Expr>,
    ) -> Result<Value> {
        let bytes = match input {
            None | Some(Expr::Undefined) => {
                let zero = self.number(ctx, 0.0);
                self.intrinsic(ctx, Intrinsic::BytesNew, vec![zero])
            }
            Some(input) => self.typed_operand(ctx, input, Kind::Bytes, "a Uint8Array")?,
        };
        let mut stream = self.boolean(ctx, false);
        for (name, value) in self.init_fields(options)? {
            ensure_unsupported!(
                name == "stream",
                "unsupported TextDecoder.decode option {name}"
            );
            stream = self.condition(ctx, value)?;
        }
        Ok(self.intrinsic(ctx, Intrinsic::TextDecode, vec![decoder, bytes, stream]))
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

/// How a `Uint8Array` is created from a source: only the constructor also accepts a length.
pub(super) enum BytesCreation {
    Construct,
    From,
}
