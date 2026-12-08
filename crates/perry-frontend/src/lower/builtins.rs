//! Built-in globals and methods of primitive values: `Math`, `JSON`, errors, strings,
//! bytes, text coding and `console`.
use super::*;
use crate::engine::boundary::{BoxedBuiltin, Builtin, Inputs};
use crate::engine::solve::Runtime;
use crate::lower::callable::Callback;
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
        if let Some(binding) = binding.filter(|b| hir_compat::global_name(b).is_none()) {
            let value = self.box_json(ctx, value);
            let class = self.dynamic_operand(ctx, binding)?;
            // A primitive is no object, and an object other than a function no class.
            let kind = self.intrinsic(ctx, Intrinsic::JsonTypeOf, vec![class]);
            let function = self.string(ctx, "function");
            let callable = self.compare(ctx, CompareKind::Eq, kind, function);
            let not_callable = self.not(ctx, callable);
            let object = self.string(ctx, "object");
            let object = self.compare(ctx, CompareKind::Eq, kind, object);
            let null = self.is_null(ctx, class)?;
            let present = self.not(ctx, null);
            let next = self.enter_case(ctx, not_callable);
            let primitive = self.enter_case(ctx, object);
            let null = self.enter_case(ctx, present);
            self.raise_error(
                ctx,
                ErrorKind::TypeError,
                "Right-hand side of 'instanceof' is not callable",
            );
            for absent in [null, primitive] {
                self.switch_to(absent);
                self.raise_error(
                    ctx,
                    ErrorKind::TypeError,
                    "Right-hand side of 'instanceof' is not an object",
                );
            }
            self.switch_to(next);
            let prototype = self.json_get(ctx, class, "prototype");
            return Ok(self.intrinsic(ctx, Intrinsic::JsonHasPrototype, vec![value, prototype]));
        }
        let classes = &self.shapes.specialization.bodies.classes;
        // A caught value holds what was thrown, such as an instance of a subclass of `Error`,
        // which its dynamic value shows.
        let dynamic = value.get_type(ctx).deref(ctx).is::<JsonType>()
            || Kind::of(ctx, value.get_type(ctx)) == Some(Kind::Exception);
        if dynamic
            && let Some(class) = classes
                .iter()
                .find(|c| c.reflective && c.declaration.name == ty)
        {
            let value = self.box_json(ctx, value);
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

    /// `new Uint8Array(source)` or `Uint8Array.from(source, map, self)` at `expr`, made as the
    /// solver's `eval_bytes` recorded: natively from a length, a buffer, a byte view or an array
    /// of numbers, or by the `runtime.ts` function from the boxed operands.
    pub(in crate::lower) fn bytes_from(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        runtime: Option<Runtime>,
    ) -> Result<Value> {
        let (items, map, this) = match expr {
            Expr::Uint8ArrayNew(Some(source)) => (source.as_ref(), None, None),
            Expr::Uint8ArrayFrom(source) => crate::hir_compat::bytes_from(source),
            _ => bail_internal!("a byte view of another expression"),
        };
        let Some(function) = runtime else {
            let numbers = ArrayType::get(ctx, FP64Type::get(ctx).into()).into();
            let expected = matches!(items, Expr::Array(_, _)).then_some(numbers);
            let value = self.expression_with(ctx, items, expected)?;
            let construct = matches!(expr, Expr::Uint8ArrayNew(_));
            let op = match Kind::of(ctx, value.get_type(ctx)) {
                Some(Kind::Number) if construct => Intrinsic::BytesNew,
                Some(Kind::ByteBuffer) if construct => Intrinsic::BytesFromBuffer,
                Some(Kind::Bytes) => Intrinsic::BytesCopy,
                Some(Kind::Array) if value.get_type(ctx) == numbers => Intrinsic::BytesFromArray,
                _ => bail_internal!("a native byte view of a source it cannot copy"),
            };
            return Ok(self.intrinsic(ctx, op, vec![value]));
        };
        let value = self.dynamic_operand(ctx, items)?;
        let absent = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
        let mut operands = vec![value];
        for operand in [map, this] {
            operands.push(match operand {
                Some(operand) => self.dynamic_operand(ctx, operand)?,
                None => absent,
            });
        }
        let bytes = self.runtime_call(ctx, function, &operands)?;
        bytes.ok_or_else(|| internal!("a byte view without `runtime.ts` function {function:?}"))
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

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn boxed_builtin(
        &mut self,
        ctx: &mut Context,
        row: &Builtin,
        receiver: Value,
        argc: Value,
        packed: Value,
    ) -> Result<Value> {
        let array = packed.get_type(ctx);
        let first = self.packed_argument(ctx, packed, 0.0)?;
        let builtin = row.action;
        Ok(match builtin {
            BoxedBuiltin::Receiver => receiver,
            BoxedBuiltin::Runtime(function, recipe) => {
                let inputs =
                    self.builtin_inputs(ctx, row, recipe, [receiver, argc, packed, first])?;
                self.runtime_call(ctx, function, &inputs)?
                    .ok_or_else(|| internal!("missing runtime function {function:?}"))?
            }
            BoxedBuiltin::Throws(message) => {
                self.raise_error(ctx, ErrorKind::TypeError, message);
                self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])
            }
            BoxedBuiltin::Data(_) => bail_internal!("a built-in data property is no function"),
            BoxedBuiltin::ArrayIterator(subkind) => {
                let receiver = self.defined(ctx, receiver)?;
                let obj = self.intrinsic(ctx, Intrinsic::JsonToObject, vec![receiver]);
                let name = self.string(ctx, "%ArrayIterator%");
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                let subkind = self.i32(ctx, u64::from(subkind));
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![obj, subkind, proto])
            }
            BoxedBuiltin::BytesIterator(subkind) => {
                let _ = self.fit(ctx, receiver, BytesType::get(ctx).into())?;
                let name = self.string(ctx, "%ArrayIterator%");
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                let subkind = self.i32(ctx, u64::from(subkind));
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![receiver, subkind, proto])
            }
            BoxedBuiltin::StringIterator => {
                let receiver = self.defined(ctx, receiver)?;
                let text = self.display(ctx, receiver)?;
                let text = self.box_json(ctx, text);
                let name = self.string(ctx, "%StringIterator%");
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                let subkind = self.i32(ctx, 3);
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![text, subkind, proto])
            }
            BoxedBuiltin::CollectionIterator => {
                let name = self.string(ctx, "%CollectionIterator%");
                let proto = self.intrinsic(ctx, Intrinsic::JsonBuiltinPrototype, vec![name]);
                let subkind = self.i32(ctx, 4);
                self.intrinsic(ctx, Intrinsic::JsonIterNew, vec![receiver, subkind, proto])
            }
            BoxedBuiltin::IterNext(group) => match group {
                0 => {
                    let source = self.intrinsic(ctx, Intrinsic::JsonIterBegin, vec![receiver]);
                    let len = self
                        .runtime_call(ctx, Runtime::ArrayIterLength, &[source])?
                        .ok_or_else(|| internal!("missing arrayIterLength runtime"))?;
                    let encoded =
                        self.intrinsic(ctx, Intrinsic::JsonIterAdvance, vec![receiver, len]);
                    self.runtime_call(ctx, Runtime::ArrayIterValue, &[source, encoded])?
                        .ok_or_else(|| internal!("missing arrayIterValue runtime"))?
                }
                1 => {
                    let done_key = self.string(ctx, "done");
                    let done_key = self.box_json(ctx, done_key);
                    self.intrinsic(ctx, Intrinsic::JsonIterNext, vec![receiver, done_key])
                }
                _ => {
                    let done_key = self.string(ctx, "done");
                    let done_key = self.box_json(ctx, done_key);
                    self.intrinsic(
                        ctx,
                        Intrinsic::JsonCollectionIterNext,
                        vec![receiver, done_key],
                    )
                }
            },
            BoxedBuiltin::Method(method) => {
                self.boxed_method(ctx, row, method, receiver, packed)?
            }
            BoxedBuiltin::MapArray => {
                let this = self.packed_argument(ctx, packed, 1.0)?;
                self.transform_values(
                    ctx,
                    receiver,
                    Callback::Dynamic(first, Some(this)),
                    super::array_methods::Transform::Map,
                )?
            }
            // A subclass instance holds its prototype, so the array is a dynamic one.
            BoxedBuiltin::Array => {
                let zero = self.number(ctx, 0.0);
                let items = self.slice_between(ctx, packed, zero, argc, None)?;
                self.intrinsic(ctx, Intrinsic::JsonArrayConstruct, vec![items])
            }
            BoxedBuiltin::Resume(mode) => {
                let table = self.weak_table(ctx, "generator_records")?;
                let frame = self.intrinsic(ctx, Intrinsic::WeakGet, vec![table, receiver]);
                let mode = self.number(ctx, f64::from(mode));
                let args = self.packed_values(ctx, &[mode, first]);
                self.dispatch_packed(ctx, frame, None, args, false)?
            }
            BoxedBuiltin::Call | BoxedBuiltin::Apply => {
                let args = if builtin == BoxedBuiltin::Call {
                    let one = self.number(ctx, 1.0);
                    self.slice_between(ctx, packed, one, argc, None)?
                } else {
                    let list = self.packed_argument(ctx, packed, 1.0)?;
                    let absent = self.is_nullish(ctx, list)?;
                    self.choose(
                        ctx,
                        array,
                        absent,
                        |b, ctx| Ok(b.packed_values(ctx, &[])),
                        |b, ctx| b.argument_list(ctx, receiver, list),
                    )?
                };
                self.dispatch_packed(ctx, receiver, Some(first), args, false)?
            }
            BoxedBuiltin::SetIntegrity(level) => {
                self.set_integrity(ctx, first, level)?;
                first
            }
            BoxedBuiltin::Intrinsic(op, recipe) => {
                let inputs =
                    self.builtin_inputs(ctx, row, recipe, [receiver, argc, packed, first])?;
                if op == Intrinsic::JsonObjectToString
                    && let Some(tag) = self.runtime_call(ctx, Runtime::ToStringTag, &[receiver])?
                {
                    let absent = self.is_undefined(ctx, tag)?;
                    let json = JsonType::get(ctx).into();
                    self.choose(
                        ctx,
                        json,
                        absent,
                        |b, ctx| {
                            let s = b.guest_intrinsic(ctx, op, inputs)?;
                            Ok(b.box_json(ctx, s))
                        },
                        |_, _| Ok(tag),
                    )?
                } else {
                    self.guest_intrinsic(ctx, op, inputs)?
                }
            }
        })
    }

    /// The inputs `recipe` takes from a boxed built-in's receiver, argument count, packed
    /// arguments and first argument.
    fn builtin_inputs(
        &mut self,
        ctx: &mut Context,
        row: &Builtin,
        recipe: Inputs,
        [receiver, argc, packed, first]: [Value; 4],
    ) -> Result<Vec<Value>> {
        let argument =
            |b: &mut Self, ctx: &mut Context, index: f64| b.packed_argument(ctx, packed, index);
        let rest = |b: &mut Self, ctx: &mut Context, start: f64| -> Result<Value> {
            let start = b.number(ctx, start);
            let items = b.slice_between(ctx, packed, start, argc, None)?;
            Ok(b.box_json(ctx, items))
        };
        Ok(match recipe {
            Inputs::BytesFirst => {
                let bytes = self.fit(ctx, receiver, BytesType::get(ctx).into())?;
                vec![self.box_json(ctx, bytes), first]
            }
            Inputs::ReceiverPacked => vec![receiver, packed],
            Inputs::ReceiverOnly => vec![receiver],
            Inputs::ReceiverUndefined => {
                vec![
                    receiver,
                    self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                ]
            }
            Inputs::OwnProperty => vec![receiver, first, self.boolean(ctx, false)],
            Inputs::ReceiverFirst => vec![receiver, first],
            Inputs::Two => vec![first, argument(self, ctx, 1.0)?],
            Inputs::OwnKey => vec![first, argument(self, ctx, 1.0)?, self.boolean(ctx, false)],
            Inputs::Three => vec![first, argument(self, ctx, 1.0)?, argument(self, ctx, 2.0)?],
            Inputs::ReceiverTwo => vec![receiver, first, argument(self, ctx, 1.0)?],
            Inputs::ReceiverRest => vec![receiver, rest(self, ctx, 0.0)?],
            Inputs::ConstructorThree => vec![
                receiver,
                self.intrinsic(ctx, Intrinsic::JsonIsConstructor, vec![receiver]),
                first,
                argument(self, ctx, 1.0)?,
                argument(self, ctx, 2.0)?,
            ],
            Inputs::ConstructorRest => vec![
                receiver,
                self.intrinsic(ctx, Intrinsic::JsonIsConstructor, vec![receiver]),
                rest(self, ctx, 0.0)?,
            ],
            Inputs::FirstRest => vec![first, rest(self, ctx, 1.0)?],
            Inputs::Rest => vec![rest(self, ctx, 0.0)?],
            // `new Error()` has no message of its own.
            Inputs::ErrorOptions => vec![
                first,
                argument(self, ctx, 1.0)?,
                self.string(ctx, row.key.name()),
            ],
            Inputs::DefaultString => {
                let zero = self.number(ctx, 0.0);
                let empty = self.compare(ctx, CompareKind::Eq, argc, zero);
                let first = self.choose(
                    ctx,
                    JsonType::get(ctx).into(),
                    empty,
                    |b, ctx| {
                        let text = b.string(ctx, "");
                        Ok(b.box_json(ctx, text))
                    },
                    |_, _| Ok(first),
                )?;
                vec![first]
            }
            Inputs::First => vec![first],
        })
    }
}
