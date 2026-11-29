use super::*;
use crate::engine::{solve::OperandUse, types::InstanceId};
use crate::methods::Base64;

#[derive(Clone, Copy)]
struct Options {
    value: Value,
    getters: [Option<InstanceId>; 2],
}

impl<'s> FunctionBuilder<'s, '_> {
    fn base64_options(&mut self, ctx: &mut Context, args: &'s [Expr]) -> Result<Option<Options>> {
        let options = match args.first() {
            None | Some(Expr::Undefined) => None,
            Some(expr) => Some(Options {
                value: self.expression(ctx, expr)?,
                getters: match self.site(expr)?.operand {
                    Some(OperandUse::OptionGetters(getters)) => getters,
                    _ => [None; 2],
                },
            }),
        };
        for extra in args.iter().skip(1) {
            self.instance_operand(ctx, extra, None, false)?;
        }
        Ok(options)
    }

    fn base64_string(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let string = StringType::get(ctx).into();
        let value = self.defined(ctx, value)?;
        match kind(ctx, value)? {
            Kind::String | Kind::Json | Kind::Exception => self.fit(ctx, value, string),
            Kind::ValueUnion => {
                self.dispatch_value(ctx, value, string, &|b, ctx, v| b.base64_string(ctx, v))
            }
            _ => {
                self.raise_error(ctx, ErrorKind::TypeError, "Expected a string");
                Ok(self.string(ctx, ""))
            }
        }
    }

    fn base64_option(
        &mut self,
        ctx: &mut Context,
        options: Option<Options>,
        field: (usize, &str),
        default: Value,
    ) -> Result<Value> {
        let (index, name) = field;
        let Some(options) = options else {
            return Ok(default);
        };
        let value = options.value;
        let result = default.get_type(ctx);
        let invalid = |b: &mut Self, ctx: &mut Context| {
            b.raise_error(
                ctx,
                ErrorKind::TypeError,
                "Expected a base64 options object",
            );
            Ok(default)
        };
        if self.is_optional(ctx, value) {
            return self.match_optional(
                ctx,
                value,
                result,
                |_, _| Ok(default),
                invalid,
                |b, ctx, v| {
                    b.base64_option(
                        ctx,
                        Some(Options {
                            value: v,
                            ..options
                        }),
                        field,
                        default,
                    )
                },
            );
        }
        let value = match kind(ctx, value)? {
            Kind::Record => {
                if let Some(getter) = options.getters[index] {
                    let field = expressions::Member::Accessor(value, getter).read(self, ctx)?;
                    return self.base64_option_value(ctx, name, field, default);
                }
                let record = TypedHandle::<RecordType>::from_handle(value.get_type(ctx), ctx)
                    .to_diag(ctx)?;
                if record.deref(ctx).field(name).is_none() {
                    return Ok(default);
                }
                self.record_field(ctx, value, name)?
            }
            Kind::Json => {
                let undefined = self.intrinsic(ctx, Intrinsic::JsonIsUndefined, vec![value]);
                return self.choose(
                    ctx,
                    result,
                    undefined,
                    |_, _| Ok(default),
                    |b, ctx| {
                        let ty = b.type_of(ctx, value)?;
                        let object = b.string(ctx, "object");
                        let is_object = b.compare(ctx, CompareKind::Eq, ty, object);
                        b.choose(
                            ctx,
                            result,
                            is_object,
                            |b, ctx| {
                                let key = b.string(ctx, name);
                                let field =
                                    b.intrinsic(ctx, Intrinsic::JsonMember, vec![value, key]);
                                b.base64_option_value(ctx, name, field, default)
                            },
                            invalid,
                        )
                    },
                );
            }
            Kind::ValueUnion => {
                return self.dispatch_value(ctx, value, result, &|b, ctx, v| {
                    b.base64_option(
                        ctx,
                        Some(Options {
                            value: v,
                            ..options
                        }),
                        field,
                        default,
                    )
                });
            }
            Kind::String | Kind::Number | Kind::BigInt | Kind::Boolean => {
                return invalid(self, ctx);
            }
            _ => return Ok(default),
        };
        self.base64_option_value(ctx, name, value, default)
    }

    fn base64_option_value(
        &mut self,
        ctx: &mut Context,
        name: &str,
        value: Value,
        default: Value,
    ) -> Result<Value> {
        if name == "omitPadding" {
            return self.truthy(ctx, value);
        }
        let absent = if self.is_optional(ctx, value) {
            self.emit_value(IsUndefinedOp::new(ctx, value), ctx)
        } else if value.get_type(ctx).deref(ctx).is::<JsonType>() {
            self.intrinsic(ctx, Intrinsic::JsonIsUndefined, vec![value])
        } else {
            return self.base64_string(ctx, value);
        };
        self.choose(
            ctx,
            default.get_type(ctx),
            absent,
            |_, _| Ok(default),
            |b, ctx| b.base64_string(ctx, value),
        )
    }

    fn base64_settings(
        &mut self,
        ctx: &mut Context,
        options: Option<Options>,
        method: Base64,
    ) -> Result<[Value; 2]> {
        let (_, [alphabet, other]) = method.options();
        let url = if options.is_some() {
            let standard = self.string(ctx, "base64");
            let alphabet = self.base64_option(ctx, options, (0, alphabet), standard)?;
            self.intrinsic(ctx, Intrinsic::Base64Url, vec![alphabet])
        } else {
            self.boolean(ctx, false)
        };
        let default = match method {
            Base64::Encode => self.boolean(ctx, false),
            Base64::Decode => self.string(ctx, "loose"),
        };
        Ok([url, self.base64_option(ctx, options, (1, other), default)?])
    }

    pub(super) fn encode_base64(
        &mut self,
        ctx: &mut Context,
        view: Value,
        args: &'s [Expr],
    ) -> Result<Value> {
        let options = self.base64_options(ctx, args)?;
        let [alphabet, omit_padding] = self.base64_settings(ctx, options, Base64::Encode)?;
        Ok(self.intrinsic(
            ctx,
            Intrinsic::BytesToBase64,
            vec![view, alphabet, omit_padding],
        ))
    }

    pub(super) fn decode_base64(
        &mut self,
        ctx: &mut Context,
        view: impl Into<Option<Value>>,
        args: &'s [Expr],
    ) -> Result<Value> {
        let input = args
            .first()
            .map(|expr| self.expression(ctx, expr))
            .transpose()?;
        let options = self.base64_options(ctx, args.get(1..).unwrap_or_default())?;
        let text = match input {
            Some(input) => self.base64_string(ctx, input)?,
            None => {
                self.raise_error(ctx, ErrorKind::TypeError, "Expected a string");
                self.string(ctx, "")
            }
        };
        let [alphabet, tail] = self.base64_settings(ctx, options, Base64::Decode)?;
        if let Some(view) = view.into() {
            let ty = perry_mir::SignatureType::ReadWritten.canonical(ctx);
            let record = TypedHandle::<RecordType>::from_handle(ty, ctx).to_diag(ctx)?;
            let zero = self.number(ctx, 0.0);
            let counts = self.emit_value(AllocOp::new(ctx, record, vec![zero, zero]), ctx);
            self.intrinsic_void(
                ctx,
                Intrinsic::BytesSetFromBase64,
                vec![view, text, alphabet, tail, counts],
            );
            Ok(counts)
        } else {
            Ok(self.intrinsic(ctx, Intrinsic::BytesFromBase64, vec![text, alphabet, tail]))
        }
    }
}
