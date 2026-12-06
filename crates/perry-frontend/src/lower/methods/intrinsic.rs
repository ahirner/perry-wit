//! Built-in methods whose arguments feed one intrinsic in source order.
use super::super::*;
use Argument::{Number, Padding};

pub(super) enum Argument {
    Number(f64),
    Truthy,
    Constant(f64),
    Dynamic,
    Missing,
    Padding,
    Text(&'static str),
}

pub(super) enum Return {
    Value,
    Receiver,
    Found,
    Undefined,
}

pub(super) struct IntrinsicCall {
    pub(super) intrinsic: Intrinsic,
    pub(super) arguments: &'static [Argument],
    pub(super) result: Return,
}

impl IntrinsicCall {
    pub(super) fn lower<'s>(
        self,
        builder: &mut FunctionBuilder<'s, '_>,
        ctx: &mut Context,
        receiver: Value,
        args: impl IntoIterator<Item = &'s Expr>,
    ) -> Result<Option<Value>> {
        let mut values = Vec::with_capacity(self.arguments.len() + 1);
        values.push(receiver);
        let mut args = args.into_iter();
        for argument in self.arguments {
            let expr = match argument {
                Argument::Constant(_) | Argument::Missing => None,
                _ => args.next(),
            };
            values.push(argument.lower_source(builder, ctx, expr)?);
        }
        for extra in args {
            builder.effect(ctx, extra)?;
        }
        self.finish(builder, ctx, receiver, values)
    }

    /// A boxed call on the converted `receiver`, whose JSON value is `this`, with the JSON
    /// arguments `packed`, each `undefined` where the call passes fewer. Its JSON result.
    pub(super) fn lower_packed(
        self,
        builder: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
        receiver: Value,
        this: Value,
        packed: Value,
    ) -> Result<Value> {
        let mut values = Vec::with_capacity(self.arguments.len() + 1);
        values.push(receiver);
        let mut index = 0.0;
        for argument in self.arguments {
            values.push(match argument {
                Argument::Constant(value) => builder.number(ctx, *value),
                Argument::Missing => builder.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
                _ => {
                    let value = builder.packed_argument(ctx, packed, index)?;
                    index += 1.0;
                    argument.lower_json(builder, ctx, value)?
                }
            });
        }
        let returns_receiver = matches!(self.result, Return::Receiver);
        Ok(match self.finish(builder, ctx, receiver, values)? {
            Some(_) if returns_receiver => this,
            Some(value) => builder.box_json(ctx, value),
            None => builder.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
        })
    }

    fn finish(
        self,
        builder: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
        receiver: Value,
        values: Vec<Value>,
    ) -> Result<Option<Value>> {
        let value = builder.call_intrinsic(ctx, self.intrinsic, values);
        Ok(match self.result {
            Return::Value => value,
            Return::Undefined => {
                let number = FP64Type::get(ctx).into();
                Some(builder.emit_value(UndefinedOp::new(ctx, number), ctx))
            }
            Return::Receiver => Some(receiver),
            Return::Found => {
                let found = value
                    .ok_or_else(|| Diagnostic::internal("string search must return an index"))?;
                let missing = builder.number(ctx, -1.0);
                Some(builder.compare(ctx, CompareKind::Ne, found, missing))
            }
        })
    }
}

impl Argument {
    /// The argument from its source expression, `None` where the call passes fewer.
    fn lower_source<'s>(
        &self,
        builder: &mut FunctionBuilder<'s, '_>,
        ctx: &mut Context,
        expr: Option<&'s Expr>,
    ) -> Result<Value> {
        Ok(match self {
            Argument::Dynamic | Argument::Missing => match expr {
                Some(expr) => builder.dynamic_operand(ctx, expr)?,
                None => builder.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
            },
            Argument::Constant(value) => builder.number(ctx, *value),
            Number(default) => builder.number_or(ctx, expr, *default)?,
            Argument::Truthy => match expr {
                Some(expr) => builder.condition(ctx, expr)?,
                None => builder.boolean(ctx, false),
            },
            Argument::Text(description) => builder.typed_operand(
                ctx,
                expr.ok_or_else(|| diag!(codes::TYPE_MISMATCH, "{description} is required"))?,
                Kind::String,
                description,
            )?,
            Padding => match expr {
                None | Some(Expr::Undefined) => builder.string(ctx, " "),
                Some(expr) => {
                    let value = builder.expression(ctx, expr)?;
                    builder.display(ctx, value)?
                }
            },
        })
    }

    /// The argument from a JSON value, converted as the method converts the parameter:
    /// `undefined` takes the default, another value ToNumber, ToBoolean or ToString.
    fn lower_json(
        &self,
        builder: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
        value: Value,
    ) -> Result<Value> {
        Ok(match self {
            Argument::Dynamic | Argument::Missing => value,
            Argument::Constant(constant) => builder.number(ctx, *constant),
            Argument::Truthy => builder.truthy(ctx, value)?,
            Argument::Text(_) => builder.display(ctx, value)?,
            Number(default) => {
                let absent = builder.is_undefined(ctx, value)?;
                let number = FP64Type::get(ctx).into();
                builder.choose(
                    ctx,
                    number,
                    absent,
                    |b, ctx| Ok(b.number(ctx, *default)),
                    |b, ctx| b.guest_intrinsic(ctx, Intrinsic::JsonToNumber, vec![value]),
                )?
            }
            Padding => {
                let absent = builder.is_undefined(ctx, value)?;
                let string = StringType::get(ctx).into();
                builder.choose(
                    ctx,
                    string,
                    absent,
                    |b, ctx| Ok(b.string(ctx, " ")),
                    |b, ctx| b.display(ctx, value),
                )?
            }
        })
    }
}
