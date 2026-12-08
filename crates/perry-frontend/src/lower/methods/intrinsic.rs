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
        let expr = expr.filter(|expr| !matches!(expr, Expr::Undefined));
        Ok(match (self, expr) {
            (Argument::Constant(value), _) => builder.number(ctx, *value),
            (Argument::Dynamic | Argument::Missing, Some(expr)) => {
                builder.dynamic_operand(ctx, expr)?
            }
            (Argument::Dynamic | Argument::Missing, None) => {
                builder.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])
            }
            (Number(default), None) => builder.number(ctx, *default),
            (Argument::Truthy, None) => builder.boolean(ctx, false),
            (Padding, None) => builder.string(ctx, " "),
            (Argument::Text(description), None) => {
                bail_diag!(codes::TYPE_MISMATCH, "{description} is required")
            }
            (_, Some(expr)) => {
                let value = builder.expression(ctx, expr)?;
                self.convert(builder, ctx, value)?
            }
        })
    }

    /// The argument from `value`, converted as the method converts the parameter: `undefined`
    /// takes the default, another value ToNumber, ToBoolean or ToString.
    fn convert(
        &self,
        builder: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
        value: Value,
    ) -> Result<Value> {
        let absent =
            |b: &mut FunctionBuilder<'_, '_>, ctx: &mut Context| -> Result<Option<Value>> {
                let ty = value.get_type(ctx);
                if !admits_undefined(ctx, ty) && kind(ctx, value)? != Kind::Json {
                    return Ok(None);
                }
                b.is_undefined(ctx, value).map(Some)
            };
        Ok(match self {
            Argument::Dynamic | Argument::Missing => builder.box_json(ctx, value),
            Argument::Constant(constant) => builder.number(ctx, *constant),
            Argument::Truthy => builder.truthy(ctx, value)?,
            Argument::Text(_) => builder.display(ctx, value)?,
            Number(default) => match absent(builder, ctx)? {
                None => builder.require_number(ctx, value)?,
                Some(absent) => builder.choose(
                    ctx,
                    FP64Type::get(ctx).into(),
                    absent,
                    |b, ctx| Ok(b.number(ctx, *default)),
                    |b, ctx| b.require_number(ctx, value),
                )?,
            },
            Padding => match absent(builder, ctx)? {
                None => builder.display(ctx, value)?,
                Some(absent) => builder.choose(
                    ctx,
                    StringType::get(ctx).into(),
                    absent,
                    |b, ctx| Ok(b.string(ctx, " ")),
                    |b, ctx| b.display(ctx, value),
                )?,
            },
        })
    }
}
