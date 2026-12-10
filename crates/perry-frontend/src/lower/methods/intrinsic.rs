//! Built-in methods whose arguments feed one intrinsic in source order.
use super::super::*;

pub(super) enum Argument {
    Constant(f64),
    Dynamic,
    Missing,
    Text(&'static str),
}

pub(super) enum Return {
    Value,
    Receiver,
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
            (Argument::Text(description), None) => {
                bail_diag!(codes::TYPE_MISMATCH, "{description} is required")
            }
            (_, Some(expr)) => {
                let value = builder.expression(ctx, expr)?;
                self.convert(builder, ctx, value)?
            }
        })
    }

    /// The argument from `value`, converted as the method converts the parameter: ToString
    /// for text.
    fn convert(
        &self,
        builder: &mut FunctionBuilder<'_, '_>,
        ctx: &mut Context,
        value: Value,
    ) -> Result<Value> {
        Ok(match self {
            Argument::Dynamic | Argument::Missing => builder.box_json(ctx, value)?,
            Argument::Constant(constant) => builder.number(ctx, *constant),
            Argument::Text(_) => builder.display(ctx, value)?,
        })
    }
}
