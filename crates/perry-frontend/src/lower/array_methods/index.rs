use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    pub(crate) fn integer_or_infinity(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let number = FP64Type::get(ctx).into();
        let zero = self.number(ctx, 0.0);
        let trunc = self.intrinsic(ctx, Intrinsic::MathTrunc, vec![value]);
        let valid = self.compare(ctx, CompareKind::Eq, trunc, trunc);
        self.choose(ctx, number, valid, |_, _| Ok(trunc), |_, _| Ok(zero))
    }

    /// `array.join(separator?)`.
    pub(crate) fn array_join(
        &mut self,
        ctx: &mut Context,
        array: Value,
        separator: Option<&'s Expr>,
    ) -> Result<Value> {
        let separator = match separator {
            None | Some(Expr::Undefined) => self.string(ctx, ","),
            Some(expr) => self.expression(ctx, expr)?,
        };
        let join = if array.get_type(ctx) == perry_mir::SignatureType::StringArray.canonical(ctx)
            && separator.get_type(ctx).deref(ctx).is::<StringType>()
        {
            Intrinsic::StringArrayJoin
        } else {
            Intrinsic::JsonArrayJoin
        };
        self.guest_intrinsic(ctx, join, vec![array, separator])
    }

    pub(crate) fn slice_between(
        &mut self,
        ctx: &mut Context,
        array: Value,
        start: Value,
        limit: Value,
        element: Option<TypeHandle>,
    ) -> Result<Value> {
        let holes = self.preserve_holes(ctx);
        self.collect_items(
            ctx,
            Input::Slice(array, Span { start, limit }, holes),
            |b, ctx, item, _, _| {
                Ok(ArrayOutput::Item(match element {
                    Some(ty) => b.fit(ctx, item, ty)?,
                    None => item,
                }))
            },
        )
    }
}
