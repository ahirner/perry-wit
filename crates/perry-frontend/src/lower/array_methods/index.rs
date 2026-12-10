use super::*;

impl<'s> FunctionBuilder<'s, '_> {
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
