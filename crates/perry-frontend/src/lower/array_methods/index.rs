use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    pub(crate) fn slice_between(
        &mut self,
        array: Value,
        start: Value,
        limit: Value,
        element: Option<TypeHandle>,
    ) -> Result<Value> {
        let holes = self.preserve_holes();
        self.collect_items(
            Input::Slice(array, Span { start, limit }, holes),
            |b, item, _, _| {
                Ok(ArrayOutput::Item(match element {
                    Some(ty) => b.fit(item, ty)?,
                    None => item,
                }))
            },
        )
    }
}
