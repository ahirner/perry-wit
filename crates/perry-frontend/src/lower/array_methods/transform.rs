use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    /// `Array.from(source, mapFn?, thisArg?)`. A callback that reads `this` is rejected where it
    /// is lowered, so `thisArg` is only evaluated.
    pub(crate) fn array_from(
        &mut self,
        ctx: &mut Context,
        source: &'s Expr,
        map_fn: Option<&'s Expr>,
        this: Option<&'s Expr>,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let map_fn = map_fn.filter(|f| !matches!(f, Expr::Undefined));
        let src_val = self.expression(ctx, source)?;
        let map_fn = map_fn
            .map(|expr| self.prepare_callback(ctx, expr))
            .transpose()?;
        if let Some(this) = this {
            self.effect(ctx, this)?;
        }
        let src_val = self.defined(ctx, src_val)?;
        let is_string = src_val.get_type(ctx).deref(ctx).is::<StringType>();
        let src_val = if is_string {
            let characters = self.string_characters(ctx, src_val);
            if map_fn.is_none() {
                return Ok(characters);
            }
            characters
        } else {
            src_val
        };
        let src_ty = src_val.get_type(ctx);
        let expected_elem = expected
            .and_then(|ty| perry_mir::typed::<ArrayType>(ctx, ty))
            .map(|array| array.deref(ctx).element());
        let input = if src_ty.deref(ctx).is::<JsonType>() {
            Input::Dynamic(self.dynamic_input(ctx, src_val, true)?)
        } else if src_ty.deref(ctx).is::<BytesType>() {
            Input::Bytes(src_val)
        } else if self.shapes.iterable_record(ctx, src_ty)
            || perry_mir::typed::<ArrayType>(ctx, src_ty).is_some()
        {
            if map_fn.is_none() && src_ty.deref(ctx).is::<ArrayType>() {
                let src_val = self.admit_holes(ctx, src_val, expected_elem)?;
                return self.without_holes(ctx, src_val, Holes::Dense, true);
            }
            Input::Collection(src_val)
        } else if let Some(rec) = perry_mir::typed::<RecordType>(ctx, src_ty)
            && !rec.deref(ctx).is_tuple()
            && rec.deref(ctx).field("length").is_some()
        {
            let op = FieldGetOp::new(ctx, src_val, "length".to_string()).to_diag(ctx)?;
            let raw_len = self.field_read(ctx, op)?;
            let raw_len = self.arithmetic(ctx, raw_len)?;
            let len_trunc = self.integer_or_infinity(ctx, raw_len)?;
            let zero = self.number(ctx, 0.0);
            Input::UndefinedCount(self.intrinsic(ctx, Intrinsic::MathMax, vec![len_trunc, zero]))
        } else {
            bail_unsupported!(
                "Array.from source must be a string, array, byte array, Set, Map, or {{ length }} object"
            );
        };
        let expected_elem = expected_elem.filter(|_| matches!(input, Input::UndefinedCount(_)));
        let mapper = map_fn.map(|callback| (callback, self.callback_ordinal(ctx)));
        self.collect_items(ctx, input, |b, ctx, item, _, _| {
            let item = if let Some((callback, index)) = mapper {
                b.indexed_callback(ctx, callback, index, item)?
            } else {
                item
            };
            let item = match expected_elem {
                Some(ty) => b.fit(ctx, item, ty)?,
                None => item,
            };
            Ok(ArrayOutput::Item(item))
        })
    }
}
