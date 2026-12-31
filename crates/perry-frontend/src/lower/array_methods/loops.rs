use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    /// Materialize holes as `undefined` when spreading a sparse array.
    pub(crate) fn dense_spread(&mut self, ctx: &mut Context, array: Value) -> Result<Value> {
        if !self.definitions.plan.flags.sparse_arrays() {
            return Ok(array);
        }
        let element = self.mir.array_element(ctx, array)?;
        let is_dense = self
            .mir
            .emit_value(perry_mir::ArrayIsDenseOp::new(ctx, array), ctx);
        self.choose(
            ctx,
            array.get_type(ctx),
            is_dense,
            |_, _| Ok(array),
            |b, ctx| {
                b.collect_items(
                    ctx,
                    Input::Array(array, Holes::Dense),
                    |b, ctx, item, _, _| b.fit(ctx, item, element).map(ArrayOutput::Item),
                )
            },
        )
    }

    /// View `array` with `undefined` elements when the `expected` element admits them, so its
    /// materialized holes read as `undefined` rather than throwing.
    pub(crate) fn admit_holes(
        &mut self,
        ctx: &mut Context,
        array: Value,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if !self.definitions.plan.flags.sparse_arrays()
            || !expected.is_some_and(|element| perry_mir::admits_undefined(ctx, element))
        {
            return Ok(array);
        }
        let element = self.mir.array_element(ctx, array)?;
        let element =
            crate::lower::carriers::admitting(ctx, element, perry_mir::Absence::Undefined);
        let target = ArrayType::get(ctx, element).into();
        self.fit(ctx, array, target)
    }

    pub(crate) fn array_value(
        &mut self,
        ctx: &mut Context,
        array: Value,
        index: Value,
    ) -> Result<Value> {
        if !self.definitions.plan.flags.sparse_arrays()
            || crate::lower::shapes::dict_entry_types(ctx, array.get_type(ctx)).is_some()
        {
            return self.element_at(ctx, array, index);
        }
        let op = ArrayGetOp::new(ctx, array, index).to_diag(ctx)?;
        Ok(self.mir.emit_value(op, ctx))
    }

    /// `array[index]` for an `f64` index the caller proved present and in bounds.
    pub(crate) fn element_at(
        &mut self,
        ctx: &mut Context,
        array: Value,
        index: Value,
    ) -> Result<Value> {
        let at = self.mir.emit_value(
            NumericCastOp::new(
                ctx,
                index,
                IntegerType::get(ctx, 32, Signedness::Signless).into(),
            ),
            ctx,
        );
        let op = ArrayAtOp::new(ctx, array, at).to_diag(ctx)?;
        Ok(self.mir.emit_value(op, ctx))
    }
    pub(crate) fn retain_array(
        &mut self,
        ctx: &mut Context,
        array: Value,
        keep: impl FnOnce(&mut Self, &mut Context, Value) -> Result<Value>,
    ) -> Result<Value> {
        let zero = self.mir.number(ctx, 0.0);
        let one = self.mir.number(ctx, 1.0);
        let write = self.mir.entry_slot(ctx, zero.get_type(ctx));
        self.mir.store(ctx, write, zero);
        let limit = self.mir.array_length(ctx, array);
        self.index_loop(ctx, "retain", zero, limit, |b, ctx, index, next, _| {
            let item = b.element_at(ctx, array, index)?;
            let keep = keep(b, ctx, item)?;
            let retained = b.mir.new_block(ctx, "retained");
            b.mir.branch(ctx, keep, retained, next);
            b.mir.switch_to(retained);
            let position = b.mir.load(ctx, write)?;
            b.mir.emit(ArraySetOp::new(ctx, array, position, item), ctx);
            let advanced = b.mir.binary(ctx, BinaryKind::Add, position, one);
            b.mir.store(ctx, write, advanced);
            Ok(())
        })?;
        let retained = self.mir.load(ctx, write)?;
        let integer = IntegerType::get(ctx, 32, Signedness::Signless).into();
        let length = self
            .mir
            .emit_value(NumericCastOp::new(ctx, retained, integer), ctx);
        self.mir.emit(ArrayTruncateOp::new(ctx, array, length), ctx);
        Ok(self.mir.compare(ctx, CompareKind::Lt, retained, limit))
    }
}
