use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    /// Materialize holes as `undefined` when spreading a sparse array.
    pub(crate) fn dense_spread(&mut self, array: Value) -> Result<Value> {
        if !self.definitions.plan.flags.sparse_arrays() {
            return Ok(array);
        }
        let element = self.mir.array_element(self.ctx, array)?;
        let is_dense = self
            .mir
            .emit_value(perry_mir::ArrayIsDenseOp::new(self.ctx, array), self.ctx);
        self.choose(
            array.get_type(self.ctx),
            is_dense,
            |_| Ok(array),
            |b| {
                b.collect_items(Input::Array(array, Holes::Dense), |b, item, _, _| {
                    b.fit(item, element).map(ArrayOutput::Item)
                })
            },
        )
    }

    /// View `array` with `undefined` elements when the `expected` element admits them, so its
    /// materialized holes read as `undefined` rather than throwing.
    pub(crate) fn admit_holes(
        &mut self,
        array: Value,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if !self.definitions.plan.flags.sparse_arrays()
            || !expected.is_some_and(|element| perry_mir::admits_undefined(self.ctx, element))
        {
            return Ok(array);
        }
        let element = self.mir.array_element(self.ctx, array)?;
        let element =
            crate::lower::carriers::admitting(self.ctx, element, perry_mir::Absence::Undefined);
        let target = ArrayType::get(self.ctx, element).into();
        self.fit(array, target)
    }

    pub(crate) fn array_value(&mut self, array: Value, index: Value) -> Result<Value> {
        if !self.definitions.plan.flags.sparse_arrays()
            || crate::lower::shapes::dict_entry_types(self.ctx, array.get_type(self.ctx)).is_some()
        {
            return self.element_at(array, index);
        }
        let op = ArrayGetOp::new(self.ctx, array, index).to_diag(self.ctx)?;
        Ok(self.mir.emit_value(op, self.ctx))
    }

    /// `array[index]` for an `f64` index the caller proved present and in bounds.
    pub(crate) fn element_at(&mut self, array: Value, index: Value) -> Result<Value> {
        let at = self.mir.emit_value(
            NumericCastOp::new(
                self.ctx,
                index,
                IntegerType::get(self.ctx, 32, Signedness::Signless).into(),
            ),
            self.ctx,
        );
        let op = ArrayAtOp::new(self.ctx, array, at).to_diag(self.ctx)?;
        Ok(self.mir.emit_value(op, self.ctx))
    }
    pub(crate) fn retain_array(
        &mut self,
        array: Value,
        keep: impl FnOnce(&mut Self, Value) -> Result<Value>,
    ) -> Result<Value> {
        let zero = self.mir.number(self.ctx, 0.0);
        let one = self.mir.number(self.ctx, 1.0);
        let write = self.mir.entry_slot(self.ctx, zero.get_type(self.ctx));
        self.mir.store(self.ctx, write, zero);
        let limit = self.mir.array_length(self.ctx, array);
        self.index_loop("retain", zero, limit, |b, index, next, _| {
            let item = b.element_at(array, index)?;
            let keep = keep(b, item)?;
            let retained = b.mir.new_block(b.ctx, "retained");
            b.mir.branch(b.ctx, keep, retained, next);
            b.mir.switch_to(retained);
            let position = b.mir.load(b.ctx, write)?;
            b.mir
                .emit(ArraySetOp::new(b.ctx, array, position, item), b.ctx);
            let advanced = b.mir.binary(b.ctx, BinaryKind::Add, position, one);
            b.mir.store(b.ctx, write, advanced);
            Ok(())
        })?;
        let retained = self.mir.load(self.ctx, write)?;
        let integer = IntegerType::get(self.ctx, 32, Signedness::Signless).into();
        let length = self
            .mir
            .emit_value(NumericCastOp::new(self.ctx, retained, integer), self.ctx);
        self.mir
            .emit(ArrayTruncateOp::new(self.ctx, array, length), self.ctx);
        Ok(self.mir.compare(self.ctx, CompareKind::Lt, retained, limit))
    }
}
