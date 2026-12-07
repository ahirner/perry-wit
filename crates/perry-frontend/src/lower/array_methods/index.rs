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

    fn normalize_slice_bound(
        &mut self,
        ctx: &mut Context,
        bound: Value,
        len: Value,
    ) -> Result<Value> {
        let bound = self.require_number(ctx, bound)?;
        let relative = self.resolve_relative_index(ctx, bound, len)?;
        let zero = self.number(ctx, 0.0);
        let start = self.intrinsic(ctx, Intrinsic::MathMax, vec![relative, zero]);
        Ok(self.intrinsic(ctx, Intrinsic::MathMin, vec![start, len]))
    }

    /// `array.slice(start?, end?)`.
    pub(crate) fn array_slice(
        &mut self,
        ctx: &mut Context,
        array: Value,
        start: Option<&'s Expr>,
        end: Option<&'s Expr>,
    ) -> Result<Value> {
        let array = self.defined(ctx, array)?;
        self.array_element(ctx, array)?;
        let start = self.number_or(ctx, start, 0.0)?;
        let end = match end {
            None | Some(Expr::Undefined) => None,
            Some(expr) => Some(self.expression(ctx, expr)?),
        };
        let len = self.array_length(ctx, array);
        let norm_start = self.normalize_slice_bound(ctx, start, len)?;
        let norm_end = match end {
            None => len,
            Some(end) if self.is_optional(ctx, end) => {
                let undefined = self.emit_value(IsUndefinedOp::new(ctx, end), ctx);
                self.choose(
                    ctx,
                    len.get_type(ctx),
                    undefined,
                    |_, _| Ok(len),
                    |b, ctx| b.normalize_slice_bound(ctx, end, len),
                )?
            }
            Some(end) => self.normalize_slice_bound(ctx, end, len)?,
        };
        self.slice_between(ctx, array, norm_start, norm_end, None)
    }

    pub(crate) fn array_splice(
        &mut self,
        ctx: &mut Context,
        array: Value,
        args: &'s [Expr],
    ) -> Result<Value> {
        let start = self.number_or(ctx, args.first(), 0.0)?;
        let count = args
            .get(1)
            .map(|expr| self.number_or(ctx, Some(expr), 0.0))
            .transpose()?;
        let items = self.array_literal(
            ctx,
            args.get(2..).unwrap_or_default(),
            Some(array.get_type(ctx)),
        )?;
        let length = self.array_length(ctx, array);
        let start = self.normalize_slice_bound(ctx, start, length)?;
        let end = if let Some(count) = count {
            let zero = self.number(ctx, 0.0);
            let count = self.integer_or_infinity(ctx, count)?;
            let count = self.intrinsic(ctx, Intrinsic::MathMax, vec![zero, count]);
            let end = self.binary(ctx, BinaryKind::Add, start, count);
            self.intrinsic(ctx, Intrinsic::MathMin, vec![end, length])
        } else if args.is_empty() {
            start
        } else {
            length
        };
        let removed = self.slice_between(ctx, array, start, end, None)?;
        let tail = self.slice_between(ctx, array, end, length, None)?;
        let index = IntegerType::get(ctx, 32, Signedness::Signless).into();
        let new_length = self.emit_value(NumericCastOp::new(ctx, start, index), ctx);
        self.emit(ArrayTruncateOp::new(ctx, array, new_length), ctx);
        for part in [items, tail] {
            self.emit(perry_mir::ArrayExtendOp::new(ctx, array, part), ctx);
        }
        Ok(removed)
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
            Input::Slice(
                array,
                Span {
                    start,
                    limit,
                    direction: Direction::Forward,
                },
                holes,
            ),
            |b, ctx, item, _, _| {
                Ok(ArrayOutput::Item(match element {
                    Some(ty) => b.fit(ctx, item, ty)?,
                    None => item,
                }))
            },
        )
    }

    pub(super) fn resolve_relative_index(
        &mut self,
        ctx: &mut Context,
        raw_idx: Value,
        len: Value,
    ) -> Result<Value> {
        let idx = self.integer_or_infinity(ctx, raw_idx)?;
        let zero = self.number(ctx, 0.0);
        let is_neg = self.compare(ctx, CompareKind::Lt, idx, zero);
        let num_ty = FP64Type::get(ctx).into();
        self.choose(
            ctx,
            num_ty,
            is_neg,
            |b, ctx| Ok(b.binary(ctx, BinaryKind::Add, len, idx)),
            |_, _| Ok(idx),
        )
    }

    fn resolve_checked_index(
        &mut self,
        ctx: &mut Context,
        raw_idx: Value,
        len: Value,
    ) -> Result<(Value, Value)> {
        let resolved_idx = self.resolve_relative_index(ctx, raw_idx, len)?;
        let zero = self.number(ctx, 0.0);
        let ge_zero = self.compare(ctx, CompareKind::Ge, resolved_idx, zero);
        let lt_len = self.compare(ctx, CompareKind::Lt, resolved_idx, len);
        let in_bounds = self.choose(
            ctx,
            ge_zero.get_type(ctx),
            ge_zero,
            |_, _| Ok(lt_len),
            |b, ctx| Ok(b.boolean(ctx, false)),
        )?;
        Ok((resolved_idx, in_bounds))
    }

    /// `array.at(index?)`.
    pub(crate) fn array_at(
        &mut self,
        ctx: &mut Context,
        array: Value,
        index: Option<&'s Expr>,
    ) -> Result<Value> {
        let array = self.defined(ctx, array)?;
        let index = self.number_or(ctx, index, 0.0)?;
        let length = self.array_length(ctx, array);
        let position = self.resolve_relative_index(ctx, index, length)?;
        let get = ArrayGetOp::new(ctx, array, position).to_diag(ctx)?;
        Ok(self.emit_value(get, ctx))
    }

    pub(crate) fn array_take(
        &mut self,
        ctx: &mut Context,
        array: Value,
        first: bool,
    ) -> Result<Value> {
        let array = self.defined(ctx, array)?;
        let element = self.array_element(ctx, array)?;
        let opt_ty = crate::lower::coerce::admitting(ctx, element, perry_mir::Absence::Undefined);
        let len = self.array_length(ctx, array);
        let zero = self.number(ctx, 0.0);
        let has_elems = self.compare(ctx, CompareKind::Gt, len, zero);
        self.choose(
            ctx,
            opt_ty,
            has_elems,
            |b, ctx| {
                let one = b.number(ctx, 1.0);
                let last_idx = b.binary(ctx, BinaryKind::Sub, len, one);
                let item = b.array_value(ctx, array, if first { zero } else { last_idx })?;
                let tail = first
                    .then(|| b.slice_between(ctx, array, one, len, None))
                    .transpose()?;
                let u32_ty = IntegerType::get(ctx, 32, Signedness::Signless).into();
                let new_len = b.emit_value(
                    NumericCastOp::new(ctx, if first { zero } else { last_idx }, u32_ty),
                    ctx,
                );
                b.emit(ArrayTruncateOp::new(ctx, array, new_len), ctx);
                if let Some(tail) = tail {
                    b.emit(perry_mir::ArrayExtendOp::new(ctx, array, tail), ctx);
                }
                b.fit(ctx, item, opt_ty)
            },
            |b, ctx| Ok(b.emit_value(UndefinedOp::with_type(ctx, opt_ty), ctx)),
        )
    }

    /// `array.with(index, value)`.
    pub(crate) fn array_with(
        &mut self,
        ctx: &mut Context,
        array: Value,
        index: &'s Expr,
        value: &'s Expr,
    ) -> Result<Value> {
        let array = self.defined(ctx, array)?;
        let elem_ty = self.array_element(ctx, array)?;
        let raw_idx = self.number_operand(ctx, index)?;
        let val = self.coerced_operand(ctx, value, elem_ty)?;
        let len = self.array_length(ctx, array);
        let (resolved_idx, in_bounds) = self.resolve_checked_index(ctx, raw_idx, len)?;
        let ok_b = self.new_block(ctx, "with_ok");
        let err_b = self.new_block(ctx, "with_err");
        self.branch(ctx, in_bounds, ok_b, err_b);
        self.switch_to(err_b);
        self.raise_error(
            ctx,
            ErrorKind::RangeError,
            "Invalid index for Array.prototype.with",
        );
        self.switch_to(ok_b);
        let cloned = self.without_holes(ctx, array, Holes::Dense, true)?;
        self.emit(ArraySetOp::new(ctx, cloned, resolved_idx, val), ctx);
        Ok(cloned)
    }
}
