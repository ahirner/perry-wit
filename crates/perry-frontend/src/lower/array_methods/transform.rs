use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    /// Lower `array.map(callback)` or `array.filter(callback)` (when `filter` is true),
    /// expanding the callback inline once with `(item, index, array)`.
    pub(crate) fn array_transform(
        &mut self,
        ctx: &mut Context,
        array: Value,
        callback: &'s Expr,
        transform: Transform,
    ) -> Result<Value> {
        let callback = self.prepare_callback(ctx, callback)?;
        self.transform_values(ctx, array, callback, transform)
    }

    pub(in crate::lower) fn transform_values(
        &mut self,
        ctx: &mut Context,
        receiver: Value,
        callback: crate::lower::callable::Callback<'s>,
        transform: Transform,
    ) -> Result<Value> {
        let array = self.array_receiver(ctx, receiver)?;
        let holes = match transform {
            Transform::Map => self.preserve_holes(ctx),
            Transform::Filter | Transform::FlatMap => Holes::Skip,
        };
        self.collect_items(
            ctx,
            Input::Array(array, holes),
            |b, ctx, item, current, next| {
                let mapped =
                    b.array_callback(ctx, callback, &Pair(current, item).callback_args(receiver))?;
                Ok(match transform {
                    Transform::Map => ArrayOutput::Item(mapped),
                    Transform::FlatMap => {
                        let mapped = b.defined(ctx, mapped)?;
                        ArrayOutput::Items(b.without_holes(ctx, mapped, Holes::Skip, false)?)
                    }
                    Transform::Filter => {
                        let keep = b.truthy(ctx, mapped)?;
                        let push = b.new_block(ctx, "array_keep");
                        b.branch(ctx, keep, push, next);
                        b.switch_to(push);
                        ArrayOutput::Item(item)
                    }
                })
            },
        )
    }

    /// `array.reduce(callback, initial?)` or `array.reduceRight(callback, initial?)`.
    pub(crate) fn array_reduce(
        &mut self,
        ctx: &mut Context,
        array: Value,
        callback: &'s Expr,
        initial: Option<&'s Expr>,
        direction: Direction,
    ) -> Result<Value> {
        let array = self.array_receiver(ctx, array)?;
        let callback = self.prepare_callback(ctx, callback)?;
        let initial = initial
            .map(|expr| self.expression_with(ctx, expr, callback.first_parameter()))
            .transpose()?;
        let len = self.array_length(ctx, array);
        let zero = self.number(ctx, 0.0);
        let one = self.number(ctx, 1.0);
        let (seed, start_step) = if let Some(value) = initial {
            (value, zero)
        } else {
            let step = if self.shapes.specialization.sparse_arrays {
                self.find_item(
                    ctx,
                    Input::UndefinedCount(len),
                    |_, _| Ok(len),
                    |b, ctx, _, step| {
                        let index = direction.index(b, ctx, len, step);
                        Ok(b.emit_value(perry_mir::ArrayPresentOp::new(ctx, array, index), ctx))
                    },
                    |_, _, _, step| Ok(step),
                )?
            } else {
                zero
            };
            let empty = self.compare(ctx, CompareKind::Ge, step, len);
            let nonempty = self.enter_case(ctx, empty);
            self.raise_error(
                ctx,
                ErrorKind::TypeError,
                "Reduce of empty array with no initial value",
            );
            self.switch_to(nonempty);
            let index = direction.index(self, ctx, len, step);
            let item = self.element_at(ctx, array, index)?;
            (item, self.binary(ctx, BinaryKind::Add, step, one))
        };
        let acc_ty = seed.get_type(ctx);
        let acc_slot = self.entry_slot(ctx, acc_ty);
        self.store(ctx, acc_slot, seed);
        self.iterate(
            ctx,
            Input::Slice(
                array,
                Span {
                    start: start_step,
                    limit: len,
                    direction,
                },
                Holes::Skip,
            ),
            |b, ctx, item, current, _, _| {
                let item = item.into_value(b, ctx)?;
                let acc = b.load(ctx, acc_slot)?;
                let next_acc =
                    b.array_callback(ctx, callback, &Pair(current, item).reducer_args(array, acc))?;
                let fitted = b.fit(ctx, next_acc, acc_ty)?;
                b.store(ctx, acc_slot, fitted);
                Ok(())
            },
        )?;
        self.load(ctx, acc_slot)
    }

    /// `array.flat(depth?)`.
    pub(crate) fn array_flat(
        &mut self,
        ctx: &mut Context,
        array: Value,
        depth: Option<&'s Expr>,
    ) -> Result<Value> {
        let array = self.defined(ctx, array)?;
        let outer_elem_ty = self.array_element(ctx, array)?;
        let depth_num = match depth {
            None | Some(Expr::Undefined) => 1,
            Some(Expr::Number(n)) if *n <= 0.0 => 0,
            Some(Expr::Number(n)) if (*n as i32) == 1 => 1,
            Some(Expr::Integer(n)) if *n <= 0 => 0,
            Some(Expr::Integer(1)) => 1,
            _ => {
                bail_unsupported!("array.flat requires a constant depth of 0 or 1 in typed arrays")
            }
        };
        let nested = perry_mir::typed::<ArrayType>(ctx, present_type(ctx, outer_elem_ty));
        let Some(inner) = nested.filter(|_| depth_num == 1) else {
            return self.without_holes(ctx, array, Holes::Skip, true);
        };
        let inner = inner.deref(ctx).element();
        // Absent elements are kept as items, so `(T[] | undefined)[]` flattens to `(T | undefined)[]`.
        let states = absence(ctx, outer_elem_ty);
        let element = states.map_or(inner, |states| {
            crate::lower::coerce::admitting(ctx, inner, states)
        });
        let target = ArrayType::get(ctx, element).into();
        self.collect_items(
            ctx,
            Input::Array(array, Holes::Skip),
            |b, ctx, item, _, _| {
                let Some(states) = states else {
                    return Ok(ArrayOutput::Items(b.without_holes(
                        ctx,
                        item,
                        Holes::Skip,
                        false,
                    )?));
                };
                let absent = |null: bool| {
                    move |b: &mut Self, ctx: &mut Context| {
                        let value = if null && states.admits_null() {
                            b.emit_value(NullOp::new(ctx, element), ctx)
                        } else {
                            b.emit_value(UndefinedOp::with_type(ctx, element), ctx)
                        };
                        Ok(b.emit_value(ArrayNewOp::new(ctx, element, vec![value]), ctx))
                    }
                };
                let items = b.match_optional(
                    ctx,
                    item,
                    target,
                    absent(false),
                    absent(true),
                    |b, ctx, items| {
                        let items = b.without_holes(ctx, items, Holes::Skip, false)?;
                        b.fit(ctx, items, target)
                    },
                )?;
                Ok(ArrayOutput::Items(items))
            },
        )
    }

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
