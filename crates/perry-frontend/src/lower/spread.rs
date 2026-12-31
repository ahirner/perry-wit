//! Spreading arrays, strings and iterables into literals and calls.
use super::*;
use crate::lower::control_flow::ArrayOutput;
use perry_mir::StringType;

impl<'s> FunctionBuilder<'s, '_> {
    /// `[...text]` and `Array.from(text)`: one string per Unicode scalar value.
    pub(crate) fn string_characters(&mut self, ctx: &mut Context, text: Value) -> Value {
        let empty = self.mir.string(ctx, "");
        self.intrinsic(ctx, Intrinsic::StringSplit, vec![text, empty])
    }

    pub(super) fn spread_value(
        &mut self,
        ctx: &mut Context,
        source: &'s Expr,
        element: Option<TypeHandle>,
    ) -> Result<Value> {
        let val = self.spread_operand(ctx, source, element)?;
        self.spread_items(ctx, val, element)
    }

    pub(super) fn spread_operand(
        &mut self,
        ctx: &mut Context,
        source: &'s Expr,
        element: Option<TypeHandle>,
    ) -> Result<Value> {
        let expected = if matches!(source, Expr::Array(items, _) if items.is_empty()) {
            element.map(|element| ArrayType::get(ctx, element).into())
        } else {
            None
        };
        self.expression_with(ctx, source, expected)
    }

    pub(super) fn spread_items(
        &mut self,
        ctx: &mut Context,
        val: Value,
        element: Option<TypeHandle>,
    ) -> Result<Value> {
        let val = self.defined(ctx, val)?;
        let val_ty = val.get_type(ctx);
        if val_ty.deref(ctx).is::<StringType>() {
            return Ok(self.string_characters(ctx, val));
        }
        if let Some(array) = perry_mir::typed::<ArrayType>(ctx, val_ty)
            && !element.is_some_and(|ty| {
                ty.deref(ctx).is::<JsonType>() && array.deref(ctx).element() != ty
            })
        {
            let val = self.admit_holes(ctx, val, element)?;
            return self.dense_spread(ctx, val);
        }
        let input = self.iterable_input(ctx, val, element)?;
        self.collect_items(ctx, input, |b, ctx, item, _, _| {
            Ok(ArrayOutput::Item(if let Some(ty) = element {
                b.fit(ctx, item, ty)?
            } else {
                item
            }))
        })
    }

    /// `value` as an array of `element`: an array whose element cannot widen to it is copied,
    /// each element converted.
    pub(super) fn array_of(
        &mut self,
        ctx: &mut Context,
        value: Value,
        element: TypeHandle,
    ) -> Result<Value> {
        let ty = value.get_type(ctx);
        let target = ArrayType::get(ctx, element).into();
        if perry_mir::typed::<ArrayType>(ctx, ty)
            .is_some_and(|array| array.deref(ctx).element() != element)
            && !perry_mir::can_widen(ctx, ty, target)
        {
            use crate::lower::control_flow::Input;
            let holes = self.preserve_holes(ctx);
            self.collect_items(ctx, Input::Array(value, holes), |b, ctx, item, _, _| {
                b.fit(ctx, item, element).map(ArrayOutput::Item)
            })
        } else if ty.deref(ctx).is::<JsonType>() {
            self.decode_json(ctx, value, target)
        } else {
            self.fit(ctx, value, target)
        }
    }

    pub(super) fn array_spread(
        &mut self,
        ctx: &mut Context,
        items: &'s [perry_hir::ArrayElement],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if expected.is_some_and(|ty| present_type(ctx, ty).deref(ctx).is::<JsonType>()) {
            let json: TypeHandle = JsonType::get(ctx).into();
            let empty = self.mir.emit_value(ArrayNewOp::new(ctx, json, vec![]), ctx);
            let array = self.intrinsic(ctx, Intrinsic::JsonArrayConstruct, vec![empty]);
            let mut length = self.mir.number(ctx, 0.0);
            for item in items {
                let arg = match item {
                    perry_hir::ArrayElement::Expr(expr) => (expr, false),
                    perry_hir::ArrayElement::Spread(expr) => (expr, true),
                    perry_hir::ArrayElement::Hole => {
                        let one = self.mir.number(ctx, 1.0);
                        length = self.mir.binary(ctx, BinaryKind::Add, length, one);
                        let key = self.mir.string(ctx, "length");
                        let key = self.box_json(ctx, key)?;
                        let value = self.box_json(ctx, length)?;
                        let resolve = self.mir.boolean(ctx, false);
                        self.intrinsic(
                            ctx,
                            Intrinsic::JsonPropertyWrite,
                            vec![array, key, value, resolve],
                        );
                        continue;
                    }
                };
                let segment = match self.array_argument(ctx, json, arg)? {
                    ArrayOutput::Items(items) => items,
                    ArrayOutput::Item(value) => self
                        .mir
                        .emit_value(ArrayNewOp::new(ctx, json, vec![value]), ctx),
                };
                length = self.intrinsic(ctx, Intrinsic::JsonArrayPush, vec![array, segment]);
            }
            return Ok(array);
        }
        let element = expected
            .and_then(|ty| perry_mir::typed::<ArrayType>(ctx, present_type(ctx, ty)))
            .map(|array| array.deref(ctx).element())
            .ok_or_else(|| {
                Diagnostic::new(
                    codes::MISSING_TYPE_ANNOTATION,
                    "array spread needs an element type",
                )
            })?;
        let mut result = None;
        for item in items {
            let arg = match item {
                perry_hir::ArrayElement::Expr(expr) => (expr, false),
                perry_hir::ArrayElement::Spread(expr) => (expr, true),
                perry_hir::ArrayElement::Hole => {
                    let array = *result.get_or_insert_with(|| {
                        self.mir
                            .emit_value(ArrayNewOp::new(ctx, element, vec![]), ctx)
                    });
                    let end = self.mir.array_length(ctx, array);
                    self.mir
                        .emit(perry_mir::ArrayHoleOp::new(ctx, array, end), ctx);
                    continue;
                }
            };
            let segment = match self.array_argument(ctx, element, arg)? {
                ArrayOutput::Items(items) => items,
                ArrayOutput::Item(value) => self
                    .mir
                    .emit_value(ArrayNewOp::new(ctx, element, vec![value]), ctx),
            };
            let sources = result.into_iter().chain([segment]).collect();
            result = Some(
                self.mir
                    .emit_value(ConcatOp::from_sources(ctx, sources), ctx),
            );
        }
        result.ok_or_else(|| {
            diag!(
                codes::MISSING_TYPE_ANNOTATION,
                "an empty spread array needs an element type"
            )
        })
    }

    pub(super) fn for_each_spread_arg(
        &mut self,
        ctx: &mut Context,
        args: Arguments<'s>,
        hint: TypeHandle,
        mut on_value: impl FnMut(&mut Self, &mut Context, Value) -> Result<()>,
    ) -> Result<()> {
        for (expression, spread) in Arguments::expand(args) {
            if !spread {
                let value = self.expression(ctx, expression)?;
                on_value(self, ctx, value)?;
            } else {
                let source = self.spread_value(ctx, expression, Some(hint))?;
                let limit = self.mir.array_length(ctx, source);
                let zero = self.mir.number(ctx, 0.0);
                self.index_loop(ctx, "spread", zero, limit, |b, ctx, current, _, _| {
                    let value = b.element_at(ctx, source, current)?;
                    on_value(b, ctx, value)
                })?;
            }
        }
        Ok(())
    }

    pub(super) fn array_argument(
        &mut self,
        ctx: &mut Context,
        element: TypeHandle,
        (expr, spread): (&'s Expr, bool),
    ) -> Result<ArrayOutput> {
        if spread {
            let items = self.spread_value(ctx, expr, Some(element))?;
            Ok(ArrayOutput::Items(self.array_of(ctx, items, element)?))
        } else {
            Ok(ArrayOutput::Item(self.coerced_operand(ctx, expr, element)?))
        }
    }
}
