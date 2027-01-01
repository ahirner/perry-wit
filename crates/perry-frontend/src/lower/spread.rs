//! Spreading arrays, strings and iterables into literals and calls.
use super::*;
use crate::lower::control_flow::ArrayOutput;
use perry_mir::StringType;

impl<'s> FunctionBuilder<'s, '_> {
    /// `[...text]` and `Array.from(text)`: one string per Unicode scalar value.
    pub(crate) fn string_characters(&mut self, text: Value) -> Value {
        let empty = self.mir.string(self.ctx, "");
        self.intrinsic(Intrinsic::StringSplit, vec![text, empty])
    }

    pub(super) fn spread_value(
        &mut self,
        source: &'s Expr,
        element: Option<TypeHandle>,
    ) -> Result<Value> {
        let val = self.spread_operand(source, element)?;
        self.spread_items(val, element)
    }

    pub(super) fn spread_operand(
        &mut self,
        source: &'s Expr,
        element: Option<TypeHandle>,
    ) -> Result<Value> {
        let expected = if matches!(source, Expr::Array(items, _) if items.is_empty()) {
            element.map(|element| ArrayType::get(self.ctx, element).into())
        } else {
            None
        };
        self.expression_with(source, expected)
    }

    pub(super) fn spread_items(
        &mut self,
        val: Value,
        element: Option<TypeHandle>,
    ) -> Result<Value> {
        let val = self.defined(val)?;
        let val_ty = val.get_type(self.ctx);
        if val_ty.deref(self.ctx).is::<StringType>() {
            return Ok(self.string_characters(val));
        }
        if let Some(array) = perry_mir::typed::<ArrayType>(self.ctx, val_ty)
            && !element.is_some_and(|ty| {
                ty.deref(self.ctx).is::<JsonType>() && array.deref(self.ctx).element() != ty
            })
        {
            let val = self.admit_holes(val, element)?;
            return self.dense_spread(val);
        }
        let input = self.iterable_input(val, element)?;
        self.collect_items(input, |b, item, _, _| {
            Ok(ArrayOutput::Item(if let Some(ty) = element {
                b.fit(item, ty)?
            } else {
                item
            }))
        })
    }

    /// `value` as an array of `element`: an array whose element cannot widen to it is copied,
    /// each element converted.
    pub(super) fn array_of(&mut self, value: Value, element: TypeHandle) -> Result<Value> {
        let ty = value.get_type(self.ctx);
        let target = ArrayType::get(self.ctx, element).into();
        if perry_mir::typed::<ArrayType>(self.ctx, ty)
            .is_some_and(|array| array.deref(self.ctx).element() != element)
            && !perry_mir::can_widen(self.ctx, ty, target)
        {
            use crate::lower::control_flow::Input;
            let holes = self.preserve_holes();
            self.collect_items(Input::Array(value, holes), |b, item, _, _| {
                b.fit(item, element).map(ArrayOutput::Item)
            })
        } else if ty.deref(self.ctx).is::<JsonType>() {
            self.decode_json(value, target)
        } else {
            self.fit(value, target)
        }
    }

    pub(super) fn array_spread(
        &mut self,
        items: &'s [perry_hir::ArrayElement],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if expected.is_some_and(|ty| present_type(self.ctx, ty).deref(self.ctx).is::<JsonType>()) {
            let json: TypeHandle = JsonType::get(self.ctx).into();
            let empty = self
                .mir
                .emit_value(ArrayNewOp::new(self.ctx, json, vec![]), self.ctx);
            let array = self.intrinsic(Intrinsic::JsonArrayConstruct, vec![empty]);
            let mut length = self.mir.number(self.ctx, 0.0);
            for item in items {
                let arg = match item {
                    perry_hir::ArrayElement::Expr(expr) => (expr, false),
                    perry_hir::ArrayElement::Spread(expr) => (expr, true),
                    perry_hir::ArrayElement::Hole => {
                        let one = self.mir.number(self.ctx, 1.0);
                        length = self.mir.binary(self.ctx, BinaryKind::Add, length, one);
                        let key = self.mir.string(self.ctx, "length");
                        let key = self.box_json(key)?;
                        let value = self.box_json(length)?;
                        let resolve = self.mir.boolean(self.ctx, false);
                        self.intrinsic(
                            Intrinsic::JsonPropertyWrite,
                            vec![array, key, value, resolve],
                        );
                        continue;
                    }
                };
                let segment = match self.array_argument(json, arg)? {
                    ArrayOutput::Items(items) => items,
                    ArrayOutput::Item(value) => self
                        .mir
                        .emit_value(ArrayNewOp::new(self.ctx, json, vec![value]), self.ctx),
                };
                length = self.intrinsic(Intrinsic::JsonArrayPush, vec![array, segment]);
            }
            return Ok(array);
        }
        let element = expected
            .and_then(|ty| perry_mir::typed::<ArrayType>(self.ctx, present_type(self.ctx, ty)))
            .map(|array| array.deref(self.ctx).element())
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
                            .emit_value(ArrayNewOp::new(self.ctx, element, vec![]), self.ctx)
                    });
                    let end = self.mir.array_length(self.ctx, array);
                    self.mir
                        .emit(perry_mir::ArrayHoleOp::new(self.ctx, array, end), self.ctx);
                    continue;
                }
            };
            let segment = match self.array_argument(element, arg)? {
                ArrayOutput::Items(items) => items,
                ArrayOutput::Item(value) => self
                    .mir
                    .emit_value(ArrayNewOp::new(self.ctx, element, vec![value]), self.ctx),
            };
            let sources = result.into_iter().chain([segment]).collect();
            result = Some(
                self.mir
                    .emit_value(ConcatOp::from_sources(self.ctx, sources), self.ctx),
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
        args: Arguments<'s>,
        hint: TypeHandle,
        mut on_value: impl FnMut(&mut Self, Value) -> Result<()>,
    ) -> Result<()> {
        for (expression, spread) in Arguments::expand(args) {
            if !spread {
                let value = self.expression(expression)?;
                on_value(self, value)?;
            } else {
                let source = self.spread_value(expression, Some(hint))?;
                let limit = self.mir.array_length(self.ctx, source);
                let zero = self.mir.number(self.ctx, 0.0);
                self.index_loop("spread", zero, limit, |b, current, _, _| {
                    let value = b.element_at(source, current)?;
                    on_value(b, value)
                })?;
            }
        }
        Ok(())
    }

    pub(super) fn array_argument(
        &mut self,
        element: TypeHandle,
        (expr, spread): (&'s Expr, bool),
    ) -> Result<ArrayOutput> {
        if spread {
            let items = self.spread_value(expr, Some(element))?;
            Ok(ArrayOutput::Items(self.array_of(items, element)?))
        } else {
            Ok(ArrayOutput::Item(self.coerced_operand(expr, element)?))
        }
    }
}
