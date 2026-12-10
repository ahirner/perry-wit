//! Array and string spread and `concat` lowering.
use super::*;
use crate::lower::control_flow::{ArrayOutput, Holes};
use perry_mir::{ArrayExtendOp, StringType};

impl<'s> FunctionBuilder<'s, '_> {
    /// `[...text]` and `Array.from(text)`: one string per Unicode scalar value.
    pub(crate) fn string_characters(&mut self, ctx: &mut Context, text: Value) -> Value {
        let empty = self.string(ctx, "");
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
        let val_ty = optional_value(ctx, val.get_type(ctx)).unwrap_or_else(|| val.get_type(ctx));
        if val_ty.deref(ctx).is::<StringType>() {
            let val = self.defined(ctx, val)?;
            return Ok(self.string_characters(ctx, val));
        }
        let convert = perry_mir::typed::<ArrayType>(ctx, val_ty).is_some_and(|a| {
            element.is_some_and(|ty| ty.deref(ctx).is::<JsonType>() && a.deref(ctx).element() != ty)
        });
        if val_ty.deref(ctx).is::<JsonType>()
            || val_ty.deref(ctx).is::<BytesType>()
            || self.shapes.iterable_record(ctx, val_ty)
            || convert
        {
            let val = self.defined(ctx, val)?;
            let input = self.iterable_input(ctx, val)?;
            return self.collect_items(ctx, input, |b, ctx, item, _, _| {
                Ok(ArrayOutput::Item(if let Some(ty) = element {
                    b.fit(ctx, item, ty)?
                } else {
                    item
                }))
            });
        }
        let val = self.admit_holes(ctx, val, element)?;
        self.without_holes(ctx, val, Holes::Dense, false)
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
                        self.emit_value(ArrayNewOp::new(ctx, element, vec![]), ctx)
                    });
                    let end = self.array_length(ctx, array);
                    self.emit(perry_mir::ArrayHoleOp::new(ctx, array, end), ctx);
                    continue;
                }
            };
            let segment = match self.array_argument(ctx, element, arg)? {
                ArrayOutput::Items(items) => items,
                ArrayOutput::Item(value) => {
                    self.emit_value(ArrayNewOp::new(ctx, element, vec![value]), ctx)
                }
            };
            let sources = result.into_iter().chain([segment]).collect();
            result = Some(self.emit_value(ConcatOp::from_sources(ctx, sources), ctx));
        }
        result.ok_or_else(|| {
            diag!(
                codes::MISSING_TYPE_ANNOTATION,
                "an empty spread array needs an element type"
            )
        })
    }

    /// `array.push(…)` with spread arguments: all values are collected before the receiver
    /// grows, so spreading the receiver into itself appends its original elements.
    pub(super) fn array_push_spread(
        &mut self,
        ctx: &mut Context,
        callee: &'s Expr,
        args: &'s [perry_hir::CallArg],
    ) -> Result<Value> {
        if let Expr::FuncRef(id) = callee {
            let signature = self.signature(*id)?;
            let result = self.invoke_arguments(
                ctx,
                signature,
                std::iter::empty(),
                Arguments::Spread(args),
                None,
            )?;
            return result.map_or_else(|| self.absent_literal(ctx, false, None), Ok);
        }
        let Expr::PropertyGet {
            object, property, ..
        } = callee
        else {
            bail_unsupported!("spread calls require a dense array push receiver")
        };
        let method_name = property.as_str();
        if matches!(method_name, "max" | "min") {
            return self.math_extremum(ctx, method_name == "max", Arguments::Spread(args));
        }
        ensure_unsupported!(
            method_name == "push",
            "spread calls are supported for dense array push"
        );
        let receiver = self.defined_operand(ctx, object)?;
        ensure_unsupported!(
            kind(ctx, receiver)? == Kind::Array,
            "push requires a dense array receiver"
        );
        let element = self.array_element(ctx, receiver)?;
        let values = self.emit_value(ArrayNewOp::new(ctx, element, vec![]), ctx);
        for arg in Arguments::Spread(args) {
            self.array_argument(ctx, element, arg)?
                .append_to(self, ctx, values);
        }
        self.emit(ArrayExtendOp::new(ctx, receiver, values), ctx);
        Ok(self.array_length(ctx, receiver))
    }

    pub(super) fn math_extremum(
        &mut self,
        ctx: &mut Context,
        maximum: bool,
        args: Arguments<'s>,
    ) -> Result<Value> {
        let (init, op) = if maximum {
            (f64::NEG_INFINITY, Intrinsic::MathMax)
        } else {
            (f64::INFINITY, Intrinsic::MathMin)
        };
        let init = self.number(ctx, init);
        self.fold_arguments(ctx, args, init, |b, ctx, previous, item| {
            let value = b.require_number(ctx, item)?;
            Ok(b.intrinsic(ctx, op, vec![previous, value]))
        })
    }

    /// `Math.hypot(...values)`, which the runtime sums once it has every number.
    pub(super) fn math_hypot(&mut self, ctx: &mut Context, values: &'s [Expr]) -> Result<Value> {
        let numbers = ArrayType::get(ctx, FP64Type::get(ctx).into()).into();
        let array = self.array_literal(ctx, &[], Some(numbers))?;
        for value in values {
            let number = self.number_operand(ctx, value)?;
            self.emit(ArrayPushOp::new(ctx, array, number), ctx);
        }
        Ok(self.intrinsic(ctx, Intrinsic::MathHypot, vec![array]))
    }

    pub(super) fn fold_arguments(
        &mut self,
        ctx: &mut Context,
        args: Arguments<'s>,
        initial: Value,
        mut step: impl FnMut(&mut Self, &mut Context, Value, Value) -> Result<Value>,
    ) -> Result<Value> {
        if let Arguments::Plain(args) = args {
            return args.iter().try_fold(initial, |previous, arg| {
                let value = self.expression(ctx, arg)?;
                step(self, ctx, previous, value)
            });
        }
        let ty = initial.get_type(ctx);
        let slot = self.entry_slot(ctx, ty);
        self.store(ctx, slot, initial);
        self.for_each_spread_arg(ctx, args, ty, |b, ctx, item| {
            let previous = b.load(ctx, slot)?;
            let value = step(b, ctx, previous, item)?;
            b.store(ctx, slot, value);
            Ok(())
        })?;
        self.load(ctx, slot)
    }

    pub(super) fn for_each_spread_arg(
        &mut self,
        ctx: &mut Context,
        args: Arguments<'s>,
        hint: TypeHandle,
        mut on_value: impl FnMut(&mut Self, &mut Context, Value) -> Result<()>,
    ) -> Result<()> {
        for (expression, spread) in args {
            if !spread {
                let value = self.expression(ctx, expression)?;
                on_value(self, ctx, value)?;
            } else {
                let source = self.spread_value(ctx, expression, Some(hint))?;
                let source = self.defined(ctx, source)?;
                self.array_element(ctx, source)?;
                let limit = self.array_length(ctx, source);
                let zero = self.number(ctx, 0.0);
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
            let items = self.defined(ctx, items)?;
            Ok(ArrayOutput::Items(self.fit(
                ctx,
                items,
                ArrayType::get(ctx, element).into(),
            )?))
        } else {
            let value = self.expression_with(ctx, expr, Some(element))?;
            Ok(ArrayOutput::Item(self.fit(ctx, value, element)?))
        }
    }
}
