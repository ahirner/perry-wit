//! Operators: arithmetic, comparison, logical, unary and truthiness.
use super::*;
use crate::engine::builtins::Binary;
use crate::engine::types::{InstanceId, ScalarEquality, Ty, comparison, scalar_equality};
use crate::lower::carriers::{Equality, result_carrier};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn same_value(
        &mut self,
        ctx: &mut Context,
        lhs: Value,
        rhs: Value,
        equality: Equality,
    ) -> Result<Value> {
        let types = [lhs, rhs].map(|v| v.get_type(ctx));
        let op = if types.iter().all(|ty| ty.deref(ctx).is::<FP64Type>()) {
            Intrinsic::NumberSameValue
        } else if types.iter().all(|&ty| {
            Kind::of(ctx, present_type(ctx, ty))
                .is_some_and(|k| matches!(k.class(), Some(perry_mir::ValueClass::Number) | None))
        }) {
            Intrinsic::JsonSameValue
        } else {
            return self.comparison_values(ctx, &CompareOp::Eq, lhs, rhs);
        };
        let signed_zero = self.mir.boolean(ctx, equality == Equality::SameValue);
        Ok(self.intrinsic(ctx, op, vec![lhs, rhs, signed_zero]))
    }

    /// Both operands evaluate before either ToPrimitive can call guest code.
    fn with_primitives<const N: usize>(
        &mut self,
        ctx: &mut Context,
        mut operands: [Value; N],
        conversions: [Option<InstanceId>; 2],
        apply: impl FnOnce(&mut Self, &mut Context, [Value; N]) -> Result<Value>,
    ) -> Result<Value> {
        for (operand, conversion) in operands.iter_mut().zip(conversions) {
            if let Some(target) = conversion {
                *operand = self.read_accessor(ctx, *operand, target)?;
            }
            if operand.get_type(ctx).deref(ctx).is::<NeverType>() {
                return Ok(*operand);
            }
        }
        apply(self, ctx, operands)
    }

    pub(super) fn binary_expression(
        &mut self,
        ctx: &mut Context,
        op: &BinaryOp,
        [left, right]: [&'s Expr; 2],
        conversions: [Option<InstanceId>; 2],
        result: Ty,
    ) -> Result<Value> {
        let operands = [self.expression(ctx, left)?, self.expression(ctx, right)?];
        self.with_primitives(ctx, operands, conversions, |b, ctx, values| {
            b.binary_values(ctx, op, values, result)
        })
    }

    fn binary_values(
        &mut self,
        ctx: &mut Context,
        op: &BinaryOp,
        [lhs, rhs]: [Value; 2],
        result: Ty,
    ) -> Result<Value> {
        let kinds = [lhs, rhs].map(|v| Kind::of(ctx, present_type(ctx, v.get_type(ctx))));
        let operation = Binary::from(*op);
        let text = [lhs, rhs].map(|value| Kind::of(ctx, value.get_type(ctx)) == Some(Kind::String));
        if result == Ty::STRING && text.contains(&true) {
            let lhs = self.display_as(ctx, lhs, carriers::DisplayMode::Addition)?;
            let rhs = self.display_as(ctx, rhs, carriers::DisplayMode::Addition)?;
            return Ok(self.mir.emit_value(ConcatOp::new(ctx, lhs, rhs), ctx));
        }
        let json = match operation {
            Binary::Arithmetic(_, boxed) => Some(boxed),
            Binary::Power => Some(Intrinsic::JsonPow),
            Binary::Bitwise(_, Some((_, boxed))) if result != Ty::NUMBER => Some(boxed),
            Binary::Bitwise(..) => None,
        };
        let native = match result {
            Ty::NUMBER => !kinds.contains(&Some(Kind::ValueUnion)),
            Ty::BIGINT => kinds == [Some(Kind::BigInt); 2],
            _ => false,
        };
        if let Some(intrinsic) = json
            && !native
        {
            let result = self.shapes.resolved_binding(result)?.carrier;
            let boxed = |b: &mut Self, ctx: &mut Context| {
                let operand = |b: &mut Self, ctx: &mut Context, value| {
                    if operation.concatenates() {
                        b.primitive_operand(ctx, value, "default")
                    } else {
                        b.numeric_operand(ctx, value)
                    }
                };
                let lhs = operand(b, ctx, lhs)?;
                let rhs = operand(b, ctx, rhs)?;
                let value = b.intrinsic(ctx, intrinsic, vec![lhs, rhs]);
                b.fit(ctx, value, result)
            };
            let Binary::Arithmetic(operation, _) = operation else {
                return boxed(self, ctx);
            };
            let scalar = FP64Type::get(ctx).into();
            let (union, left) = match kinds {
                [Some(Kind::ValueUnion), _] if rhs.get_type(ctx) == scalar => (lhs, true),
                [_, Some(Kind::ValueUnion)] if lhs.get_type(ctx) == scalar => (rhs, false),
                _ => return boxed(self, ctx),
            };
            let ty = present_type(ctx, union.get_type(ctx));
            if perry_mir::VariantType::of(ctx, ty)
                .to_diag(ctx)?
                .case(Kind::Number.label())
                != Some(Some(scalar))
            {
                return boxed(self, ctx);
            }
            let tag = self.type_of(ctx, union)?;
            let number = self.mir.string(ctx, Kind::Number.label());
            let numeric = self.mir.compare(ctx, CompareKind::Eq, tag, number);
            return self.choose(
                ctx,
                result,
                numeric,
                |b, ctx| {
                    let value = b.defined(ctx, union)?;
                    let number = b
                        .mir
                        .emit_value(perry_mir::VariantPayloadOp::new(ctx, value, scalar), ctx);
                    let (lhs, rhs) = if left { (number, rhs) } else { (lhs, number) };
                    let value = b.mir.binary(ctx, operation, lhs, rhs);
                    b.fit(ctx, value, result)
                },
                boxed,
            );
        }
        let operand = |b: &mut Self, ctx: &mut Context, value: Value| {
            if result == Ty::BIGINT
                || matches!(operation, Binary::Bitwise(_, None))
                    && Kind::of(ctx, present_type(ctx, value.get_type(ctx))) == Some(Kind::BigInt)
            {
                b.defined(ctx, value)
            } else {
                b.convert_number(ctx, value, Intrinsic::JsonToNumber)
            }
        };
        let lhs = operand(self, ctx, lhs)?;
        let rhs = operand(self, ctx, rhs)?;
        let kinds = (kind(ctx, lhs)?, kind(ctx, rhs)?);
        let intrinsic = match (kinds, operation) {
            (
                (Kind::Number, Kind::Number) | (Kind::BigInt, Kind::BigInt),
                Binary::Arithmetic(kind, _),
            )
            | ((Kind::BigInt, Kind::BigInt), Binary::Bitwise(_, Some((kind, _)))) => {
                return Ok(self.mir.binary(ctx, kind, lhs, rhs));
            }
            ((Kind::Number, Kind::Number), Binary::Power) => Intrinsic::MathPow,
            ((Kind::BigInt, Kind::BigInt), Binary::Power) => Intrinsic::BigIntPow,
            ((Kind::Number, Kind::Number), Binary::Bitwise(intrinsic, _)) => intrinsic,
            ((left, right), _) => bail_diag!(
                codes::UNSUPPORTED_OPERATOR,
                "operator {op:?} on {} and {} is not supported yet",
                left.label(),
                right.label()
            ),
        };
        Ok(self.intrinsic(ctx, intrinsic, vec![lhs, rhs]))
    }

    /// Evaluate both operands before any comparison conversions.
    pub(super) fn comparison(
        &mut self,
        ctx: &mut Context,
        op: &CompareOp,
        [left, right]: [&'s Expr; 2],
        conversions: [Option<InstanceId>; 2],
    ) -> Result<Value> {
        let operands = [self.expression(ctx, left)?, self.expression(ctx, right)?];
        self.with_primitives(ctx, operands, conversions, |b, ctx, [lhs, rhs]| {
            b.comparison_values(ctx, op, lhs, rhs)
        })
    }

    /// Only common tags can compare equal. Fresh closures have distinct environments.
    pub(super) fn function_comparison(
        &mut self,
        ctx: &mut Context,
        op: &CompareOp,
        [left, right]: [&'s Expr; 2],
        [ty, shared]: [Ty; 2],
    ) -> Result<Value> {
        let (kind, loose) = comparison(*op);
        if !kind.is_equality() {
            bail_internal!("ordered comparison of functions")
        }
        let callable = self
            .shapes
            .callable_type(ty)?
            .ok_or_else(|| internal!("function set without a callable type"))?;
        let lhs = self.expression_with(ctx, left, Some(callable))?;
        let rhs = self.expression_with(ctx, right, Some(callable))?;
        let boolean = IntegerType::get(ctx, 1, Signedness::Signless).into();
        let same = self.map_present(
            ctx,
            lhs,
            boolean,
            |b, ctx, state| b.absence_match(ctx, rhs, Absence::matching(state, loose)),
            |b, ctx, lhs| {
                b.test_present(ctx, rhs, |b, ctx, rhs| {
                    let target = present_type(ctx, callable);
                    let lhs = b.fit(ctx, lhs, target)?;
                    let rhs = b.fit(ctx, rhs, target)?;
                    b.same_function(ctx, [lhs, rhs], ty, shared)
                })
            },
        )?;
        Ok(self.equality_result(ctx, kind, same))
    }

    fn same_function(
        &mut self,
        ctx: &mut Context,
        [lhs, rhs]: [Value; 2],
        ty: Ty,
        shared: Ty,
    ) -> Result<Value> {
        let types = &self.shapes.types.source;
        let several = types.func_members(ty).nth(1).is_some();
        let cases: Vec<_> = types.func_members(shared).collect();
        let boolean = IntegerType::get(ctx, 1, Signedness::Signless).into();
        let done = self.mir.result_block(ctx, boolean);
        let no = self.mir.boolean(ctx, false);
        for id in cases {
            let (next, left) = self.callable_arm(ctx, lhs, id, several)?;
            let (differ, right) = self.callable_arm(ctx, rhs, id, several)?;
            let equal = match (left, right) {
                (Some(a), Some(b)) => self.mir.compare(ctx, CompareKind::Eq, a, b),
                (None, None) => self.mir.boolean(ctx, true),
                _ => bail_internal!("inconsistent environments for the same function"),
            };
            let (Some(next), Some(differ)) = (next, differ) else {
                return Ok(self.mir.finish_result(ctx, done, equal));
            };
            self.mir.emit(BrOp::new(ctx, done, vec![equal]), ctx);
            self.mir.switch_to(differ);
            self.mir.emit(BrOp::new(ctx, done, vec![no]), ctx);
            self.mir.switch_to(next);
        }
        Ok(self.mir.finish_result(ctx, done, no))
    }

    pub(super) fn comparison_values(
        &mut self,
        ctx: &mut Context,
        op: &CompareOp,
        lhs: Value,
        rhs: Value,
    ) -> Result<Value> {
        let (kind, loose) = comparison(*op);
        let equality = kind.is_equality();
        let [left, right] = [lhs, rhs].map(|v| Kind::of(ctx, present_type(ctx, v.get_type(ctx))));
        let boxed = [left, right].iter().flatten().any(|kind| match kind {
            Kind::ValueUnion => loose || !equality,
            _ => kind.class().is_none(),
        });
        let operands = [lhs, rhs];
        let optional @ [optional_left, optional_right] =
            operands.map(|v| optional_value(ctx, v.get_type(ctx)));
        let common = if boxed {
            None
        } else {
            perry_mir::common_carrier(ctx, &operands).ok()
        };
        if equality {
            let scalar = scalar_equality(left, right, loose);
            let aligned = common.filter(|_| !loose || optional.contains(&None));
            // An absence-only operand turns the comparison into a test of the other side.
            let sides = [(lhs, optional_left, rhs), (rhs, optional_right, lhs)];
            let literal = (sides.iter())
                .find(|(_, ty, _)| ty.is_some_and(|t| t.deref(ctx).is::<NeverType>()));
            let split = (sides.iter()).find(|(_, ty, _)| ty.is_some() && aligned.is_none());
            if let Some(&(absent, _, other)) = literal.or(split) {
                let boolean = IntegerType::get(ctx, 1, Signedness::Signless).into();
                return self.map_present(
                    ctx,
                    absent,
                    boolean,
                    |b, ctx, state| {
                        let states = Absence::matching(state, loose);
                        let equal = b.absence_match(ctx, other, states)?;
                        Ok(b.equality_result(ctx, kind, equal))
                    },
                    |b, ctx, present| b.comparison_values(ctx, op, present, other),
                );
            }
            if loose && scalar.is_none() && (boxed || left.is_none() || left != right) {
                let equal = self
                    .runtime_call(ctx, perry_input::services::Runtime::LooseEqual, &[lhs, rhs])?
                    .ok_or_else(|| unsupported!("loose equality needs a guest conversion"))?;
                return Ok(self.equality_result(ctx, kind, equal));
            }
            if scalar == Some(ScalarEquality::Unequal) {
                return Ok(self.mir.boolean(ctx, kind == CompareKind::Ne));
            }
            if let Some(target) = aligned {
                let lhs = self.fit(ctx, lhs, target)?;
                let rhs = self.fit(ctx, rhs, target)?;
                return Ok(self.mir.compare(ctx, kind, lhs, rhs));
            }
            if scalar != Some(ScalarEquality::Numeric) {
                let equal = self.intrinsic(ctx, Intrinsic::JsonStrictEqual, vec![lhs, rhs]);
                return Ok(self.equality_result(ctx, kind, equal));
            }
        }
        let native = match left {
            Some(Kind::Number) => true,
            Some(kind) => kind.scalar().is_some() && optional == [None, None],
            None => false,
        };
        if common.is_none() || !native {
            let lhs = self.primitive_operand(ctx, lhs, "number")?;
            let rhs = self.primitive_operand(ctx, rhs, "number")?;
            let order = self.intrinsic(ctx, Intrinsic::JsonOrder, vec![lhs, rhs]);
            let zero = self.mir.number(ctx, 0.0);
            return Ok(self.mir.compare(ctx, kind, order, zero));
        }
        let [lhs, rhs] = if matches!(left, Some(Kind::Number | Kind::Boolean)) {
            [
                self.convert_number(ctx, lhs, Intrinsic::JsonToNumber)?,
                self.convert_number(ctx, rhs, Intrinsic::JsonToNumber)?,
            ]
        } else {
            [lhs, rhs]
        };
        Ok(self.mir.compare(ctx, kind, lhs, rhs))
    }

    pub(super) fn absence_match(
        &mut self,
        ctx: &mut Context,
        value: Value,
        states: Absence,
    ) -> Result<Value> {
        let ty = value.get_type(ctx);
        if !ty.deref(ctx).is::<ExceptionType>()
            && !present_type(ctx, ty).deref(ctx).is::<JsonType>()
        {
            return Ok(if self.is_optional(ctx, value) {
                self.mir
                    .emit_value(IsAbsentOp::new(ctx, states, value), ctx)
            } else {
                self.mir.boolean(ctx, false)
            });
        }
        let value = self.json_argument(ctx, value);
        if states == Absence::Undefined {
            return Ok(self.intrinsic(ctx, Intrinsic::JsonIsUndefined, vec![value]));
        }
        let null = self.intrinsic(ctx, Intrinsic::JsonIsNull, vec![value]);
        if states == Absence::Null {
            return Ok(null);
        }
        self.choose(
            ctx,
            null.get_type(ctx),
            null,
            |b, ctx| Ok(b.mir.boolean(ctx, true)),
            |b, ctx| Ok(b.intrinsic(ctx, Intrinsic::JsonIsUndefined, vec![value])),
        )
    }

    /// `equal` for `===` (`CompareKind::Eq`), its negation for `!==`.
    fn equality_result(&mut self, ctx: &mut Context, equality: CompareKind, equal: Value) -> Value {
        if equality == CompareKind::Eq {
            equal
        } else {
            self.not(ctx, equal)
        }
    }

    /// The negation of a boolean.
    pub(super) fn not(&mut self, ctx: &mut Context, value: Value) -> Value {
        let no = self.mir.boolean(ctx, false);
        self.mir.compare(ctx, CompareKind::Eq, value, no)
    }

    /// `left && right`, `left || right` over truthiness, and `left ?? right` over nullishness.
    pub(super) fn logical(
        &mut self,
        ctx: &mut Context,
        op: &LogicalOp,
        left: &'s Expr,
        right: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let solved = expected
            .ok_or_else(|| Diagnostic::internal("emitter omitted the logical result type"))?;
        let (lhs, test) = if matches!(op, LogicalOp::Coalesce) {
            if matches!(left, Expr::Null | Expr::Undefined) {
                return self.branch_operand(ctx, right, solved);
            }
            let lhs = self.expression(ctx, left)?;
            if !self.is_optional(ctx, lhs) && kind(ctx, lhs)? != Kind::Json {
                return self.fit(ctx, lhs, solved);
            }
            (lhs, self.absence_match(ctx, lhs, Absence::Both)?)
        } else {
            let lhs = self.branch_operand(ctx, left, solved)?;
            (lhs, self.truthy(ctx, lhs)?)
        };
        let short = |b: &mut Self, ctx: &mut Context| {
            if matches!(op, LogicalOp::And) {
                Ok(lhs)
            } else {
                b.defined(ctx, lhs)
            }
        };
        let rhs = |b: &mut Self, ctx: &mut Context| b.branch_operand(ctx, right, solved);
        match op {
            LogicalOp::Or => self.choose_with(ctx, test, short, rhs, |ctx, [_, r]| {
                result_carrier(ctx, solved, &[r])
            }),
            LogicalOp::Coalesce => self.choose_with(ctx, test, rhs, short, |ctx, [r, _]| {
                result_carrier(ctx, solved, &[r])
            }),
            LogicalOp::And => self.choose_with(ctx, test, rhs, short, |ctx, values| {
                result_carrier(ctx, solved, &values)
            }),
        }
    }

    /// `!x`, `-x`, `+x` and `~x`.
    pub(super) fn unary(
        &mut self,
        ctx: &mut Context,
        op: &UnaryOp,
        operand: &'s Expr,
        conversions: [Option<InstanceId>; 2],
    ) -> Result<Value> {
        if *op == UnaryOp::Not {
            let value = self.condition(ctx, operand)?;
            return Ok(self.not(ctx, value));
        }
        let value = self.expression(ctx, operand)?;
        self.with_primitives(ctx, [value], conversions, |b, ctx, [value]| {
            b.unary_value(ctx, op, value)
        })
    }

    fn unary_value(&mut self, ctx: &mut Context, op: &UnaryOp, value: Value) -> Result<Value> {
        if *op == UnaryOp::Pos {
            return self.convert_number(ctx, value, Intrinsic::JsonToNumber);
        }
        let [result] = self.map_numeric(ctx, value, |b, ctx, value, bigint| {
            let value = if bigint {
                let zero = b.bigint_constant(ctx, 0);
                let negative = b.mir.binary(ctx, BinaryKind::Sub, zero, value);
                if *op == UnaryOp::BitNot {
                    let one = b.bigint_constant(ctx, 1);
                    b.mir.binary(ctx, BinaryKind::Sub, negative, one)
                } else {
                    negative
                }
            } else if *op == UnaryOp::BitNot {
                b.intrinsic(ctx, Intrinsic::BitNot, vec![value])
            } else {
                // Multiplication preserves the sign of a negated zero.
                let minus_one = b.mir.number(ctx, -1.0);
                b.mir.binary(ctx, BinaryKind::Mul, minus_one, value)
            };
            Ok([value])
        })?;
        Ok(result)
    }

    pub(super) fn numeric_operand(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let [number] = self.map_numeric(ctx, value, |_, _, value, _| Ok([value]))?;
        Ok(number)
    }

    /// Apply ToNumeric once, preserving both the old and new values of an update.
    pub(super) fn map_numeric<const N: usize>(
        &mut self,
        ctx: &mut Context,
        value: Value,
        calculate: impl Fn(&mut Self, &mut Context, Value, bool) -> Result<[Value; N]>,
    ) -> Result<[Value; N]> {
        let ty = present_type(ctx, value.get_type(ctx));
        let kind = Kind::of(ctx, ty);
        if kind == Some(Kind::BigInt) && !self.is_optional(ctx, value) {
            let value = self.bigint_view(ctx, value);
            return calculate(self, ctx, value, true);
        }
        let kinds = if kind == Some(Kind::ValueUnion) {
            let union = perry_mir::VariantType::of(ctx, ty).to_diag(ctx)?;
            (union.cases().iter())
                .filter_map(|&(_, payload)| Kind::of(ctx, payload?))
                .collect()
        } else {
            Vec::from_iter(kind)
        };
        if (kinds.iter()).all(|&kind| kind.converts_natively() && kind != Kind::BigInt) {
            let value = self.convert_number(ctx, value, Intrinsic::JsonToNumber)?;
            return calculate(self, ctx, value, false);
        }
        let target = if [Kind::BigInt, Kind::Number]
            .iter()
            .all(|kind| kinds.contains(kind))
        {
            ty
        } else {
            JsonType::get(ctx).into()
        };
        let value = self.primitive_operand(ctx, value, "number")?;
        let tag = self.type_of(ctx, value)?;
        let bigint = self.mir.string(ctx, Kind::BigInt.label());
        let test = self.mir.compare(ctx, CompareKind::Eq, tag, bigint);
        let yes = self.mir.new_block(ctx, "bigint");
        let no = self.mir.new_block(ctx, "number");
        let (join, values) = self.mir.block_with_args(ctx, [target; N]);
        self.mir.branch(ctx, test, yes, no);
        for (block, bigint) in [(yes, true), (no, false)] {
            self.mir.switch_to(block);
            let input = if bigint {
                self.fit(ctx, value, BigIntType::get(ctx).into())?
            } else {
                self.convert_number(ctx, value, Intrinsic::JsonToNumber)?
            };
            let mut args = calculate(self, ctx, input, bigint)?;
            for item in &mut args {
                *item = self.fit(ctx, *item, target)?;
            }
            self.mir.emit(BrOp::new(ctx, join, args.into()), ctx);
        }
        self.mir.switch_to(join);
        Ok(values)
    }

    /// The truthiness of `expr`, as a branch condition.
    pub(super) fn condition(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        if let Some(crate::engine::decisions::SiteResolution::Selected(arm)) =
            self.site(expr)?.resolution
            && let Some((effect, operand)) = crate::engine::iteration::selected_operand(expr, arm)
        {
            if let Some(effect) = effect {
                self.effect(ctx, effect)?;
            }
            return self.condition(ctx, operand);
        }
        if self
            .definitions
            .plan
            .instances
            .reference(self.frame.owner, expr)
            .is_some()
            || matches!(expr, Expr::Closure { .. })
        {
            return Ok(self.mir.boolean(ctx, true));
        }
        if let Expr::Sequence(parts) = expr
            && let Some((last, effects)) = parts.split_last()
        {
            for effect in effects {
                self.effect(ctx, effect)?;
            }
            return self.condition(ctx, last);
        }
        if let Expr::Logical {
            op: op @ (LogicalOp::And | LogicalOp::Or),
            left,
            right,
            ..
        } = expr
        {
            let lhs = self.condition(ctx, left)?;
            let is_and = *op == LogicalOp::And;
            let eval_rhs = if is_and { lhs } else { self.not(ctx, lhs) };
            return self.choose(
                ctx,
                lhs.get_type(ctx),
                eval_rhs,
                |b, ctx| b.condition(ctx, right),
                |_, _| Ok(lhs),
            );
        }
        let value = self.expression(ctx, expr)?;
        self.truthy(ctx, value)
    }

    /// ECMAScript `ToBoolean`.
    pub(super) fn truthy(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        use perry_mir::ValueClass as T;
        self.test_present(ctx, value, |b, ctx, value| {
            match kind(ctx, value)?.class() {
                Some(class) if let Some(truth) = class.constant_truth() => {
                    Ok(b.mir.boolean(ctx, truth))
                }
                Some(T::Boolean) => Ok(value),
                Some(T::String) => {
                    let length = b.mir.emit_value(StringLenOp::new(ctx, value), ctx);
                    let zero = b.mir.i32(ctx, 0);
                    Ok(b.mir.compare(ctx, CompareKind::Ne, length, zero))
                }
                Some(T::Number) => {
                    let zero = b.mir.number(ctx, 0.0);
                    let absolute = b.intrinsic(ctx, Intrinsic::MathAbs, vec![value]);
                    Ok(b.mir.compare(ctx, CompareKind::Gt, absolute, zero))
                }
                _ => Ok(b.intrinsic(ctx, Intrinsic::JsonTruthy, vec![value])),
            }
        })
    }
}
