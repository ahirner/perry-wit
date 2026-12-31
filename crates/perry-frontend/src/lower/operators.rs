//! Operators: arithmetic, comparison, logical, unary and truthiness.
use super::*;
use crate::engine::builtins::Binary;
use crate::engine::types::{InstanceId, ScalarEquality, Ty, comparison, scalar_equality};
use crate::lower::carriers::{Equality, result_carrier};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn same_value(
        &mut self,
        lhs: Value,
        rhs: Value,
        equality: Equality,
    ) -> Result<Value> {
        let types = [lhs, rhs].map(|v| v.get_type(self.ctx));
        let op = if types.iter().all(|ty| ty.deref(self.ctx).is::<FP64Type>()) {
            Intrinsic::NumberSameValue
        } else if types.iter().all(|&ty| {
            Kind::of(self.ctx, present_type(self.ctx, ty))
                .is_some_and(|k| matches!(k.class(), Some(perry_mir::ValueClass::Number) | None))
        }) {
            Intrinsic::JsonSameValue
        } else {
            return self.comparison_values(&CompareOp::Eq, lhs, rhs);
        };
        let signed_zero = self.mir.boolean(self.ctx, equality == Equality::SameValue);
        Ok(self.intrinsic(op, vec![lhs, rhs, signed_zero]))
    }

    /// Both operands evaluate before either ToPrimitive can call guest code.
    fn with_primitives<const N: usize>(
        &mut self,
        mut operands: [Value; N],
        conversions: [Option<InstanceId>; 2],
        apply: impl FnOnce(&mut Self, [Value; N]) -> Result<Value>,
    ) -> Result<Value> {
        for (operand, conversion) in operands.iter_mut().zip(conversions) {
            if let Some(target) = conversion {
                *operand = self.read_accessor(*operand, target)?;
            }
            if operand.get_type(self.ctx).deref(self.ctx).is::<NeverType>() {
                return Ok(*operand);
            }
        }
        apply(self, operands)
    }

    pub(super) fn binary_expression(
        &mut self,
        op: &BinaryOp,
        [left, right]: [&'s Expr; 2],
        conversions: [Option<InstanceId>; 2],
        result: Ty,
    ) -> Result<Value> {
        let operands = [self.expression(left)?, self.expression(right)?];
        self.with_primitives(operands, conversions, |b, values| {
            b.binary_values(op, values, result)
        })
    }

    fn binary_values(
        &mut self,
        op: &BinaryOp,
        [lhs, rhs]: [Value; 2],
        result: Ty,
    ) -> Result<Value> {
        let kinds =
            [lhs, rhs].map(|v| Kind::of(self.ctx, present_type(self.ctx, v.get_type(self.ctx))));
        let operation = Binary::from(*op);
        let text = [lhs, rhs]
            .map(|value| Kind::of(self.ctx, value.get_type(self.ctx)) == Some(Kind::String));
        if result == Ty::STRING && text.contains(&true) {
            let lhs = self.display_as(lhs, carriers::DisplayMode::Addition)?;
            let rhs = self.display_as(rhs, carriers::DisplayMode::Addition)?;
            return Ok(self
                .mir
                .emit_value(ConcatOp::new(self.ctx, lhs, rhs), self.ctx));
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
            let boxed = |b: &mut Self| {
                let operand = |b: &mut Self, value| {
                    if operation.concatenates() {
                        b.primitive_operand(value, "default")
                    } else {
                        b.numeric_operand(value)
                    }
                };
                let lhs = operand(b, lhs)?;
                let rhs = operand(b, rhs)?;
                let value = b.intrinsic(intrinsic, vec![lhs, rhs]);
                b.fit(value, result)
            };
            let Binary::Arithmetic(operation, _) = operation else {
                return boxed(self);
            };
            let scalar = FP64Type::get(self.ctx).into();
            let (union, left) = match kinds {
                [Some(Kind::ValueUnion), _] if rhs.get_type(self.ctx) == scalar => (lhs, true),
                [_, Some(Kind::ValueUnion)] if lhs.get_type(self.ctx) == scalar => (rhs, false),
                _ => return boxed(self),
            };
            let ty = present_type(self.ctx, union.get_type(self.ctx));
            if perry_mir::VariantType::of(self.ctx, ty)
                .to_diag(self.ctx)?
                .case(Kind::Number.label())
                != Some(Some(scalar))
            {
                return boxed(self);
            }
            let tag = self.type_of(union)?;
            let number = self.mir.string(self.ctx, Kind::Number.label());
            let numeric = self.mir.compare(self.ctx, CompareKind::Eq, tag, number);
            return self.choose(
                result,
                numeric,
                |b| {
                    let value = b.defined(union)?;
                    let number = b.mir.emit_value(
                        perry_mir::VariantPayloadOp::new(b.ctx, value, scalar),
                        b.ctx,
                    );
                    let (lhs, rhs) = if left { (number, rhs) } else { (lhs, number) };
                    let value = b.mir.binary(b.ctx, operation, lhs, rhs);
                    b.fit(value, result)
                },
                boxed,
            );
        }
        let operand = |b: &mut Self, value: Value| {
            if result == Ty::BIGINT
                || matches!(operation, Binary::Bitwise(_, None))
                    && Kind::of(b.ctx, present_type(b.ctx, value.get_type(b.ctx)))
                        == Some(Kind::BigInt)
            {
                b.defined(value)
            } else {
                b.convert_number(value, Intrinsic::JsonToNumber)
            }
        };
        let lhs = operand(self, lhs)?;
        let rhs = operand(self, rhs)?;
        let kinds = (kind(self.ctx, lhs)?, kind(self.ctx, rhs)?);
        let intrinsic = match (kinds, operation) {
            (
                (Kind::Number, Kind::Number) | (Kind::BigInt, Kind::BigInt),
                Binary::Arithmetic(kind, _),
            )
            | ((Kind::BigInt, Kind::BigInt), Binary::Bitwise(_, Some((kind, _)))) => {
                return Ok(self.mir.binary(self.ctx, kind, lhs, rhs));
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
        Ok(self.intrinsic(intrinsic, vec![lhs, rhs]))
    }

    /// Evaluate both operands before any comparison conversions.
    pub(super) fn comparison(
        &mut self,
        op: &CompareOp,
        [left, right]: [&'s Expr; 2],
        conversions: [Option<InstanceId>; 2],
    ) -> Result<Value> {
        let operands = [self.expression(left)?, self.expression(right)?];
        self.with_primitives(operands, conversions, |b, [lhs, rhs]| {
            b.comparison_values(op, lhs, rhs)
        })
    }

    /// Only common tags can compare equal. Fresh closures have distinct environments.
    pub(super) fn function_comparison(
        &mut self,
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
        let lhs = self.expression_with(left, Some(callable))?;
        let rhs = self.expression_with(right, Some(callable))?;
        let boolean = IntegerType::get(self.ctx, 1, Signedness::Signless).into();
        let same = self.map_present(
            lhs,
            boolean,
            |b, state| b.absence_match(rhs, Absence::matching(state, loose)),
            |b, lhs| {
                b.test_present(rhs, |b, rhs| {
                    let target = present_type(b.ctx, callable);
                    let lhs = b.fit(lhs, target)?;
                    let rhs = b.fit(rhs, target)?;
                    b.same_function([lhs, rhs], ty, shared)
                })
            },
        )?;
        Ok(self.equality_result(kind, same))
    }

    fn same_function(&mut self, [lhs, rhs]: [Value; 2], ty: Ty, shared: Ty) -> Result<Value> {
        let types = &self.shapes.types.source;
        let several = types.func_members(ty).nth(1).is_some();
        let cases: Vec<_> = types.func_members(shared).collect();
        let boolean = IntegerType::get(self.ctx, 1, Signedness::Signless).into();
        let done = self.mir.result_block(self.ctx, boolean);
        let no = self.mir.boolean(self.ctx, false);
        for id in cases {
            let (next, left) = self.callable_arm(lhs, id, several)?;
            let (differ, right) = self.callable_arm(rhs, id, several)?;
            let equal = match (left, right) {
                (Some(a), Some(b)) => self.mir.compare(self.ctx, CompareKind::Eq, a, b),
                (None, None) => self.mir.boolean(self.ctx, true),
                _ => bail_internal!("inconsistent environments for the same function"),
            };
            let (Some(next), Some(differ)) = (next, differ) else {
                return Ok(self.mir.finish_result(self.ctx, done, equal));
            };
            self.mir
                .emit(BrOp::new(self.ctx, done, vec![equal]), self.ctx);
            self.mir.switch_to(differ);
            self.mir.emit(BrOp::new(self.ctx, done, vec![no]), self.ctx);
            self.mir.switch_to(next);
        }
        Ok(self.mir.finish_result(self.ctx, done, no))
    }

    pub(super) fn comparison_values(
        &mut self,
        op: &CompareOp,
        lhs: Value,
        rhs: Value,
    ) -> Result<Value> {
        let (kind, loose) = comparison(*op);
        let equality = kind.is_equality();
        let [left, right] =
            [lhs, rhs].map(|v| Kind::of(self.ctx, present_type(self.ctx, v.get_type(self.ctx))));
        let boxed = [left, right].iter().flatten().any(|kind| match kind {
            Kind::ValueUnion => loose || !equality,
            _ => kind.class().is_none(),
        });
        let operands = [lhs, rhs];
        let optional @ [optional_left, optional_right] =
            operands.map(|v| optional_value(self.ctx, v.get_type(self.ctx)));
        let common = if boxed {
            None
        } else {
            perry_mir::common_carrier(self.ctx, &operands).ok()
        };
        if equality {
            let scalar = scalar_equality(left, right, loose);
            let aligned = common.filter(|_| !loose || optional.contains(&None));
            // An absence-only operand turns the comparison into a test of the other side.
            let sides = [(lhs, optional_left, rhs), (rhs, optional_right, lhs)];
            let literal = (sides.iter())
                .find(|(_, ty, _)| ty.is_some_and(|t| t.deref(self.ctx).is::<NeverType>()));
            let split = (sides.iter()).find(|(_, ty, _)| ty.is_some() && aligned.is_none());
            if let Some(&(absent, _, other)) = literal.or(split) {
                let boolean = IntegerType::get(self.ctx, 1, Signedness::Signless).into();
                return self.map_present(
                    absent,
                    boolean,
                    |b, state| {
                        let states = Absence::matching(state, loose);
                        let equal = b.absence_match(other, states)?;
                        Ok(b.equality_result(kind, equal))
                    },
                    |b, present| b.comparison_values(op, present, other),
                );
            }
            if loose && scalar.is_none() && (boxed || left.is_none() || left != right) {
                let equal = self
                    .runtime_call(perry_input::services::Runtime::LooseEqual, &[lhs, rhs])?
                    .ok_or_else(|| unsupported!("loose equality needs a guest conversion"))?;
                return Ok(self.equality_result(kind, equal));
            }
            if scalar == Some(ScalarEquality::Unequal) {
                return Ok(self.mir.boolean(self.ctx, kind == CompareKind::Ne));
            }
            if let Some(target) = aligned {
                let lhs = self.fit(lhs, target)?;
                let rhs = self.fit(rhs, target)?;
                return Ok(self.mir.compare(self.ctx, kind, lhs, rhs));
            }
            if scalar != Some(ScalarEquality::Numeric) {
                let equal = self.intrinsic(Intrinsic::JsonStrictEqual, vec![lhs, rhs]);
                return Ok(self.equality_result(kind, equal));
            }
        }
        let native = match left {
            Some(Kind::Number) => true,
            Some(kind) => kind.scalar().is_some() && optional == [None, None],
            None => false,
        };
        if common.is_none() || !native {
            let lhs = self.primitive_operand(lhs, "number")?;
            let rhs = self.primitive_operand(rhs, "number")?;
            let order = self.intrinsic(Intrinsic::JsonOrder, vec![lhs, rhs]);
            let zero = self.mir.number(self.ctx, 0.0);
            return Ok(self.mir.compare(self.ctx, kind, order, zero));
        }
        let [lhs, rhs] = if matches!(left, Some(Kind::Number | Kind::Boolean)) {
            [
                self.convert_number(lhs, Intrinsic::JsonToNumber)?,
                self.convert_number(rhs, Intrinsic::JsonToNumber)?,
            ]
        } else {
            [lhs, rhs]
        };
        Ok(self.mir.compare(self.ctx, kind, lhs, rhs))
    }

    pub(super) fn absence_match(&mut self, value: Value, states: Absence) -> Result<Value> {
        let ty = value.get_type(self.ctx);
        if !ty.deref(self.ctx).is::<ExceptionType>()
            && !present_type(self.ctx, ty).deref(self.ctx).is::<JsonType>()
        {
            return Ok(if self.is_optional(value) {
                self.mir
                    .emit_value(IsAbsentOp::new(self.ctx, states, value), self.ctx)
            } else {
                self.mir.boolean(self.ctx, false)
            });
        }
        let value = self.json_argument(value);
        if states == Absence::Undefined {
            return Ok(self.intrinsic(Intrinsic::JsonIsUndefined, vec![value]));
        }
        let null = self.intrinsic(Intrinsic::JsonIsNull, vec![value]);
        if states == Absence::Null {
            return Ok(null);
        }
        self.choose(
            null.get_type(self.ctx),
            null,
            |b| Ok(b.mir.boolean(b.ctx, true)),
            |b| Ok(b.intrinsic(Intrinsic::JsonIsUndefined, vec![value])),
        )
    }

    /// `equal` for `===` (`CompareKind::Eq`), its negation for `!==`.
    fn equality_result(&mut self, equality: CompareKind, equal: Value) -> Value {
        if equality == CompareKind::Eq {
            equal
        } else {
            self.not(equal)
        }
    }

    /// The negation of a boolean.
    pub(super) fn not(&mut self, value: Value) -> Value {
        let no = self.mir.boolean(self.ctx, false);
        self.mir.compare(self.ctx, CompareKind::Eq, value, no)
    }

    /// `left && right`, `left || right` over truthiness, and `left ?? right` over nullishness.
    pub(super) fn logical(
        &mut self,
        op: &LogicalOp,
        left: &'s Expr,
        right: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let solved = expected
            .ok_or_else(|| Diagnostic::internal("emitter omitted the logical result type"))?;
        let (lhs, test) = if matches!(op, LogicalOp::Coalesce) {
            if matches!(left, Expr::Null | Expr::Undefined) {
                return self.branch_operand(right, solved);
            }
            let lhs = self.expression(left)?;
            if !self.is_optional(lhs) && kind(self.ctx, lhs)? != Kind::Json {
                return self.fit(lhs, solved);
            }
            (lhs, self.absence_match(lhs, Absence::Both)?)
        } else {
            let lhs = self.branch_operand(left, solved)?;
            (lhs, self.truthy(lhs)?)
        };
        let short = |b: &mut Self| {
            if matches!(op, LogicalOp::And) {
                Ok(lhs)
            } else {
                b.defined(lhs)
            }
        };
        let rhs = |b: &mut Self| b.branch_operand(right, solved);
        match op {
            LogicalOp::Or => self.choose_with(test, short, rhs, |ctx, [_, r]| {
                result_carrier(ctx, solved, &[r])
            }),
            LogicalOp::Coalesce => self.choose_with(test, rhs, short, |ctx, [r, _]| {
                result_carrier(ctx, solved, &[r])
            }),
            LogicalOp::And => self.choose_with(test, rhs, short, |ctx, values| {
                result_carrier(ctx, solved, &values)
            }),
        }
    }

    /// `!x`, `-x`, `+x` and `~x`.
    pub(super) fn unary(
        &mut self,
        op: &UnaryOp,
        operand: &'s Expr,
        conversions: [Option<InstanceId>; 2],
    ) -> Result<Value> {
        if *op == UnaryOp::Not {
            let value = self.condition(operand)?;
            return Ok(self.not(value));
        }
        let value = self.expression(operand)?;
        self.with_primitives([value], conversions, |b, [value]| b.unary_value(op, value))
    }

    fn unary_value(&mut self, op: &UnaryOp, value: Value) -> Result<Value> {
        if *op == UnaryOp::Pos {
            return self.convert_number(value, Intrinsic::JsonToNumber);
        }
        let [result] = self.map_numeric(value, |b, value, bigint| {
            let value = if bigint {
                let zero = b.bigint_constant(0);
                let negative = b.mir.binary(b.ctx, BinaryKind::Sub, zero, value);
                if *op == UnaryOp::BitNot {
                    let one = b.bigint_constant(1);
                    b.mir.binary(b.ctx, BinaryKind::Sub, negative, one)
                } else {
                    negative
                }
            } else if *op == UnaryOp::BitNot {
                b.intrinsic(Intrinsic::BitNot, vec![value])
            } else {
                // Multiplication preserves the sign of a negated zero.
                let minus_one = b.mir.number(b.ctx, -1.0);
                b.mir.binary(b.ctx, BinaryKind::Mul, minus_one, value)
            };
            Ok([value])
        })?;
        Ok(result)
    }

    pub(super) fn numeric_operand(&mut self, value: Value) -> Result<Value> {
        let [number] = self.map_numeric(value, |_, value, _| Ok([value]))?;
        Ok(number)
    }

    /// Apply ToNumeric once, preserving both the old and new values of an update.
    pub(super) fn map_numeric<const N: usize>(
        &mut self,
        value: Value,
        calculate: impl Fn(&mut Self, Value, bool) -> Result<[Value; N]>,
    ) -> Result<[Value; N]> {
        let ty = present_type(self.ctx, value.get_type(self.ctx));
        let kind = Kind::of(self.ctx, ty);
        if kind == Some(Kind::BigInt) && !self.is_optional(value) {
            let value = self.bigint_view(value);
            return calculate(self, value, true);
        }
        let kinds = if kind == Some(Kind::ValueUnion) {
            let union = perry_mir::VariantType::of(self.ctx, ty).to_diag(self.ctx)?;
            (union.cases().iter())
                .filter_map(|&(_, payload)| Kind::of(self.ctx, payload?))
                .collect()
        } else {
            Vec::from_iter(kind)
        };
        if (kinds.iter()).all(|&kind| kind.converts_natively() && kind != Kind::BigInt) {
            let value = self.convert_number(value, Intrinsic::JsonToNumber)?;
            return calculate(self, value, false);
        }
        let target = if [Kind::BigInt, Kind::Number]
            .iter()
            .all(|kind| kinds.contains(kind))
        {
            ty
        } else {
            JsonType::get(self.ctx).into()
        };
        let value = self.primitive_operand(value, "number")?;
        let tag = self.type_of(value)?;
        let bigint = self.mir.string(self.ctx, Kind::BigInt.label());
        let test = self.mir.compare(self.ctx, CompareKind::Eq, tag, bigint);
        let yes = self.mir.new_block(self.ctx, "bigint");
        let no = self.mir.new_block(self.ctx, "number");
        let (join, values) = self.mir.block_with_args(self.ctx, [target; N]);
        self.mir.branch(self.ctx, test, yes, no);
        for (block, bigint) in [(yes, true), (no, false)] {
            self.mir.switch_to(block);
            let input = if bigint {
                self.fit(value, BigIntType::get(self.ctx).into())?
            } else {
                self.convert_number(value, Intrinsic::JsonToNumber)?
            };
            let mut args = calculate(self, input, bigint)?;
            for item in &mut args {
                *item = self.fit(*item, target)?;
            }
            self.mir
                .emit(BrOp::new(self.ctx, join, args.into()), self.ctx);
        }
        self.mir.switch_to(join);
        Ok(values)
    }

    /// The truthiness of `expr`, as a branch condition.
    pub(super) fn condition(&mut self, expr: &'s Expr) -> Result<Value> {
        if let Some(crate::engine::decisions::SiteResolution::Selected(arm)) =
            self.site(expr)?.resolution
            && let Some((effect, operand)) = crate::engine::iteration::selected_operand(expr, arm)
        {
            if let Some(effect) = effect {
                self.effect(effect)?;
            }
            return self.condition(operand);
        }
        if self
            .definitions
            .plan
            .instances
            .reference(self.frame.owner, expr)
            .is_some()
            || matches!(expr, Expr::Closure { .. })
        {
            return Ok(self.mir.boolean(self.ctx, true));
        }
        if let Expr::Sequence(parts) = expr
            && let Some((last, effects)) = parts.split_last()
        {
            for effect in effects {
                self.effect(effect)?;
            }
            return self.condition(last);
        }
        if let Expr::Logical {
            op: op @ (LogicalOp::And | LogicalOp::Or),
            left,
            right,
            ..
        } = expr
        {
            let lhs = self.condition(left)?;
            let is_and = *op == LogicalOp::And;
            let eval_rhs = if is_and { lhs } else { self.not(lhs) };
            return self.choose(
                lhs.get_type(self.ctx),
                eval_rhs,
                |b| b.condition(right),
                |_| Ok(lhs),
            );
        }
        let value = self.expression(expr)?;
        self.truthy(value)
    }

    /// ECMAScript `ToBoolean`.
    pub(super) fn truthy(&mut self, value: Value) -> Result<Value> {
        use perry_mir::ValueClass as T;
        self.test_present(value, |b, value| match kind(b.ctx, value)?.class() {
            Some(class) if let Some(truth) = class.constant_truth() => {
                Ok(b.mir.boolean(b.ctx, truth))
            }
            Some(T::Boolean) => Ok(value),
            Some(T::String) => {
                let length = b.mir.emit_value(StringLenOp::new(b.ctx, value), b.ctx);
                let zero = b.mir.i32(b.ctx, 0);
                Ok(b.mir.compare(b.ctx, CompareKind::Ne, length, zero))
            }
            Some(T::Number) => {
                let zero = b.mir.number(b.ctx, 0.0);
                let absolute = b.intrinsic(Intrinsic::MathAbs, vec![value]);
                Ok(b.mir.compare(b.ctx, CompareKind::Gt, absolute, zero))
            }
            _ => Ok(b.intrinsic(Intrinsic::JsonTruthy, vec![value])),
        })
    }
}
