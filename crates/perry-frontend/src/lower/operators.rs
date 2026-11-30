//! Operators: arithmetic, comparison, logical, unary and truthiness.
use super::*;
use crate::lower::coerce::result_carrier;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Equality {
    SameValue,
    SameValueZero,
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn same_value(
        &mut self,
        ctx: &mut Context,
        lhs: Value,
        rhs: Value,
        equality: Equality,
    ) -> Result<Value> {
        let signed_zero = self.boolean(ctx, equality == Equality::SameValue);
        if [lhs, rhs]
            .iter()
            .all(|v| v.get_type(ctx).deref(ctx).is::<FP64Type>())
        {
            return Ok(self.intrinsic(
                ctx,
                Intrinsic::NumberSameValue,
                vec![lhs, rhs, signed_zero],
            ));
        }
        let numeric = |v: Value| {
            matches!(
                Kind::of(ctx, present_type(ctx, v.get_type(ctx))),
                Some(Kind::Json | Kind::ValueUnion | Kind::Number | Kind::Exception)
            )
        };
        if numeric(lhs) && numeric(rhs) {
            return Ok(self.intrinsic(ctx, Intrinsic::JsonSameValue, vec![lhs, rhs, signed_zero]));
        }
        self.comparison_values(ctx, &CompareOp::Eq, lhs, rhs)
    }

    /// `left op right` for arithmetic operators and string concatenation.
    pub(super) fn binary_expression(
        &mut self,
        ctx: &mut Context,
        op: &BinaryOp,
        left: &'s Expr,
        right: &'s Expr,
    ) -> Result<Value> {
        let lhs = self.expression(ctx, left)?;
        let rhs = self.expression(ctx, right)?;
        self.binary_values(ctx, op, lhs, rhs)
    }

    fn binary_values(
        &mut self,
        ctx: &mut Context,
        op: &BinaryOp,
        lhs: Value,
        rhs: Value,
    ) -> Result<Value> {
        let kinds = [lhs, rhs].map(|v| Kind::of(ctx, present_type(ctx, v.get_type(ctx))));
        let boxed = kinds
            .iter()
            .any(|k| matches!(k, Some(Kind::ValueUnion | Kind::Json)));
        if boxed
            && let Some(intrinsic) = match op {
                BinaryOp::Add => Some(Intrinsic::JsonAdd),
                BinaryOp::Sub => Some(Intrinsic::JsonSub),
                BinaryOp::Mul => Some(Intrinsic::JsonMul),
                BinaryOp::Div => Some(Intrinsic::JsonDiv),
                BinaryOp::Mod => Some(Intrinsic::JsonRem),
                BinaryOp::Pow => Some(Intrinsic::JsonPow),
                _ => None,
            }
        {
            let result = self.intrinsic(ctx, intrinsic, vec![lhs, rhs]);
            if kinds.contains(&Some(Kind::ValueUnion)) && !kinds.contains(&Some(Kind::Json)) {
                let target = if *op == BinaryOp::Add {
                    perry_mir::ValueUnionType::number_string(ctx).into()
                } else {
                    FP64Type::get(ctx).into()
                };
                return self.fit(ctx, result, target);
            }
            return Ok(result);
        }
        let string = |value: Value| {
            present_type(ctx, value.get_type(ctx))
                .deref(ctx)
                .is::<StringType>()
        };
        if matches!(op, BinaryOp::Add) && (string(lhs) || string(rhs)) {
            let lhs = self.display(ctx, lhs)?;
            let rhs = self.display(ctx, rhs)?;
            return Ok(self.emit_value(ConcatOp::new(ctx, lhs, rhs), ctx));
        }
        let boolean_number = |b: &mut Self, ctx: &mut Context, value: Value| -> Result<Value> {
            if Kind::of(ctx, value.get_type(ctx)) == Some(Kind::Boolean) {
                b.choose(
                    ctx,
                    FP64Type::get(ctx).into(),
                    value,
                    |b, ctx| Ok(b.number(ctx, 1.0)),
                    |b, ctx| Ok(b.number(ctx, 0.0)),
                )
            } else {
                Ok(value)
            }
        };
        let lhs = boolean_number(self, ctx, lhs)?;
        let rhs = boolean_number(self, ctx, rhs)?;
        let lhs = self.arithmetic(ctx, lhs);
        let rhs = self.arithmetic(ctx, rhs);
        Ok(match (op, kind(ctx, lhs)?, kind(ctx, rhs)?) {
            (op, Kind::Number, Kind::Number) => {
                if let Some(intrinsic) = match op {
                    BinaryOp::BitAnd => Some(Intrinsic::BitAnd),
                    BinaryOp::BitOr => Some(Intrinsic::BitOr),
                    BinaryOp::BitXor => Some(Intrinsic::BitXor),
                    BinaryOp::Shl => Some(Intrinsic::ShiftLeft),
                    BinaryOp::Shr => Some(Intrinsic::ShiftRight),
                    BinaryOp::UShr => Some(Intrinsic::ShiftRightUnsigned),
                    _ => None,
                } {
                    return Ok(self.intrinsic(ctx, intrinsic, vec![lhs, rhs]));
                }
                self.binary(ctx, Self::arithmetic_kind(op)?, lhs, rhs)
            }
            (
                op
                @ (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod),
                Kind::BigInt,
                Kind::BigInt,
            ) => self.binary(ctx, Self::arithmetic_kind(op)?, lhs, rhs),
            (BinaryOp::Pow, Kind::BigInt, Kind::BigInt) => {
                self.intrinsic(ctx, Intrinsic::BigIntPow, vec![lhs, rhs])
            }
            (op, left_kind, right_kind) => {
                bail_diag!(
                    codes::UNSUPPORTED_OPERATOR,
                    "operator {op:?} on {} and {} is not supported yet",
                    left_kind.label(),
                    right_kind.label()
                )
            }
        })
    }

    fn arithmetic_kind(op: &BinaryOp) -> Result<BinaryKind> {
        Ok(match op {
            BinaryOp::Add => BinaryKind::Add,
            BinaryOp::Sub => BinaryKind::Sub,
            BinaryOp::Mul => BinaryKind::Mul,
            BinaryOp::Div => BinaryKind::Div,
            BinaryOp::Mod => BinaryKind::Rem,
            other => bail_diag!(
                codes::UNSUPPORTED_OPERATOR,
                "operator {other:?} is not supported yet"
            ),
        })
    }

    /// Lower `left op right` for strict equality and relational ordering operators.
    pub(super) fn comparison(
        &mut self,
        ctx: &mut Context,
        op: &CompareOp,
        left: &'s Expr,
        right: &'s Expr,
    ) -> Result<Value> {
        let (equality, loose) = match op {
            CompareOp::Eq => (Some(CompareKind::Eq), false),
            CompareOp::Ne => (Some(CompareKind::Ne), false),
            CompareOp::LooseEq => (Some(CompareKind::Eq), true),
            CompareOp::LooseNe => (Some(CompareKind::Ne), true),
            _ => (None, false),
        };
        if let Some(equality) = equality
            && let Some(value) = self.absence_test(ctx, equality, loose, left, right)?
        {
            return Ok(value);
        }
        if loose {
            bail_unsupported!("loose equality is not supported; use === or !==");
        }
        let lhs = self.expression(ctx, left)?;
        let rhs = self.expression(ctx, right)?;
        self.comparison_values(ctx, op, lhs, rhs)
    }

    pub(super) fn comparison_values(
        &mut self,
        ctx: &mut Context,
        op: &CompareOp,
        lhs: Value,
        rhs: Value,
    ) -> Result<Value> {
        let kind = match op {
            CompareOp::Eq => CompareKind::Eq,
            CompareOp::Ne => CompareKind::Ne,
            CompareOp::Lt => CompareKind::Lt,
            CompareOp::Le => CompareKind::Le,
            CompareOp::Gt => CompareKind::Gt,
            CompareOp::Ge => CompareKind::Ge,
            CompareOp::LooseEq | CompareOp::LooseNe => {
                bail_unsupported!("loose equality is not supported; use === or !==")
            }
        };
        let equality = matches!(kind, CompareKind::Eq | CompareKind::Ne);
        let types = [lhs, rhs].map(|v| present_type(ctx, v.get_type(ctx)));
        let boxed = types.iter().any(|ty| {
            matches!(
                Kind::of(ctx, *ty),
                Some(Kind::Json | Kind::Exception | Kind::ValueUnion)
            )
        });
        if boxed || types[0] != types[1] {
            if equality {
                for (optional, other) in [(lhs, rhs), (rhs, lhs)] {
                    if self.is_optional(ctx, optional)
                        && !self.is_optional(ctx, other)
                        && !matches!(self::kind(ctx, other)?, Kind::Json | Kind::Exception)
                    {
                        let absent = self.is_nullish(ctx, optional)?;
                        return self.choose(
                            ctx,
                            absent.get_type(ctx),
                            absent,
                            |b, ctx| Ok(b.boolean(ctx, kind == CompareKind::Ne)),
                            |b, ctx| {
                                let value = b.defined(ctx, optional)?;
                                b.comparison_values(ctx, op, value, other)
                            },
                        );
                    }
                }
                let equal = self.intrinsic(ctx, Intrinsic::JsonStrictEqual, vec![lhs, rhs]);
                return Ok(self.equality_result(ctx, kind, equal));
            }
            let order = self.intrinsic(ctx, Intrinsic::JsonOrder, vec![lhs, rhs]);
            let zero = self.number(ctx, 0.0);
            return Ok(self.compare(ctx, kind, order, zero));
        }
        if equality {
            let states = perry_mir::Absence::join_optional(
                absence(ctx, lhs.get_type(ctx)),
                absence(ctx, rhs.get_type(ctx)),
            );
            if let Some(states) = states {
                // Strict equality with `undefined` in play: compare as `T | undefined`.
                let left_inner = present_type(ctx, lhs.get_type(ctx));
                let target = perry_mir::OptionalType::get_with(ctx, left_inner, states).into();
                let lhs = self.fit(ctx, lhs, target)?;
                let rhs = self.fit(ctx, rhs, target)?;
                return Ok(self.compare(ctx, kind, lhs, rhs));
            }
        }
        let lhs = self.arithmetic(ctx, lhs);
        let rhs = self.arithmetic(ctx, rhs);
        let left_kind = self::kind(ctx, lhs)?;
        ensure_unsupported!(
            matches!(left_kind, Kind::Number | Kind::String | Kind::BigInt)
                || matches!(kind, CompareKind::Eq | CompareKind::Ne),
            "ordered comparison is only supported on numbers and strings"
        );
        Ok(self.compare(ctx, kind, lhs, rhs))
    }

    /// Strict or loose (in)equality with a `null` or `undefined` literal: a test of the other
    /// operand's absence state. `None` when neither side is such a literal.
    pub(super) fn absence_test(
        &mut self,
        ctx: &mut Context,
        equality: CompareKind,
        loose: bool,
        left: &'s Expr,
        right: &'s Expr,
    ) -> Result<Option<Value>> {
        let literal = |expr: &Expr| match expr {
            Expr::Null => Some(true),
            Expr::Undefined | Expr::Void(_) => Some(false),
            _ => None,
        };
        let (value, null) = match (literal(left), literal(right)) {
            (Some(a), Some(b)) => {
                self.effect(ctx, left)?;
                self.effect(ctx, right)?;
                return Ok(Some(
                    self.boolean(ctx, (loose || a == b) == (equality == CompareKind::Eq)),
                ));
            }
            (Some(null), None) => {
                self.effect(ctx, left)?;
                (self.expression(ctx, right)?, null)
            }
            (None, Some(null)) => {
                let value = self.expression(ctx, left)?;
                self.effect(ctx, right)?;
                (value, null)
            }
            (None, None) => return Ok(None),
        };
        let absent = self.absence_match(ctx, value, (!loose).then_some(null))?;
        Ok(Some(self.equality_result(ctx, equality, absent)))
    }

    /// Whether `value` is `null` or `undefined`.
    pub(super) fn is_nullish(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        self.absence_match(ctx, value, None)
    }

    /// Test `value` for `null` (`Some(true)`), `undefined` (`Some(false)`), or either (`None`).
    fn absence_match(
        &mut self,
        ctx: &mut Context,
        value: Value,
        null_only: Option<bool>,
    ) -> Result<Value> {
        let json = if value.get_type(ctx).deref(ctx).is::<ExceptionType>() {
            Some(self.box_json(ctx, value))
        } else {
            self.json_operand(ctx, value)
        };
        let check = |b: &mut Self, ctx: &mut Context, null: bool| match json {
            Some(value) => b.intrinsic(
                ctx,
                if null {
                    Intrinsic::JsonIsNull
                } else {
                    Intrinsic::JsonIsUndefined
                },
                vec![value],
            ),
            None if b.is_optional(ctx, value) && null => {
                b.emit_value(IsNullOp::new(ctx, value), ctx)
            }
            None if b.is_optional(ctx, value) => b.emit_value(IsUndefinedOp::new(ctx, value), ctx),
            None => b.boolean(ctx, false),
        };
        if let Some(null) = null_only {
            return Ok(check(self, ctx, null));
        }
        if json.is_none() && !self.is_optional(ctx, value) {
            return Ok(self.boolean(ctx, false));
        }
        let ty = IntegerType::get(ctx, 1, Signedness::Signless).into();
        let first = check(self, ctx, true);
        self.choose(
            ctx,
            ty,
            first,
            |b, ctx| Ok(b.boolean(ctx, true)),
            |b, ctx| Ok(check(b, ctx, false)),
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
        let no = self.boolean(ctx, false);
        self.compare(ctx, CompareKind::Eq, value, no)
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
            (lhs, self.is_nullish(ctx, lhs)?)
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
        let rhs = |b: &mut Self, ctx: &mut Context| {
            let depth = b.variant_guards.depth();
            if !matches!(op, LogicalOp::Coalesce) {
                b.variant_guards
                    .condition(left, matches!(op, LogicalOp::And));
            }
            let value = b.branch_operand(ctx, right, solved);
            b.variant_guards.truncate(depth);
            value
        };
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
    ) -> Result<Value> {
        if *op == UnaryOp::Not {
            let value = self.condition(ctx, operand)?;
            return Ok(self.not(ctx, value));
        }
        let value = self.expression(ctx, operand)?;
        let value = self.arithmetic(ctx, value);
        Ok(match (op, kind(ctx, value)?) {
            (UnaryOp::Neg, Kind::BigInt) => {
                self.intrinsic(ctx, Intrinsic::BigIntNegate, vec![value])
            }
            (UnaryOp::Neg, Kind::Number) => {
                // `0 - x` loses the sign of zero; `-1 * x` keeps IEEE negation.
                let minus_one = self.number(ctx, -1.0);
                self.binary(ctx, BinaryKind::Mul, minus_one, value)
            }
            (UnaryOp::Pos, Kind::Number) => value,
            (UnaryOp::BitNot, Kind::Number) => self.intrinsic(ctx, Intrinsic::BitNot, vec![value]),
            (UnaryOp::Pos, Kind::String) => {
                self.intrinsic(ctx, Intrinsic::StringToNumber, vec![value])
            }
            (op, _) => bail_diag!(
                codes::UNSUPPORTED_OPERATOR,
                "unary {op:?} on this type is not supported yet"
            ),
        })
    }

    /// The truthiness of `expr`, as a branch condition.
    pub(super) fn condition(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        if let Some(crate::engine::solve::SiteResolution::Selected(arm)) =
            self.site(expr)?.resolution
            && let Some((effect, operand)) = hir_compat::selected_operand(expr, arm)
        {
            if let Some(effect) = effect {
                self.effect(ctx, effect)?;
            }
            return self.condition(ctx, operand);
        }
        if self
            .shapes
            .specialization
            .instances
            .reference(self.frame.owner, expr)?
            .is_some()
            || matches!(expr, Expr::Closure { .. })
        {
            return Ok(self.boolean(ctx, true));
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
                |b, ctx| {
                    let mark = b.variant_guards.depth();
                    b.variant_guards.condition(left, is_and);
                    let value = b.condition(ctx, right);
                    b.variant_guards.truncate(mark);
                    value
                },
                |_, _| Ok(lhs),
            );
        }
        let value = self.expression(ctx, expr)?;
        self.truthy(ctx, value)
    }

    /// ECMAScript `ToBoolean`.
    pub(super) fn truthy(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if self.is_optional(ctx, value) {
            let ty = IntegerType::get(ctx, 1, Signedness::Signless).into();
            return self.match_optional(
                ctx,
                value,
                ty,
                |b, ctx| Ok(b.boolean(ctx, false)),
                |b, ctx| Ok(b.boolean(ctx, false)),
                |b, ctx, defined| b.truthy(ctx, defined),
            );
        }
        match kind(ctx, value)? {
            Kind::Boolean => Ok(value),
            Kind::String => {
                let length = self.emit_value(StringLenOp::new(ctx, value), ctx);
                let zero = self.i32(ctx, 0);
                Ok(self.compare(ctx, CompareKind::Ne, length, zero))
            }
            Kind::Number => {
                let zero = self.number(ctx, 0.0);
                let absolute = self.intrinsic(ctx, Intrinsic::MathAbs, vec![value]);
                Ok(self.compare(ctx, CompareKind::Gt, absolute, zero))
            }
            Kind::Json => Ok(self.intrinsic(ctx, Intrinsic::JsonTruthy, vec![value])),
            Kind::ValueUnion | Kind::BigInt => {
                let json = self.fit(ctx, value, JsonType::get(ctx).into())?;
                Ok(self.intrinsic(ctx, Intrinsic::JsonTruthy, vec![json]))
            }
            _ => Ok(self.boolean(ctx, true)),
        }
    }
}
