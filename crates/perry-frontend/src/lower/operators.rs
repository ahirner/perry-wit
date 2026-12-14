//! Operators: arithmetic, comparison, logical, unary and truthiness.
use super::*;
use crate::engine::builtins::Binary;
use crate::engine::types::{InstanceId, Ty};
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
        let json = match operation {
            Binary::Arithmetic(_, boxed) => Some(boxed),
            Binary::Power => Some(Intrinsic::JsonPow),
            Binary::Bitwise(_) => None,
        };
        if let Some(intrinsic) = json
            && (result == Ty::DYNAMIC
                || !matches!(result, Ty::STRING | Ty::BIGINT | Ty::NUMBER)
                || kinds
                    .iter()
                    .any(|k| matches!(k, Some(Kind::ValueUnion | Kind::Json))))
        {
            if result == Ty::DYNAMIC || kinds.contains(&Some(Kind::Json)) {
                let hint = operation.hint();
                let lhs = self.primitive_operand(ctx, lhs, hint)?;
                let rhs = self.primitive_operand(ctx, rhs, hint)?;
                return Ok(self.intrinsic(ctx, intrinsic, vec![lhs, rhs]));
            }
            let result = self.shapes.resolved_binding(result)?.carrier;
            let dynamic = |b: &mut Self, ctx: &mut Context| {
                let value = b.intrinsic(ctx, intrinsic, vec![lhs, rhs]);
                b.fit(ctx, value, result)
            };
            let Binary::Arithmetic(operation, _) = operation else {
                return dynamic(self, ctx);
            };
            let scalar = FP64Type::get(ctx).into();
            let (union, left) = match kinds {
                [Some(Kind::ValueUnion), _] if rhs.get_type(ctx) == scalar => (lhs, true),
                [_, Some(Kind::ValueUnion)] if lhs.get_type(ctx) == scalar => (rhs, false),
                _ => return dynamic(self, ctx),
            };
            let ty = present_type(ctx, union.get_type(ctx));
            if perry_mir::VariantType::of(ctx, ty)
                .to_diag(ctx)?
                .case(Kind::Number.label())
                != Some(Some(scalar))
            {
                return dynamic(self, ctx);
            }
            let tag = self.type_of(ctx, union)?;
            let number = self.string(ctx, Kind::Number.label());
            let numeric = self.compare(ctx, CompareKind::Eq, tag, number);
            return self.choose(
                ctx,
                result,
                numeric,
                |b, ctx| {
                    let value = b.defined(ctx, union)?;
                    let number =
                        b.emit_value(perry_mir::VariantPayloadOp::new(ctx, value, scalar), ctx);
                    let (lhs, rhs) = if left { (number, rhs) } else { (lhs, number) };
                    let value = b.binary(ctx, operation, lhs, rhs);
                    b.fit(ctx, value, result)
                },
                dynamic,
            );
        }
        if result == Ty::STRING {
            let lhs = self.display(ctx, lhs)?;
            let rhs = self.display(ctx, rhs)?;
            return Ok(self.emit_value(ConcatOp::new(ctx, lhs, rhs), ctx));
        }
        let operand = |b: &mut Self, ctx: &mut Context, value: Value| {
            if result == Ty::BIGINT
                || json.is_none()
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
            ) => return Ok(self.binary(ctx, kind, lhs, rhs)),
            ((Kind::Number, Kind::Number), Binary::Power) => Intrinsic::MathPow,
            ((Kind::BigInt, Kind::BigInt), Binary::Power) => Intrinsic::BigIntPow,
            ((Kind::Number, Kind::Number), Binary::Bitwise(intrinsic)) => intrinsic,
            ((left, right), _) => bail_diag!(
                codes::UNSUPPORTED_OPERATOR,
                "operator {op:?} on {} and {} is not supported yet",
                left.label(),
                right.label()
            ),
        };
        Ok(self.intrinsic(ctx, intrinsic, vec![lhs, rhs]))
    }

    /// Lower `left op right` for strict equality and relational ordering operators.
    pub(super) fn comparison(
        &mut self,
        ctx: &mut Context,
        op: &CompareOp,
        [left, right]: [&'s Expr; 2],
        conversions: [Option<InstanceId>; 2],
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
        let operands = [self.expression(ctx, left)?, self.expression(ctx, right)?];
        self.with_primitives(ctx, operands, conversions, |b, ctx, [lhs, rhs]| {
            b.comparison_values(ctx, op, lhs, rhs)
        })
    }

    /// Lower `left op right` for strict equality between functions of the set `ty`, of which
    /// both operands can hold those in `shared`.
    pub(super) fn function_comparison(
        &mut self,
        ctx: &mut Context,
        op: &CompareOp,
        [left, right]: [&'s Expr; 2],
        [ty, shared]: [Ty; 2],
    ) -> Result<Value> {
        let kind = match op {
            CompareOp::Eq => CompareKind::Eq,
            CompareOp::Ne => CompareKind::Ne,
            CompareOp::LooseEq | CompareOp::LooseNe => {
                bail_unsupported!("loose equality is not supported; use === or !==")
            }
            _ => bail_internal!("ordered comparison of functions"),
        };
        let callable = self
            .shapes
            .callable_type(ty)?
            .ok_or_else(|| internal!("function set without a callable type"))?;
        let record = perry_mir::typed::<RecordType>(ctx, present_type(ctx, callable))
            .ok_or_else(|| internal!("callable type without a record"))?;
        let cases = record.deref(ctx).fields().to_diag(ctx)?.to_vec();
        let types = &self.shapes.types.source;
        let shared: Vec<String> = types
            .func_members(&shared)
            .map(crate::engine::types::func_tag)
            .collect();
        let lhs = self.expression_with(ctx, left, Some(callable))?;
        let rhs = self.expression_with(ctx, right, Some(callable))?;
        let mut target = callable;
        for side in [lhs, rhs] {
            if let Some(states) = absence(ctx, side.get_type(ctx)) {
                target = super::coerce::admitting(ctx, target, states);
            }
        }
        let lhs = self.fit(ctx, lhs, target)?;
        let rhs = self.fit(ctx, rhs, target)?;
        let equal = self.function_equality(ctx, [lhs, rhs], &cases, &shared)?;
        Ok(self.equality_result(ctx, kind, equal))
    }

    /// Whether the function values `lhs` and `rhs`, callables with `cases`, hold the same
    /// function with the same environment, which only the cases tagged in `shared` can. Each
    /// evaluation of a closure allocates its own environment.
    fn function_equality(
        &mut self,
        ctx: &mut Context,
        [lhs, rhs]: [Value; 2],
        cases: &[(String, TypeHandle)],
        shared: &[String],
    ) -> Result<Value> {
        let boolean = IntegerType::get(ctx, 1, Signedness::Signless).into();
        let done = self.result_block(ctx, boolean);
        for null in [true, false] {
            if let Some(absent) = self.sentinel_test(ctx, lhs, null) {
                let same = self
                    .sentinel_test(ctx, rhs, null)
                    .ok_or_else(|| internal!("function values of one type differ in absence"))?;
                self.yield_if(ctx, done, absent, [same]);
            }
            if let Some(absent) = self.sentinel_test(ctx, rhs, null) {
                let differ = self.boolean(ctx, false);
                self.yield_if(ctx, done, absent, [differ]);
            }
        }
        let (lhs, rhs) = (self.defined(ctx, lhs)?, self.defined(ctx, rhs)?);
        let several = cases.len() > 1;
        for (tag, payload) in cases.iter().filter(|(tag, _)| shared.contains(tag)) {
            let next = self.callable_case(ctx, several.then_some(lhs), tag)?;
            let differ = self.callable_case(ctx, several.then_some(rhs), tag)?;
            let equal =
                if perry_mir::typed::<RecordType>(ctx, present_type(ctx, *payload)).is_some() {
                    let a = self.record_field(ctx, lhs, tag)?;
                    let a = self.defined(ctx, a)?;
                    let b = self.record_field(ctx, rhs, tag)?;
                    let b = self.defined(ctx, b)?;
                    self.compare(ctx, CompareKind::Eq, a, b)
                } else {
                    self.boolean(ctx, true)
                };
            self.emit(BrOp::new(ctx, done, vec![equal]), ctx);
            if let Some(differ) = differ {
                self.switch_to(differ);
                let no = self.boolean(ctx, false);
                self.emit(BrOp::new(ctx, done, vec![no]), ctx);
            }
            if let Some(next) = next {
                self.switch_to(next);
            }
        }
        if !self.terminated(ctx) {
            // `lhs` holds a function that `rhs` cannot.
            let differ = self.boolean(ctx, false);
            self.emit(BrOp::new(ctx, done, vec![differ]), ctx);
        }
        self.switch_to(done);
        Ok(done.deref(ctx).get_argument(0))
    }

    /// Enter the case `tag` of `callable`, a callable with several cases, returning the block
    /// for the others. `None` for a callable with one case, which always holds it.
    fn callable_case(
        &mut self,
        ctx: &mut Context,
        callable: Option<Value>,
        tag: &str,
    ) -> Result<Option<Ptr<BasicBlock>>> {
        let Some(callable) = callable else {
            return Ok(None);
        };
        let present = FieldPresentOp::new(ctx, callable, tag.to_owned()).to_diag(ctx)?;
        let test = self.emit_value(present, ctx);
        Ok(Some(self.enter_case(ctx, test)))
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
        let [left, right] = types.map(|ty| Kind::of(ctx, ty));
        let boxed = [left, right]
            .iter()
            .any(|kind| matches!(kind, Some(Kind::Json | Kind::Exception | Kind::ValueUnion)));
        let optional_order = !equality
            && left != Some(Kind::Number)
            && (self.is_optional(ctx, lhs) || self.is_optional(ctx, rhs));
        if boxed || types[0] != types[1] || optional_order {
            let primitive = |kind| {
                matches!(
                    kind,
                    Some(Kind::Number | Kind::Boolean | Kind::BigInt | Kind::String)
                )
            };
            if equality && left != right && primitive(left) && primitive(right) {
                // Primitives of distinct kinds are equal only when both are absent alike.
                let boolean = IntegerType::get(ctx, 1, Signedness::Signless).into();
                let undefined = self.is_undefined(ctx, lhs)?;
                let equal = self.choose(
                    ctx,
                    boolean,
                    undefined,
                    |b, ctx| b.is_undefined(ctx, rhs),
                    |b, ctx| {
                        let null = b.is_null(ctx, lhs)?;
                        let otherwise = |b: &mut Self, ctx: &mut Context| Ok(b.boolean(ctx, false));
                        b.choose(ctx, boolean, null, |b, ctx| b.is_null(ctx, rhs), otherwise)
                    },
                )?;
                return Ok(self.equality_result(ctx, kind, equal));
            }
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
            let lhs = self.primitive_operand(ctx, lhs, "number")?;
            let rhs = self.primitive_operand(ctx, rhs, "number")?;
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
        let [lhs, rhs] = if !equality && matches!(left, Some(Kind::Number | Kind::Boolean)) {
            [
                self.convert_number(ctx, lhs, Intrinsic::JsonToNumber)?,
                self.convert_number(ctx, rhs, Intrinsic::JsonToNumber)?,
            ]
        } else {
            ensure_unsupported!(
                equality || matches!(left, Some(Kind::String | Kind::BigInt)),
                "ordered comparison is only supported on numbers and strings"
            );
            [lhs, rhs]
        };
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

    /// Whether `value` is `null`.
    pub(super) fn is_null(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        self.absence_match(ctx, value, Some(true))
    }

    /// Whether `value` is `undefined`: the test of a destructuring default, which a `NaN` does
    /// not pass.
    pub(super) fn is_undefined(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        self.absence_match(ctx, value, Some(false))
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
            Some(self.box_json(ctx, value)?)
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
                let negative = b.intrinsic(ctx, Intrinsic::BigIntNegate, vec![value]);
                if *op == UnaryOp::BitNot {
                    let one = b.bigint_literal(ctx, "1")?;
                    b.binary(ctx, BinaryKind::Sub, negative, one)
                } else {
                    negative
                }
            } else if *op == UnaryOp::BitNot {
                b.intrinsic(ctx, Intrinsic::BitNot, vec![value])
            } else {
                // Multiplication preserves the sign of a negated zero.
                let minus_one = b.number(ctx, -1.0);
                b.binary(ctx, BinaryKind::Mul, minus_one, value)
            };
            Ok([value])
        })?;
        Ok(result)
    }

    /// Apply ToNumeric once, preserving both the old and new values of an update.
    pub(super) fn map_numeric<const N: usize>(
        &mut self,
        ctx: &mut Context,
        value: Value,
        calculate: impl Fn(&mut Self, &mut Context, Value, bool) -> Result<[Value; N]>,
    ) -> Result<[Value; N]> {
        let ty = present_type(ctx, value.get_type(ctx));
        let target = match Kind::of(ctx, ty) {
            Some(Kind::BigInt) if !self.is_optional(ctx, value) => {
                let value = self.bigint_view(ctx, value);
                return calculate(self, ctx, value, true);
            }
            Some(Kind::ValueUnion)
                if perry_mir::VariantType::of(ctx, ty)
                    .to_diag(ctx)?
                    .case(Kind::BigInt.label())
                    .is_some() =>
            {
                ty
            }
            Some(Kind::Json | Kind::BigInt) => JsonType::get(ctx).into(),
            _ => {
                let value = self.convert_number(ctx, value, Intrinsic::JsonToNumber)?;
                return calculate(self, ctx, value, false);
            }
        };
        let value = self.primitive_operand(ctx, value, "number")?;
        let tag = self.type_of(ctx, value)?;
        let bigint = self.string(ctx, Kind::BigInt.label());
        let test = self.compare(ctx, CompareKind::Eq, tag, bigint);
        let yes = self.new_block(ctx, "bigint");
        let no = self.new_block(ctx, "number");
        let (join, values) = self.block_with_args(ctx, [target; N]);
        self.branch(ctx, test, yes, no);
        for (block, bigint) in [(yes, true), (no, false)] {
            self.switch_to(block);
            let input = if bigint {
                self.fit(ctx, value, BigIntType::get(ctx).into())?
            } else {
                self.convert_number(ctx, value, Intrinsic::JsonToNumber)?
            };
            let mut args = calculate(self, ctx, input, bigint)?;
            for item in &mut args {
                *item = self.fit(ctx, *item, target)?;
            }
            self.emit(BrOp::new(ctx, join, args.into()), ctx);
        }
        self.switch_to(join);
        Ok(values)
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
            .reference(self.frame.owner, expr)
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
                |b, ctx| b.condition(ctx, right),
                |_, _| Ok(lhs),
            );
        }
        let value = self.expression(ctx, expr)?;
        self.truthy(ctx, value)
    }

    /// ECMAScript `ToBoolean`.
    pub(super) fn truthy(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let ty = IntegerType::get(ctx, 1, Signedness::Signless).into();
        let falsy = |b: &mut Self, ctx: &mut Context| Ok(b.boolean(ctx, false));
        self.map_present(ctx, value, ty, falsy, falsy, |b, ctx, value| {
            match kind(ctx, value)? {
                Kind::Boolean => Ok(value),
                Kind::String => {
                    let length = b.emit_value(StringLenOp::new(ctx, value), ctx);
                    let zero = b.i32(ctx, 0);
                    Ok(b.compare(ctx, CompareKind::Ne, length, zero))
                }
                Kind::Number => {
                    let zero = b.number(ctx, 0.0);
                    let absolute = b.intrinsic(ctx, Intrinsic::MathAbs, vec![value]);
                    Ok(b.compare(ctx, CompareKind::Gt, absolute, zero))
                }
                Kind::Json | Kind::ValueUnion | Kind::BigInt | Kind::Exception => {
                    Ok(b.intrinsic(ctx, Intrinsic::JsonTruthy, vec![value]))
                }
                _ => Ok(b.boolean(ctx, true)),
            }
        })
    }
}
