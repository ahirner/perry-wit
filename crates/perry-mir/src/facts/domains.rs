//! Numeric domains and range operations used by the compositional solver.
use super::{ContextId, Fact, Integer, Precision, Range, Solver, State};
use crate::{attrs::BinaryKind, integers::MirInteger, join::Monotone, types::BigIntType};
use pliron::{builtin::types::FP64Type, context::Context, r#type::Typed, value::Value};

pub(super) fn arithmetic_range(
    kind: BinaryKind,
    lhs: Range,
    rhs: Range,
    precision: Precision,
) -> Range {
    let operator = kind.operator();
    if operator.yields_integers(precision) {
        lhs.combine(operator, rhs, precision)
    } else if lhs == Range::Bottom || rhs == Range::Bottom {
        Range::Bottom
    } else {
        Range::Unknown
    }
}

pub(super) fn precision(ctx: &Context, result: Value) -> Precision {
    if result.get_type(ctx).deref(ctx).is::<FP64Type>() {
        Precision::Double
    } else {
        Precision::Exact
    }
}

pub(super) fn comparison_domain(
    ctx: &Context,
    state: &State,
    inputs: &[Value; 2],
) -> Option<Integer> {
    let [a, b] = *inputs;
    let optional = crate::absence(ctx, a.get_type(ctx)).is_some()
        || crate::absence(ctx, b.get_type(ctx)).is_some();
    state.value(a).comparison(state.value(b), optional)
}

impl Solver {
    pub(super) fn arithmetic(
        &self,
        ctx: &Context,
        id: ContextId,
        inputs: impl Iterator<Item = Value>,
        result: Value,
    ) -> Fact {
        if let Some(integer) = Integer::from_type(ctx, result.get_type(ctx)) {
            return Fact::Integer(integer);
        }
        let state = &self.analysis.states[id];
        if state.preserves_original(result) {
            return Fact::Original;
        }
        let bigint = result.get_type(ctx).deref(ctx).is::<BigIntType>();
        let (mut has_original, mut negative) = (false, false);
        let mut common_int: Option<Integer> = None;
        for v in inputs {
            let fact = state.fact(v);
            negative |= !matches!(state.range(v), Range::Bounds(i) if i.lower >= 0);
            match fact {
                Fact::Bottom => return Fact::Bottom,
                Fact::Original => has_original = true,
                Fact::Integer(int) => common_int = common_int.join(Some(int)),
                Fact::Literal => {}
            }
        }
        if has_original && !(bigint && self.analysis.keys[id].specialize) {
            return Fact::Original;
        }
        if !self.analysis.keys[id].specialize {
            return if common_int.is_none() {
                Fact::Literal
            } else {
                Fact::Original
            };
        }
        if common_int.is_some() && negative && !bigint && state.is_constrained(result) {
            common_int = common_int.join(Some(Integer::I32));
        }
        common_int
            .join(state.width(result))
            .or(bigint.then_some(Integer::I64))
            .map_or(Fact::Literal, Fact::Integer)
    }
}
