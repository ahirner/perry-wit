use super::{
    Integer, Interval,
    demand::Demand,
    state::{Fact, Range},
};
use crate::binary::BinaryKind;

/// A declared integer instruction already wraps. This decision applies to operations on Number.
#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures admissible(kind,usage,inputs,exact,candidate,out)))]
fn specialize(
    kind: BinaryKind,
    usage: Demand,
    inputs: [Range; 2],
    exact: Range,
    candidate: Integer,
    previous: Fact,
    expanded: bool,
) -> Option<Integer> {
    if matches!(kind, BinaryKind::Mul) {
        let span = Interval::CONSECUTIVE_DOUBLES;
        if !matches!(exact,Range::Bounds(b) if span.lower<=b.lower && b.upper<=span.upper) {
            return None;
        }
    }
    if !matches!(usage, Demand::Observed(_)) {
        return Some(candidate);
    }
    let Range::Bounds(bounds) = exact else {
        return None;
    };
    if matches!(kind, BinaryKind::Mul)
        && matches!(inputs,[Range::Bounds(a),Range::Bounds(b)]
            if (a.lower < 0 && b.lower <= 0 && b.upper >= 0)
                || (b.lower < 0 && a.lower <= 0 && a.upper >= 0))
    {
        return None;
    }
    let width = bounds.include(candidate)?;
    if width == candidate || previous == Fact::Integer(width) || !expanded {
        Some(width)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures covers(args,out)))]
fn product(args: [Range; 2]) -> Range {
    let [Range::Bounds(a), Range::Bounds(b)] = args else {
        return if matches!(args, [Range::Bottom, _] | [_, Range::Bottom]) {
            Range::Bottom
        } else {
            Range::Unknown
        };
    };
    if a.lower == i128::MIN || a.upper == i128::MAX || b.lower == i128::MIN || b.upper == i128::MAX
    {
        return Range::Unknown;
    }
    let [Some(ll), Some(lu), Some(ul), Some(uu)] = [
        a.lower.checked_mul(b.lower),
        a.lower.checked_mul(b.upper),
        a.upper.checked_mul(b.lower),
        a.upper.checked_mul(b.upper),
    ] else {
        return Range::Unknown;
    };
    let span = Interval {
        lower: ll.min(lu).min(ul).min(uu),
        upper: ll.max(lu).max(ul).max(uu),
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { assert(args =~= [Range::Bounds(a),Range::Bounds(b)]); extrema(a,b,span); }
    Range::Bounds(span)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    admissible(kind,usage,inputs,out.0,candidate,out.1),
    (kind is Mul && out.1 is Some) ==> exact_for_all(inputs,usage,out.1.unwrap())
))]
pub(super) fn decide(
    kind: BinaryKind,
    usage: Demand,
    inputs: [Range; 2],
    candidate: Integer,
    previous: Fact,
    expanded: bool,
) -> (Range, Option<Integer>) {
    let span = arithmetic_range(kind, inputs[0], inputs[1]);
    let register = specialize(kind, usage, inputs, span, candidate, previous, expanded);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        Interval::consecutive();
    }
    (span, register)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures kind is Mul ==> covers([lhs,rhs],out)))]
pub(super) fn arithmetic_range(kind: BinaryKind, lhs: Range, rhs: Range) -> Range {
    if matches!(kind, BinaryKind::Mul) {
        return product([lhs, rhs]);
    }
    let (a, b) = match (lhs, rhs) {
        (Range::Bottom, _) | (_, Range::Bottom) => return Range::Bottom,
        (Range::Bounds(a), Range::Bounds(b)) => (a, b),
        _ => return Range::Unknown,
    };
    let b = match kind {
        BinaryKind::Sub => Interval {
            lower: negate_end(b.upper),
            upper: negate_end(b.lower),
        },
        BinaryKind::Add => b,
        _ => return Range::Unknown,
    };
    if (a.lower == i128::MIN && b.upper == i128::MAX)
        || (a.upper == i128::MAX && b.lower == i128::MIN)
    {
        return Range::Unknown;
    }
    Range::Bounds(Interval {
        lower: add_end(a.lower, b.lower, i128::MIN),
        upper: add_end(a.upper, b.upper, i128::MAX),
    })
}

/// The sum of two interval ends. Without a domain, `unbounded` (`i128::MIN` for lower ends,
/// `i128::MAX` for upper ends) stands for no bound and absorbs any addend.
fn add_end(a: i128, b: i128, unbounded: i128) -> i128 {
    if a == unbounded || b == unbounded {
        unbounded
    } else {
        match a.checked_add(b) {
            Some(n) => n,
            None => unbounded,
        }
    }
}

/// The negation of an interval end, mapping each unbounded end to the opposite one.
fn negate_end(end: i128) -> i128 {
    match end {
        i128::MIN => i128::MAX,
        i128::MAX => i128::MIN,
        end => -end,
    }
}
