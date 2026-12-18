use super::{Ty, TypeTable, records};
use perry_mir::ValueKind;

pub(super) fn immediate(types: &TypeTable, a: Ty, b: Ty) -> Option<Ty> {
    match (a, b) {
        (a, b) if a == b => Some(a),
        (Ty::BOTTOM, t) | (t, Ty::BOTTOM) => Some(t),
        (Ty::NEVER, t) | (t, Ty::NEVER) => Some(t),
        (Ty::OPEN, _) | (_, Ty::OPEN) => Some(Ty::OPEN),
        (Ty::DYNAMIC, _) | (_, Ty::DYNAMIC) => Some(Ty::DYNAMIC),
        _ => {
            let left = types.kind(a);
            let right = types.kind(b);
            match (left.scalar(), right.scalar()) {
                (Some(ValueKind::Boolean), Some(ValueKind::Boolean)) => Some(left.widened(a)),
                (Some(ValueKind::Number), Some(ValueKind::Number)) => {
                    Some(if left.fits_int32() && right.fits_int32() {
                        Ty::INT32
                    } else {
                        Ty::NUMBER
                    })
                }
                _ => None,
            }
        }
    }
}

pub(super) const MAX_TYPE_DEPTH: u8 = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode {
    Plain,
    Bounded,
    Reasons,
}

pub(super) fn merge(types: &mut TypeTable, a: Ty, b: Ty, mode: Mode) -> (Ty, bool) {
    if let Some(joined) = immediate(types, a, b) {
        return (joined, false);
    }
    let joined = if mode == Mode::Reasons {
        types.union(&[a, b])
    } else if let Some(record) = records::join_records(types, a, b) {
        record
    } else {
        types.join_distinct(a, b)
    };
    if mode == Mode::Plain {
        (joined, false)
    } else {
        let prior = types.entries[a].depth;
        let depth = types.entries[joined].depth;
        if prior > 0
            && depth > prior
            && types.alternatives(&joined).binary_search(&a).is_err()
            && types.contains_ty(joined, a)
        {
            (Ty::OPEN, true)
        } else if joined != b && depth > MAX_TYPE_DEPTH {
            (Ty::OPEN, false)
        } else {
            (joined, false)
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Context {
    Inferred,
    Result,
    Storage,
}

pub(super) fn accepts(
    types: &TypeTable,
    expected: Ty,
    actual: Ty,
    context: Context,
) -> Option<bool> {
    use super::Form;
    if expected == actual || actual == Ty::NEVER {
        return Some(true);
    }
    if expected == Ty::DYNAMIC {
        return Some(context != Context::Storage);
    }
    let wanted = types.kind(expected).scalar();
    let source = types.kind(actual);
    let given = source.scalar()?;
    if wanted.is_none() && expected != Ty::NEVER {
        return None;
    }
    if context == Context::Storage
        || (context == Context::Inferred
            && matches!(source, Form::BooleanLiteral(_) | Form::NumberLiteral(_)))
    {
        return Some(false);
    }
    if wanted == Some(given) && matches!(given, ValueKind::Number | ValueKind::Boolean) {
        let joined = immediate(types, expected, actual)?;
        return Some(joined == expected);
    }
    let wide = source.widened(actual);
    Some(expected == wide)
}

pub(super) fn covers(types: &TypeTable, wide: Ty, narrow: Ty) -> bool {
    let options = types.alternatives(&wide);
    let inputs = types.alternatives(&narrow);
    for &ty in inputs {
        if options.binary_search(&ty).is_err() && ty != Ty::NEVER {
            let form = types.kind(ty);
            let carrier = if form.scalar() == Some(ValueKind::Number) {
                if options.binary_search(&Ty::NUMBER).is_ok() {
                    Ty::NUMBER
                } else {
                    Ty::INT32
                }
            } else {
                form.widened(ty)
            };
            if options.binary_search(&carrier).is_err()
                || accepts(types, carrier, ty, Context::Result) != Some(true)
            {
                return false;
            }
        }
    }
    true
}

// A binary64 is an i32 exactly when its significand is divisible by the
// denominator, with separate cases for positive zero and -2^31.
fn integer_literal(bits: u64) -> bool {
    if bits == 0 || bits == 0xc1e0_0000_0000_0000 {
        return true;
    }
    let exponent = (bits >> 52) & 2047;
    if !(1023..1054).contains(&exponent) {
        return false;
    }
    let shift = 1075 - exponent;
    bits & ((1u64 << shift) - 1) == 0
}

impl super::TyKind {
    fn fits_int32(self) -> bool {
        match self {
            Self::Int32 => true,
            Self::NumberLiteral(bits) => integer_literal(bits),
            _ => false,
        }
    }
}
