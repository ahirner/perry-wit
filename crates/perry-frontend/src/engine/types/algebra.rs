use super::{Ty, TyKind, TypeTable, fields::Contents};
use perry_mir::{ValueKind, join::Monotone};

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires types.now(a) == a, types.now(b) == b, ensures settles(a, b, out), regroups(a, b, out)))]
pub(super) fn immediate(types: &TypeTable, a: Ty, b: Ty) -> Option<Ty> {
    match (a, b) {
        _ if a == b => Some(a),
        (Ty::BOTTOM, t) | (t, Ty::BOTTOM) => Some(t),
        (Ty::NEVER, t) | (t, Ty::NEVER) => Some(t),
        (Ty::OPEN, _) | (_, Ty::OPEN) => Some(Ty::OPEN),
        (Ty::DYNAMIC, _) | (_, Ty::DYNAMIC) => Some(Ty::DYNAMIC),
        _ => {
            let left = types.form(a);
            let right = types.form(b);
            match (left.scalar(), right.scalar()) {
                (Some(ValueKind::Boolean), Some(ValueKind::Boolean)) => Some(left.widened(a)),
                (Some(ValueKind::String), Some(ValueKind::String))
                    if a == Ty::STRING || b == Ty::STRING =>
                {
                    Some(Ty::STRING)
                }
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out ==> within(narrow, wide)))]
    pub(crate) fn covers_alternatives(&self, wide: Ty, narrow: Ty) -> bool {
        let options = self.alternatives(wide);
        let inputs = self.alternatives(narrow);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int| 0 <= i < it.index@ ==> within(#[trigger] inputs@[i], wide)))]
        for &ty in inputs {
            if options.binary_search(&ty).is_err() && ty != Ty::NEVER {
                let form = self.form(ty);
                let carrier = if matches!(form.scalar(), Some(ValueKind::Number)) {
                    if options.binary_search(&Ty::NUMBER).is_ok() {
                        Ty::NUMBER
                    } else {
                        Ty::INT32
                    }
                } else {
                    form.widened(ty)
                };
                if options.binary_search(&carrier).is_err()
                    || !matches!(accepts(self, carrier, ty, Context::Result), Some(true))
                {
                    return false;
                }
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == nullish(ty)))]
    pub(crate) fn is_nullish_only(&self, ty: Ty) -> bool {
        self.alternatives(ty).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == absent(*ty).is_some()))]
            |ty: &Ty| -> bool { ty.absence().is_some() },
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == vacant(ty)))]
    pub(crate) fn is_vacant(&self, ty: Ty) -> bool {
        matches!(ty, Ty::BOTTOM | Ty::NEVER) || self.is_nullish_only(ty)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.reference == refers(ty), out.function == calls(ty)))]
    pub(crate) fn contents(&self, ty: Ty) -> Contents {
        let mut flags = Contents {
            reference: false,
            function: false,
            absent: None,
        };
        let members = self.alternatives(ty);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant flags.reference == (exists |i: int| 0 <= i < it.index@ && form::<TyKind>(#[trigger] members@[i]).refers()), flags.function == (exists |i: int| 0 <= i < it.index@ && runs(#[trigger] members@[i]))))]
        for &member in members {
            let kind = self.form(member);
            flags.reference |= kind.refers();
            flags.function |= self.callee(member).is_some();
            flags.absent = flags.absent.join(member.absence());
        }
        flags
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Context {
    Inferred,
    Result,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures context is Result && out == Some(true) ==> within(actual, expected)))]
pub(super) fn accepts(
    types: &TypeTable,
    expected: Ty,
    actual: Ty,
    context: Context,
) -> Option<bool> {
    let (expected, actual) = (types.canonical(expected), types.canonical(actual));
    if expected == actual || actual == Ty::NEVER {
        return Some(true);
    }
    if expected == Ty::DYNAMIC {
        return Some(true);
    }
    let wanted = types.form(expected).scalar();
    let source = types.form(actual);
    let given = source.scalar()?;
    if wanted.is_none() && expected != Ty::NEVER {
        return None;
    }
    if context == Context::Inferred
        && matches!(source, TyKind::BooleanLiteral(_) | TyKind::NumberLiteral(_))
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TyKind {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns integral(self)))]
    fn fits_int32(self) -> bool {
        match self {
            Self::Int32 => true,
            Self::NumberLiteral(bits) => matches!(
                perry_mir::integer_literal(f64::from_bits(bits)),
                Some(n) if i32::try_from(n).is_ok()
            ),
            _ => false,
        }
    }
}
