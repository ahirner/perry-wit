use super::{Layout, Ty, TyKind, TypeTable, fields::Contents};
use perry_mir::{ValueKind, join::Monotone};

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires types.now(a) == a, types.now(b) == b, ensures settles(a, b, out), regroups(a, b, out)))]
pub(super) fn immediate(types: &TypeTable, a: Ty, b: Ty) -> Option<Ty> {
    match (a, b) {
        _ if a == b => Some(a),
        (Ty::BOTTOM, t) | (t, Ty::BOTTOM) => Some(t),
        (Ty::NEVER, t) | (t, Ty::NEVER) => Some(t),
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

/// Whether an object of a type can be a record or class instance, and whether it can be anything else.
pub(crate) struct Holders {
    pub(crate) record: bool,
    pub(crate) other: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out ==> forall |v: Content| #[trigger] admits(ty, v) ==> !(v is Symbol) && !identified(v)))]
    pub(crate) fn converts_to_text(&self, ty: Ty) -> bool {
        self.alternatives(ty).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == textual(self.now(*ty))))]
            |ty: &Ty| -> bool {
                let kind = self.form(*ty);
                !kind.refers() && !matches!(kind, TyKind::Symbol)
            },
        )
    }

    /// Whether a throw of this alternative needs to know that dynamic code reads what is thrown.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires !(form::<TyKind>(ty) is Union), ensures !out ==> forall |later: &Self| !(#[trigger] later.look(ty)).thrown_as_is()))]
    pub(crate) fn can_be_thrown_as_is(&self, ty: Ty) -> bool {
        matches!(
            self.kind(ty),
            TyKind::Layout(Layout::Record(_) | Layout::Dictionary(_) | Layout::Array(_))
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.record == can_be(self, ty, true), out.other == can_be(self, ty, false)))]
    pub(crate) fn holders(&self, ty: Ty) -> Holders {
        let mut found = Holders {
            record: false,
            other: false,
        };
        let members = self.alternatives(ty);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant found.record == (exists |i: int| 0 <= i < it.index@ && can_be_one(self, #[trigger] members@[i], true)), found.other == (exists |i: int| 0 <= i < it.index@ && can_be_one(self, #[trigger] members@[i], false))))]
        for &member in members {
            match self.kind(member).is_record() {
                Some(true) => found.record = true,
                Some(false) => found.other = true,
                None => {
                    found.record = true;
                    found.other = true;
                }
            }
        }
        found
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out ==> forall |v: Content| #[trigger] admits(ty, v) ==> v is Number))]
    pub(crate) fn converts_to_number(&self, ty: Ty) -> bool {
        matches!(
            self.form(ty),
            TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_)
        )
    }

    /// The type that names every object which a value of `ty` is or carries, unless one can stay unnamed.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(named) ==> covers(self.now(named), ty)))]
    pub(crate) fn receivers(&self, ty: Ty) -> Option<Ty> {
        let objects = match self.form(ty) {
            TyKind::Caught(thrown) => thrown,
            _ => ty,
        };
        let named = self.alternatives(objects).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !form::<TyKind>(self.now(*ty)).unnamed()))]
            |ty: &Ty| -> bool { !self.form(*ty).unnamed() },
        );
        if named { Some(objects) } else { None }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == refers(ty)))]
    pub(crate) fn may_reference(&self, ty: Ty) -> bool {
        self.contents(ty).reference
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
