use super::{Ty, TyKind, TypeTable};
use perry_mir::ValueKind;

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(j) ==> joins(a, b, j) && (scalar(a) && scalar(b) ==> scalar(j))))]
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

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns nullish(ty)))]
    pub(crate) fn is_nullish_only(&self, ty: Ty) -> bool {
        self.alternatives(ty).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == ty.absence().is_some()))]
            |ty: &Ty| -> bool { ty.absence().is_some() },
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns ty == Ty::BOTTOM || ty == Ty::NEVER || nullish(ty)))]
    pub(crate) fn is_vacant(&self, ty: Ty) -> bool {
        matches!(ty, Ty::BOTTOM | Ty::NEVER) || self.is_nullish_only(ty)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out ==> forall |v: Content| #[trigger] admits(ty, v) ==> textual(v)))]
    pub(crate) fn converts_to_text(&self, ty: Ty) -> bool {
        self.alternatives(ty).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !(kind_of(self.now(*ty)).refers() || kind_of(self.now(*ty)) is Symbol)))]
            |ty: &Ty| -> bool {
                let kind = self.form(*ty);
                !kind.refers() && !matches!(kind, TyKind::Symbol)
            },
        )
    }

    /// Whether a throw of this alternative needs to know that dynamic code reads what is thrown.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires !(kind_of(ty) is Union), ensures !out ==> forall |later: &Self| !(#[trigger] later.look(ty)).thrown_as_is()))]
    pub(crate) fn can_be_thrown_as_is(&self, ty: Ty) -> bool {
        matches!(self.form(ty), TyKind::At(_) | TyKind::Layout(_))
    }

    /// The type that names every object which a value of `ty` is or carries, unless one can stay unnamed.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(objects) ==> named(self.now(objects)) && forall |v: Content, r: nat| #[trigger] admits(ty, v) && #[trigger] carries(v, r) ==> admits(self.now(objects), Content::Object(r))))]
    pub(crate) fn receivers(&self, ty: Ty) -> Option<Ty> {
        let objects = match self.form(ty) {
            TyKind::Caught(thrown) => thrown,
            _ => ty,
        };
        let named = self.alternatives(objects).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !kind_of(self.now(*ty)).unnamed()))]
            |ty: &Ty| -> bool { !self.form(*ty).unnamed() },
        );
        if named { Some(objects) } else { None }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == refers(ty)))]
    pub(crate) fn may_reference(&self, ty: Ty) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int| 0 <= i < it.index@ ==> !kind_of(#[trigger] alternatives(self.now(ty))[i]).refers()))]
        for &member in self.alternatives(ty) {
            if self.form(member).refers() {
                return true;
            }
        }
        false
    }
}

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
