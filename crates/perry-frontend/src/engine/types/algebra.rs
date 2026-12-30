use super::{Ty, TyKind, TypeTable};

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures decides(types.now(a), types.now(b), out), out matches Some(j) ==> joins(a, b, j)))]
pub(super) fn immediate(types: &TypeTable, a: Ty, b: Ty) -> Option<Ty> {
    use TyKind::{Boolean, BooleanLiteral, Int32, Literal, Number, NumberLiteral, String};
    let ((&a, left), (&b, right)) = (types.choices(a), types.choices(b));
    match (left, right) {
        _ if a == b => Some(a),
        (TyKind::Bottom, _) => Some(b),
        (_, TyKind::Bottom) => Some(a),
        (TyKind::Never, _) => Some(b),
        (_, TyKind::Never) => Some(a),
        (String, Literal(_)) | (Literal(_), String) => Some(Ty::STRING),
        (Boolean | BooleanLiteral(_), Boolean | BooleanLiteral(_)) => Some(Ty::BOOLEAN),
        _ if left.fits_int32() && right.fits_int32() => Some(Ty::INT32),
        (Number | Int32 | NumberLiteral(_), Number | Int32 | NumberLiteral(_)) => Some(Ty::NUMBER),
        _ => None,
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out ==> forall |v: Content| #[trigger] admits(ty, v) ==> !(identified(v) || v is Symbol)))]
    pub(crate) fn converts_to_text(&self, ty: Ty) -> bool {
        self.alternatives(ty).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !(self.look(*ty).refers() || self.look(*ty) is Symbol)))]
            |ty: &Ty| -> bool {
                let kind = self.form(*ty);
                !kind.refers() && !matches!(kind, TyKind::Symbol)
            },
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires !(kind_of(ty) is Union), ensures !out ==> forall |later: &Self| !(#[trigger] later.look(ty)).thrown_as_is()))]
    pub(crate) fn can_be_thrown_as_is(&self, ty: Ty) -> bool {
        matches!(self.form(ty), TyKind::At(_) | TyKind::Layout(_))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(objects) ==> every(self.now(objects), |kind: TyKind| !kind.unnamed()) && forall |v: Content, r: nat| #[trigger] admits(ty, v) && #[trigger] carries(v, r) ==> admits(self.now(objects), Content::Object(r))))]
    pub(crate) fn receivers(&self, ty: Ty) -> Option<Ty> {
        let objects = match self.form(ty) {
            TyKind::Caught(thrown) => thrown,
            _ => ty,
        };
        let named = self.alternatives(objects).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !self.look(*ty).unnamed()))]
            |ty: &Ty| -> bool { !self.form(*ty).unnamed() },
        );
        if named { Some(objects) } else { None }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns refers(ty)))]
    pub(crate) fn may_reference(&self, ty: Ty) -> bool {
        !self.alternatives(ty).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !self.look(*ty).refers()))]
            |ty: &Ty| -> bool { !self.form(*ty).refers() },
        )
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
