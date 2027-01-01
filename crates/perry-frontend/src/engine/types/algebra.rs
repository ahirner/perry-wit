use super::{Ty, TyKind, TypeTable};
use perry_mir::ValueClass;

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures decides(self.now(a), self.now(b), out), out matches Some(j) ==> joins(a, b, j)))]
    pub(super) fn immediate_join(&self, a: Ty, b: Ty) -> Option<Ty> {
        use TyKind::{Boolean, BooleanLiteral, Int32, Literal, Number, NumberLiteral, String};
        let ((&a, left), (&b, right)) = (self.choices(a), self.choices(b));
        match (left, right) {
            _ if a == b => Some(a),
            (TyKind::Bottom, _) => Some(b),
            (_, TyKind::Bottom) => Some(a),
            (TyKind::Never, _) => Some(b),
            (_, TyKind::Never) => Some(a),
            (String, Literal(_)) | (Literal(_), String) => Some(Ty::STRING),
            (Boolean | BooleanLiteral(_), Boolean | BooleanLiteral(_)) => Some(Ty::BOOLEAN),
            _ if left.fits_int32() && right.fits_int32() => Some(Ty::INT32),
            (Number | Int32 | NumberLiteral(_), Number | Int32 | NumberLiteral(_)) => {
                Some(Ty::NUMBER)
            }
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == (self.look(ty) matches TyKind::Integer(d) && d.bits() == 64)))]
    pub(in crate::engine) fn wide_integer(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Integer(d) if d.bits() == 64)
    }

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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out == every(self.now(ty), |kind: TyKind| !kind.refers() && !(kind is Symbol)),
        out ==> forall |v: Content| #[trigger] admits(ty, v) ==> !(identified(v) || v is Symbol)))]
    pub(crate) fn scalar_or_absent(&self, ty: Ty) -> bool {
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == named(*self,ty), out matches Some(objects) ==> every(self.now(objects), |kind: TyKind| !kind.unnamed()) && forall |v: Content, r: nat| #[trigger] admits(ty, v) && #[trigger] carries(v, r) ==> admits(self.now(objects), Content::Object(r))))]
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

    /// The result of an operator that converts both operands to primitives. It concatenates
    /// strings if it `adds`, and computes with their numbers otherwise.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        forall |a: Content, b: Content, v: Content| #![trigger admits(left, a), admits(right, b), yields(adds, a, b, v)] admits(left, a) && admits(right, b) && yields(adds, a, b, v) ==> admits(out, v),
        refers(left) || refers(right) || admits(out, Content::Undefined) || (admits(out, Content::BigInt(0)) ==> admits(left, Content::BigInt(0)) && admits(right, Content::BigInt(0))) && forall |v: Content| #[trigger] admits(out, v) && v is String ==> adds))]
    pub(crate) fn operator_result(&mut self, adds: bool, left: Ty, right: Ty) -> Ty {
        let text = adds
            && (self.becomes(left, ValueClass::String, adds)
                || self.becomes(right, ValueClass::String, adds));
        let bigint = self.becomes(left, ValueClass::BigInt, adds)
            && self.becomes(right, ValueClass::BigInt, adds);
        let number = self.becomes(left, ValueClass::Number, adds)
            && self.becomes(right, ValueClass::Number, adds);
        if !(text || bigint || number) {
            return Ty::NUMBER;
        }
        self.union(&[
            if text { Ty::STRING } else { Ty::NEVER },
            if bigint { Ty::BIGINT } else { Ty::NEVER },
            if number { Ty::NUMBER } else { Ty::NEVER },
        ])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |v: Content, p: Content| #[trigger] admits(ty, v) && #[trigger] converts(v, p) && counts(class, adds, p) ==> out, out && class is BigInt ==> refers(ty) || admits(self.now(ty), Content::BigInt(0))))]
    fn becomes(&self, ty: Ty, class: ValueClass, adds: bool) -> bool {
        !self.alternatives(ty).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !self.look(*ty).may_become(class, adds)))]
            |ty: &Ty| -> bool { !self.form(*ty).may_become(class, adds) },
        )
    }
}

impl TyKind {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.may_become(class, adds)))]
    pub(crate) fn may_become(self, class: ValueClass, adds: bool) -> bool {
        match self.known_class() {
            _ if self.refers() => true,
            None | Some(ValueClass::Symbol) => false,
            Some(ValueClass::BigInt) => matches!(class, ValueClass::BigInt),
            Some(ValueClass::String) if adds => matches!(class, ValueClass::String),
            Some(_) => matches!(class, ValueClass::Number),
        }
    }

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
