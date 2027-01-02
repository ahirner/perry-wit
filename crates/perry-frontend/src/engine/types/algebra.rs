use super::{Ty, TyKind, TypeTable};
use perry_mir::ValueClass;

impl TypeTable {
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

    pub(crate) fn is_nullish_only(&self, ty: Ty) -> bool {
        self.alternatives(ty)
            .iter()
            .all(|ty| ty.absence().is_some())
    }

    pub(crate) fn is_vacant(&self, ty: Ty) -> bool {
        matches!(ty, Ty::BOTTOM | Ty::NEVER) || self.is_nullish_only(ty)
    }

    pub(crate) fn scalar_or_absent(&self, ty: Ty) -> bool {
        self.alternatives(ty).iter().all(|ty| {
            let kind = self.form(*ty);
            !kind.refers() && !matches!(kind, TyKind::Symbol)
        })
    }

    pub(crate) fn can_be_thrown_as_is(&self, ty: Ty) -> bool {
        matches!(self.form(ty), TyKind::At(_) | TyKind::Layout(_))
    }

    pub(crate) fn receivers(&self, ty: Ty) -> Option<Ty> {
        let objects = match self.form(ty) {
            TyKind::Caught(thrown) => thrown,
            _ => ty,
        };
        let named = self
            .alternatives(objects)
            .iter()
            .all(|ty| !self.form(*ty).unnamed());
        if named { Some(objects) } else { None }
    }

    pub(crate) fn may_reference(&self, ty: Ty) -> bool {
        self.alternatives(ty)
            .iter()
            .any(|ty| self.form(*ty).refers())
    }

    /// The result of an operator that converts both operands to primitives. It concatenates
    /// strings if it `adds`, and computes with their numbers otherwise.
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

    fn becomes(&self, ty: Ty, class: ValueClass, adds: bool) -> bool {
        self.alternatives(ty)
            .iter()
            .any(|ty| self.form(*ty).may_become(class, adds))
    }
}

impl TyKind {
    pub(crate) fn may_become(self, class: ValueClass, adds: bool) -> bool {
        match self.known_class() {
            _ if self.refers() => true,
            None | Some(ValueClass::Symbol) => false,
            Some(ValueClass::BigInt) => matches!(class, ValueClass::BigInt),
            Some(ValueClass::String) if adds => matches!(class, ValueClass::String),
            Some(_) => matches!(class, ValueClass::Number),
        }
    }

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
