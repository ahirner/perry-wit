use super::LocalIdx;
use crate::engine::relation::OriginId;
use crate::engine::types::{NameId, Ty, TypeTable};
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Part {
    Data,
    Redefined,
    Defined,
    Retained,
    Descriptor,
    Restricted,
    Presence,
    Gap,
    Absent,
    Getter,
    Setter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Property {
    Field(NameId),
    Symbol(NameId),
    AnySymbol,
    Item(u32),
    Element,
    Index,
    Any,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Selector {
    Member(Part, Property),
    Prototype,
    /// A deletion needs absence storage on fixed fields. Arrays track holes separately.
    Absent(Property),
    Has(Property),
    Holes,
    Fulfilled,
    Rejected,
    Capture(LocalIdx),
}

impl Part {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.selector(key)))]
    pub(super) fn selector(self, key: Property) -> Selector {
        match self {
            Self::Gap => Selector::Absent(Property::Element),
            Self::Absent => Selector::Absent(key),
            Self::Presence => Selector::Has(key),
            _ => Selector::Member(self, key),
        }
    }
}

impl Property {
    pub(super) fn item(i: usize) -> Self {
        if i < u32::MAX as usize {
            Self::Item(i as u32)
        } else {
            Self::Any
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(returns overlap(types, self, other)))]
    pub(super) fn overlaps(self, other: Self, types: &TypeTable) -> bool {
        use Property::*;
        proof_decl! {
            let ghost k=match (self,other) {
                (Field(n),_)|(_,Field(n))=>Name::Text(types.spelling(n)),
                (Symbol(n),_)|(_,Symbol(n))=>Name::Symbol(n),
                _=>Name::Symbol(NameId(0)),
            };
            assert(self.names(types,k) && other.names(types,k) ==> meets(types,self,other));
        }
        match (self, other) {
            (Any, _)
            | (_, Any)
            | (AnySymbol, Symbol(_))
            | (Symbol(_), AnySymbol)
            | (Item(_), Element)
            | (Element, Item(_))
            | (Field(_) | Item(_) | Element, Index)
            | (Index, Field(_) | Item(_) | Element) => true,
            (Field(name), Item(position)) | (Item(position), Field(name)) => {
                matches!(perry_mir::array_index(types.bytes(name)), Some(i) if i == position)
            }
            (Field(name), Element) | (Element, Field(name)) => types.numeric(name),
            _ => self == other,
        }
    }
}

use Part::Data;
impl Selector {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns sees(types, self, other)))]
    pub(super) fn overlaps(self, other: Self, types: &TypeTable) -> bool {
        use Selector::*;
        match (self, other) {
            (Has(_), Prototype) => true,
            (Has(_), Member(Part::Restricted, _)) => false,
            (Has(a), Member(_, b) | Absent(b)) => a.overlaps(b, types),
            (Holes, Absent(k)) => k.overlaps(Property::Element, types),
            (Has(_) | Holes, _) => false,
            (Member(Data, a), Member(Part::Redefined | Part::Defined, b))
            | (
                Member(Data | Part::Getter | Part::Setter, a),
                Member(Part::Descriptor | Part::Retained, b),
            ) => a.overlaps(b, types),
            (Member(x, a), Member(y, b)) => x == y && a.overlaps(b, types),
            (Member(Data, a), Absent(b)) => a.overlaps(b, types),
            (Absent(key), Member(Data, Property::Field(name))) => {
                key.overlaps(Property::Field(name), types)
            }
            _ => self == other,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct Value {
    pub(super) ty: Ty,
    pub(super) origin: Provenance,
}

impl Value {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.object()))]
    pub(super) fn object(self) -> Option<OriginId> {
        match self.origin {
            Provenance::Object(o) => Some(o),
            _ => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.on(o)))]
    pub(super) fn on(self, o: OriginId) -> Self {
        Self {
            origin: Provenance::Object(o),
            ..self
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns Self::dynamic(origin)))]
    pub(super) fn dynamic(origin: Provenance) -> Self {
        Self {
            ty: Ty::DYNAMIC,
            origin,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns Self::scalar(ty)))]
    pub(super) fn scalar(ty: Ty) -> Self {
        Self {
            ty,
            origin: Provenance::Scalar,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Provenance {
    #[default]
    Scalar,
    Missing,
    Object(OriginId),
    Inherited(u32, NameId),
    Open,
    Key(Property),
}
