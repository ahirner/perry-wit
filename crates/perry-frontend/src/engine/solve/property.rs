use super::LocalIdx;
use crate::engine::relation::OriginId;
use crate::engine::types::{NameId, Ty, TypeTable};
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Part {
    Data,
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
    Argument(u32),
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
    Reentry,
    Own(Part, Property),
    Enumerated(Part, Property),
    Prototype,
    Integrity,
    /// A deletion needs absence storage on fixed fields. Arrays track holes separately.
    Absent(Property),
    /// A descriptor definition (`Object.defineProperty` / `Reflect.defineProperty`) can install
    /// non-default attributes or accessors that fixed record or array layouts cannot represent.
    Reconfigured(Property),
    Has(Property),
    Holes,
    Accessor,
    Iterated,
    Sent,
    Step,
    CollectionKey,
    CollectionValue,
    WeakTarget,
    Fulfilled,
    Rejected,
    Capture(LocalIdx),
    This,
    BoundTarget,
    Prefix,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
            let ghost a=representative(types,self);
            let ghost b=representative(types,other);
            assert(self.names(types,a) && other.names(types,a) ==> meets(types,self,other));
            assert(self.names(types,b) && other.names(types,b) ==> meets(types,self,other));
        }
        match (self, other) {
            (Any, _)
            | (_, Any)
            | (Argument(_), _)
            | (_, Argument(_))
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
            (Enumerated(..), Member(..) | Reentry) | (Member(Data, _) | Own(Data, _), Reentry) => {
                true
            }
            (Has(_), Prototype) => true,
            (Has(a), Member(_, b) | Absent(b)) => a.overlaps(b, types),
            (Holes, Absent(k)) => k.overlaps(Property::Element, types),
            (Has(_) | Holes, _) => false,
            (Member(x, a) | Own(x, a), Member(y, b)) => x == y && a.overlaps(b, types),
            (Member(Data, a) | Own(Data, a), Absent(b)) => a.overlaps(b, types),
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
    Open,
    Key(Property),
}

impl Property {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==canonical(self),forall |t:&TypeTable,n:Name| #[trigger] self.names(t,n) ==> out.names(t,n)))]
    pub(super) fn unresolved(self) -> Self {
        match self {
            Self::Argument(_) => Self::Any,
            _ => self,
        }
    }
}
