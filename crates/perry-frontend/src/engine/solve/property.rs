use super::{InvocationId, LocalId, LocalIdx};
use crate::engine::types::{Form, NameId, OriginId, OriginSetId, Structure, Ty};
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as NameModel;

pub(super) trait Names: NameModel {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==self.spelling(name)))]
    fn bytes(&self, name: NameId) -> &[u8];

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.numeric_name(name)))]
    fn numeric(&self, name: NameId) -> bool;
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum CallProbe {
    Known,
    Opaque,
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Probe {
    Call(CallProbe),
    Field(NameId),
    Iterator,
    Holes,
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Inventory {
    Own,
    Accessors,
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Part {
    Data,
    Getter,
    Setter,
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Property {
    Field(NameId),
    Argument(u32),
    Symbol(Option<NameId>),
    Item(usize),
    Element,
    Index,
    Any,
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Write {
    Property(Option<OriginId>, Property),
    Reentry,
    Local(LocalId),
    Call(InvocationId),
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Selector {
    Member(Part, Property),
    Own(Part, Property),
    Enumerated(Part, Property),
    Prototype,
    Integrity,
    /// A deletion needs absence storage on fixed fields. Arrays track holes separately.
    Absent(Property),
    /// Only the caller can establish whether a symbolic input has this property.
    Lookup(Probe),
    Accessor,
    Iterated,
    Sent,
    Step,
    CollectionKey,
    CollectionValue,
    Fulfilled,
    Rejected,
    Capture(LocalIdx),
    Binding(LocalIdx),
    This,
    BoundTarget,
    Prefix,
}

impl Property {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=> ensures out==intersects(types,self,other),))]
    pub(super) fn overlaps<T: Names>(self, other: Self, types: &T) -> bool {
        use Property::*;
        match (self, other) {
            (Any, _)
            | (_, Any)
            | (Argument(_), _)
            | (_, Argument(_))
            | (Symbol(None), Symbol(_))
            | (Symbol(_), Symbol(None))
            | (Item(_), Element)
            | (Element, Item(_))
            | (Field(_) | Item(_) | Element, Index)
            | (Index, Field(_) | Item(_) | Element) => true,
            (Field(name), Item(position)) | (Item(position), Field(name)) => {
                matches!(perry_mir::array_index(types.bytes(name)), Some(i) if i as usize == position)
            }
            (Field(name), Element) | (Element, Field(name)) => types.numeric(name),
            _ => self == other,
        }
    }
}

impl Write {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=> ensures out==changes(types,self,base,field),))]
    pub(super) fn overlaps<T: Names>(self, base: OriginId, field: Property, types: &T) -> bool {
        matches!(self, Self::Property(target, key) if (target.is_none() || target == Some(base))
            && key.overlaps(field, types))
    }
}

use Part::Data;
impl Selector {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=> ensures out==matches_slot(types,self,other),))]
    pub(super) fn overlaps<T: Names>(self, other: Self, types: &T) -> bool {
        use Selector::*;
        match (self, other) {
            (Enumerated(..), Member(..)) => true,
            (Member(x, a) | Own(x, a), Member(y, b)) => x == y && a.overlaps(b, types),
            (Absent(key), Member(Data, Property::Field(name)))
            | (Member(Data, Property::Field(name)), Absent(key)) => {
                key.overlaps(Property::Field(name), types)
            }
            _ => self == other,
        }
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Value {
    pub(super) ty: Ty,
    pub(super) origin: Provenance,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Value {
    pub(super) fn pending(ty: Ty) -> Self {
        Self {
            ty,
            origin: Provenance::Pending,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(Value{ty:Ty::DYNAMIC,origin})))]
    pub(super) fn dynamic(origin: Provenance) -> Self {
        Self {
            ty: Ty::DYNAMIC,
            origin,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(Value{ty,origin:Provenance::EMPTY})))]
    pub(super) fn scalar(ty: Ty) -> Self {
        Self {
            ty,
            origin: Provenance::EMPTY,
        }
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) enum Provenance {
    #[default]
    Pending,
    Known(Members),
    Open(Members),
    /// An unmodified scalar argument can specialize a property key or stored value.
    Parameter(u32),
    /// A scalar depends on a field without aliasing the receiver.
    Field(Members, NameId),
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) enum Members {
    #[default]
    Empty,
    One(OriginId),
    Set(OriginSetId),
}

impl Provenance {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==self.sources()))]
    pub(super) fn members(self) -> Members {
        match self {
            Self::Pending | Self::Parameter(_) | Self::Field(..) => Members::Empty,
            Self::Known(members) | Self::Open(members) => members,
        }
    }

    pub(super) const EMPTY: Self = Self::Known(Members::Empty);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) const UNKNOWN: Self = Self::Open(Members::Empty);

    pub(super) fn one(id: OriginId) -> Self {
        Self::Known(Members::One(id))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==(self is Open)))]
    pub(super) fn is_open(self) -> bool {
        matches!(self, Self::Open(_))
    }
}

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as LiteralModel;

pub(super) trait Literals: Structure + Names + LiteralModel {
    type Context;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires crate::lattice::canonical(old(self)),
        ensures crate::records_spec::keeps_types(old(self),final(self)),final(self).spelling(out)==old(self).text(name),
    ))]
    fn intern_symbol(&mut self, ctx: &Self::Context, name: Self::Name) -> NameId;
}

impl Property {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==unknown(self)))]
    pub(super) fn unresolved(self) -> Self {
        match self {
            Self::Argument(_) => Self::Any,
            _ => self,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires valid_args(old(types),args@),
        ensures crate::records_spec::keeps_types(old(types),final(types)),resolves(old(types),final(types),args@,spread,self,out),
    ))]
    pub(super) fn import_property<T: Literals>(
        self,
        types: &mut T,
        ctx: &T::Context,
        args: &[Value],
        spread: Option<usize>,
    ) -> Self {
        if let Self::Argument(index) = self {
            let i = index as usize;
            if matches!(spread,Some(start) if i>=start) {
                return self.unresolved();
            }
            if let Some(value) = args.get(i) {
                match (types.inspect(value.ty), value.origin) {
                    (Form::Literal(name), _) => return Self::Field(types.intern_symbol(ctx, name)),
                    (_, Provenance::Parameter(j)) => return Self::Argument(j),
                    _ => {}
                }
            }
        }
        self.unresolved()
    }
}

impl Selector {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires valid_args(old(types),args@),
        ensures crate::records_spec::keeps_types(old(types),final(types)),rebased(old(types),final(types),args@,spread,self,out),
    ))]
    pub(super) fn import_key<T: Literals>(
        self,
        types: &mut T,
        ctx: &T::Context,
        args: &[Value],
        spread: Option<usize>,
    ) -> Self {
        match self {
            Self::Member(p, k) => Self::Member(p, k.import_property(types, ctx, args, spread)),
            Self::Own(p, k) => Self::Own(p, k.import_property(types, ctx, args, spread)),
            Self::Enumerated(p, k) => {
                Self::Enumerated(p, k.import_property(types, ctx, args, spread))
            }
            Self::Absent(k) => Self::Absent(k.import_property(types, ctx, args, spread)),
            _ => self,
        }
    }
}
