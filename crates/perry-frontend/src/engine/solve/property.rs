use super::{
    InstanceId, InvocationId, LocId, LocalId, LocalIdx,
    events::Fact,
    sites::{Actuals, Invocation},
    subscriptions::{Notify, Subscriptions},
};
use crate::engine::types::{Form, NameId, OriginId, OriginSetId, Ty, TypeStore, materialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum CallProbe {
    Known,
    Opaque,
}

// Lookup slots use the settled empty type when a callback has no addressable arm.
impl CallProbe {
    pub(super) fn evidence(self) -> Ty {
        match self {
            Self::Opaque => Ty::NEVER,
            Self::Known => Ty::BOOLEAN,
        }
    }

    pub(super) fn observed(ty: Ty) -> Option<Self> {
        match ty {
            Ty::BOTTOM => None,
            Ty::NEVER => Some(Self::Opaque),
            _ => Some(Self::Known),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Probe {
    Field(NameId),
    Method(Property),
    Prototype(NameId),
    Holes,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Inventory {
    Own,
    Accessors,
}

#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Part {
    Data,
    Getter,
    Setter,
}

#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Write {
    Property(Option<OriginId>, Property),
    Reentry,
    Local(LocalId),
    Decrement(LocalId),
    Call(InvocationId),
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
    /// Only the caller can establish whether a symbolic input has this property.
    Lookup(Probe),
    Has(Property),
    Holes,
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

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Change {
    /// A guest write may shadow a built-in property.
    Protocol,
    /// A callback can install this key without a direct edge to the receiver.
    Indirect,
    /// A descriptor change can require dynamic storage on an escaped input.
    Descriptor,
}

type Edit = (Change, Property);

pub(super) struct Writer {
    pub invocation: Invocation,
    pub runtime: bool,
    pub constructor: bool,
}

#[derive(Default)]
pub(super) struct Changes(Vec<Vec<Edit>>);

impl Changes {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires usize::BITS == 64, self.indexed(), old(subs).ready(), crate::coverage::finite(rows),
        ensures self.probed(types, reader, target, key, rows.remaining(), *old(subs), *final(subs), out)))]
    pub(super) fn probe<T: TypeStore, V, H>(
        &self,
        types: &T,
        reader: InstanceId,
        target: Fact,
        key: Selector,
        rows: impl Iterator<Item = (Selector, LocId)>,
        subs: &mut Subscriptions<V, H>,
    ) -> Option<CallProbe> {
        let residual = matches!(target, Fact::Effects(_));
        let mut reentry = false;
        let mut opaque = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(),
            scan(types, target, key, it.seq().take(it.index@)) == (false, opaque, reentry)))]
        for (field, _) in rows {
            if key.overlaps(field, types) {
                if !residual || !field.erases_origin() {
                    return Some(CallProbe::Known);
                }
                opaque = true;
            }
            reentry |= field == Selector::Reentry;
        }
        if let Selector::Has(name) = key {
            opaque = opaque
                || residual
                    && reentry
                    && self.observes(types, Change::Indirect, name, subs, reader);
        }
        if opaque {
            Some(CallProbe::Opaque)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires usize::BITS == 64, old(self).indexed(), old(subs).ready(),
        ensures final(self).indexed(), old(self).installed(*final(self), site, base, local, field, *old(subs), *final(subs), *old(jobs), *final(jobs))))]
    pub(super) fn install<V, H, B: Notify>(
        &mut self,
        site: Writer,
        base: Provenance,
        local: Option<OriginId>,
        field: Selector,
        subs: &mut Subscriptions<V, H>,
        jobs: &mut B,
    ) {
        let key = match field {
            Selector::Member(_, key) => key,
            Selector::Prototype => Property::Any,
            _ => return,
        };
        if site.invocation.runs_natively(site.runtime) {
            return;
        }
        // A direct call substitutes the actual receiver. A boxed function or
        // constructor can also run without an edge back to this object.
        let escaped = match base {
            Provenance::Open(_) => true,
            Provenance::Known(Members::One(_) | Members::Set(_)) => {
                local.is_none() && (site.invocation.boxed() || site.constructor)
            }
            _ => false,
        };
        if escaped {
            self.record(Change::Indirect, key, subs, jobs);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires usize::BITS == 64, old(self).indexed(), old(subs).ready(),
        ensures final(self).indexed(), old(self).published(*final(self), kind, key, *old(subs), *final(subs), *old(jobs), *final(jobs))))]
    pub(super) fn record<V, H, B: Notify>(
        &mut self,
        kind: Change,
        key: Property,
        subs: &mut Subscriptions<V, H>,
        jobs: &mut B,
    ) {
        let target = Fact::Property(key.bucket());
        let row = materialize(&mut self.0, target.key().1, Vec::new);
        let entry = (kind, key.unresolved());
        if !row.contains(&entry) {
            row.push(entry);
            subs.announce(jobs, target, None);
        }
        proof! { old(self).preserve(*self, entry); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires usize::BITS == 64, self.indexed(), old(subs).ready(),
        ensures self.observed(types, kind, key, *old(subs), *final(subs), owner, out)))]
    pub(super) fn observes<T: TypeStore, V, H>(
        &self,
        types: &T,
        kind: Change,
        key: Property,
        subs: &mut Subscriptions<V, H>,
        owner: InstanceId,
    ) -> bool {
        let Some(id) = key.bucket() else {
            return true;
        };
        subs.subscribe(owner, Fact::Property(None), false);
        if self.touches(types, kind, key, None) {
            return true;
        }
        subs.subscribe(owner, Fact::Property(Some(id)), false);
        self.touches(types, kind, key, Some(id))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires usize::BITS == 64,
        ensures out == touched(types, self.row(name), kind, key)))]
    fn touches<T: TypeStore>(
        &self,
        types: &T,
        kind: Change,
        key: Property,
        name: Option<NameId>,
    ) -> bool {
        let Some(row) = self.0.get(Fact::Property(name).key().1) else {
            return false;
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant !touched(types, row@.take(it.index@ as int), kind, key)))]
        for &(change, stored) in row {
            if kind == change && stored.overlaps(key, types) {
                return true;
            }
        }
        false
    }
}

impl Property {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.channel()))]
    pub(super) fn bucket(self) -> Option<NameId> {
        match self {
            Self::Field(id) | Self::Symbol(id) => Some(id),
            _ => None,
        }
    }

    pub(super) fn item(i: usize) -> Self {
        if i < u32::MAX as usize {
            Self::Item(i as u32)
        } else {
            Self::Any
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(returns intersects(types, self, other)))]
    pub(super) fn overlaps<T: TypeStore>(self, other: Self, types: &T) -> bool {
        use Property::*;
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

impl Write {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self matches Write::Property(target, key) && (target.is_none() || target == Some(base)) && intersects(types, key, field)))]
    pub(super) fn overlaps<T: TypeStore>(self, base: OriginId, field: Property, types: &T) -> bool {
        matches!(self, Self::Property(target, key) if (target.is_none() || target == Some(base))
            && key.overlaps(field, types))
    }
}

use Part::Data;
impl Selector {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns erased(self)))]
    pub(super) fn erases_origin(self) -> bool {
        use Property::*;
        match self {
            Self::Member(_, k) | Self::Own(_, k) | Self::Enumerated(_, k) => {
                matches!(k, Any | Argument(_) | Index | AnySymbol)
            }
            _ => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns matches_slot(types, self, other)))]
    pub(super) fn overlaps<T: TypeStore>(self, other: Self, types: &T) -> bool {
        use Selector::*;
        match (self, other) {
            (Enumerated(..), Member(..) | Reentry) | (Member(Data, _) | Own(Data, _), Reentry) => {
                true
            }
            (Has(_), Prototype) => true,
            (Has(a), Member(_, b)) => a.overlaps(b, types),
            (Holes, Absent(k)) => k.overlaps(Property::Element, types),
            (Has(_) | Holes, _) => false,
            (Member(x, a) | Own(x, a), Member(y, b)) => x == y && a.overlaps(b, types),
            (Absent(key), Member(Data, Property::Field(name)))
            | (Member(Data, Property::Field(name)), Absent(key)) => {
                key.overlaps(Property::Field(name), types)
            }
            _ => self == other,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Value {
    pub(super) ty: Ty,
    pub(super) origin: Provenance,
}

impl Value {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures address(self, receiver, number, out)))]
    pub(super) fn computed_key<N, H, F, C>(
        self,
        receiver: Form<N, H, F, C>,
        number: bool,
    ) -> Option<Property> {
        match (self.ty, self.origin) {
            (Ty::BOTTOM, _) => None,
            (Ty::STRING, Provenance::Parameter(i)) => Some(Property::Argument(i)),
            _ if matches!(receiver, Form::Object { index: Some(_), .. }) => Some(Property::Index),
            _ if number => Some(Property::Element),
            _ if matches!(receiver, Form::Object { .. } | Form::ClassInst(_)) => {
                Some(Property::Index)
            }
            _ => Some(Property::Any),
        }
    }

    pub(super) fn pending(ty: Ty) -> Self {
        Self {
            ty,
            origin: Provenance::Pending,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (Value { ty: Ty::DYNAMIC, origin })))]
    pub(super) fn dynamic(origin: Provenance) -> Self {
        Self {
            ty: Ty::DYNAMIC,
            origin,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (Value { ty, origin: Provenance::EMPTY })))]
    pub(super) fn scalar(ty: Ty) -> Self {
        Self {
            ty,
            origin: Provenance::EMPTY,
        }
    }
}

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

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) enum Members {
    #[default]
    Empty,
    One(OriginId),
    Set(OriginSetId),
}

impl Provenance {
    pub(super) fn members(self) -> Members {
        match self {
            Self::Pending | Self::Parameter(_) | Self::Field(..) => Members::Empty,
            Self::Known(members) | Self::Open(members) => members,
        }
    }

    pub(super) const EMPTY: Self = Self::Known(Members::Empty);
    pub(super) const UNKNOWN: Self = Self::Open(Members::Empty);

    pub(super) fn one(id: OriginId) -> Self {
        Self::Known(Members::One(id))
    }

    pub(super) fn is_open(self) -> bool {
        matches!(self, Self::Open(_))
    }
}

impl Property {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns unknown(self)))]
    pub(super) fn unresolved(self) -> Self {
        match self {
            Self::Argument(_) => Self::Any,
            _ => self,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires valid_args(old(types), call.args@), ensures resolves(old(types), final(types), call, self, out)))]
    pub(super) fn import_property<T: TypeStore, H: Copy>(
        self,
        types: &mut T,
        ctx: &T::Context,
        call: Actuals<'_, H>,
    ) -> Self {
        let Self::Argument(index) = self else {
            return self;
        };
        let (fixed, _) = super::sites::supplied(call.args, call.spread);
        if let Some(value) = fixed.get(index as usize) {
            match (types.inspect(value.ty), value.origin) {
                (Form::Literal(name), _) => return Self::Field(types.intern_symbol(ctx, name)),
                (_, Provenance::Parameter(j)) => return Self::Argument(j),
                _ => {}
            }
        }
        self.unresolved()
    }
}

impl Selector {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires valid_args(old(types), call.args@), ensures rebased(old(types), final(types), call, self, out)))]
    pub(super) fn import_key<T: TypeStore, H: Copy>(
        mut self,
        types: &mut T,
        ctx: &T::Context,
        call: Actuals<'_, H>,
    ) -> Self {
        let key = match &mut self {
            Self::Member(_, k) => k,
            Self::Own(_, k) => k,
            Self::Enumerated(_, k) => k,
            Self::Absent(k) => k,
            Self::Reconfigured(k) => k,
            _ => return self,
        };
        *key = key.import_property(types, ctx, call);
        self
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires crate::coverage::finite(candidates), ensures direct(types, field, candidates.remaining(), out, true)))]
pub(super) fn exclusive_data<T: TypeStore>(
    types: &T,
    field: Property,
    candidates: impl Iterator<Item = (Selector, LocId)>,
) -> Option<LocId> {
    let mut slot = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(), direct(types, field, it.seq().take(it.index@), slot, false)))]
    for (selector, id) in candidates {
        match selector {
            Selector::Member(Part::Data, k) if k == field => slot = Some(id),
            Selector::Member(_, k) | Selector::Absent(k) | Selector::Reconfigured(k) => {
                if k.overlaps(field, types) {
                    return None;
                }
            }
            Selector::Prototype | Selector::Integrity | Selector::Reentry => return None,
            _ => {}
        }
    }
    slot
}
