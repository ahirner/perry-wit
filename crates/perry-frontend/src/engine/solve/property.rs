use super::{
    InstanceId, InvocationId, LocId, LocalId, LocalIdx,
    events::Fact,
    facts::Subscriptions,
    scheduling::Worklist,
    sites::{Actuals, Invocation},
};
use crate::engine::types::{
    Layout, NameId, OriginId, OriginSetId, Ty, TyKind, TypeTable, materialize,
};
use pliron::context::Context;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
    /// A method that a call can reach, also a built-in one.
    Method(Property),
    /// A member that takes the place of the built-in one, on an object that can be a record or not.
    Hiding {
        key: Property,
        record: bool,
    },
    Prototype(Property),
    Holes,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Probe {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.selector()))]
    pub(super) fn selector(self) -> Selector {
        match self {
            Self::Field(name) => Selector::Has(Property::Field(name)),
            Self::Method(key) | Self::Hiding { key, .. } => Selector::Has(key),
            Self::Prototype(_) => Selector::Prototype,
            Self::Holes => Selector::Holes,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.asked()))]
    pub(super) fn asked(self) -> Option<Edit> {
        match self {
            Self::Field(name) => Some((Change::Record, Property::Field(name))),
            Self::Method(key) | Self::Hiding { key, record: true } => Some((Change::Record, key)),
            Self::Hiding { key, record: false } => Some((Change::Indirect, key)),
            Self::Prototype(_) => Some((Change::Prototype, Property::Any)),
            Self::Holes => None,
        }
    }

    /// The question to deny before a protocol reads the built-in member of a value of type `ty`.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures guards_protocol(types, ty, key, out)))]
    pub(super) fn protocol(types: &TypeTable, ty: Ty, key: Property) -> Option<Self> {
        if ty != Ty::BOTTOM && types.may_reference(ty) {
            Some(Self::Hiding {
                key,
                record: types.holders(ty).record,
            })
        } else {
            None
        }
    }

    /// The question to deny before a built-in member is used without a lookup.
    /// Without a name, only the prototype matters.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures guards(types, ty, reached, member, out)))]
    pub(super) fn guarding(
        types: &TypeTable,
        ty: Ty,
        member: Option<NameId>,
        reached: bool,
    ) -> Option<Self> {
        match member {
            _ if !reached => None,
            Some(name) => Some(Self::Hiding {
                key: Property::Field(name),
                record: types.holders(ty).record,
            }),
            None => Some(Self::Prototype(Property::Any)),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Inventory {
    Own,
    Accessors,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Part {
    Data,
    Getter,
    Setter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(in crate::engine) enum Property {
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
    /// The storage that a write through a value of unknown type needs.
    Reshaped(Needs),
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
    WeakTarget,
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
    /// A guest write can reach a record or class instance that another body reads.
    Record,
    /// A guest write can reach any object that another body reads.
    Indirect,
    /// The prototype of a possible built-in was replaced, which also changes every inherited key.
    Prototype,
    /// A descriptor change can require dynamic storage on an escaped input.
    Descriptor,
}

pub(super) type Edit = (Change, Property);

impl Change {
    /// What a write changes whose receiver has one of the types.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns through(types, receivers@)))]
    fn through(types: &TypeTable, receivers: &[Ty]) -> Self {
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int| 0 <= i < it.index@ ==> !can_be(types, #[trigger] receivers@[i], false)))]
        for &ty in receivers {
            if types.holders(ty).other {
                return Self::Indirect;
            }
        }
        Self::Record
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns covers(self, asked)))]
    fn covers(self, asked: Self) -> bool {
        self == asked
            || matches!(
                (self, asked),
                (Self::Indirect | Self::Prototype, Self::Record)
                    | (Self::Prototype, Self::Indirect)
            )
    }
}

pub(super) struct Body {
    pub invocation: Invocation,
    pub runtime: bool,
    pub constructor: bool,
    pub hosted: bool,
}

impl Body {
    /// Boxed functions, constructors and host entries can run without a call edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns detached(*self)))]
    pub(super) fn is_detached(&self) -> bool {
        self.invocation.boxed() || self.constructor || self.hosted
    }

    /// Whether an object can change without a caller that reports it to this body.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns unreported(*self, exposed, symbolic)))]
    pub(super) fn misses_changes(&self, exposed: bool, symbolic: bool) -> bool {
        exposed || symbolic && self.is_detached()
    }
}

#[derive(Default)]
pub(super) struct Changes(Vec<Vec<Edit>>);

impl Changes {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(), old(subs).ready(), finite(rows), ensures self.probed(types, reader, target is Effects, probe, rows.remaining(), *old(subs), *final(subs), out)))]
    pub(super) fn probe(
        &self,
        types: &TypeTable,
        reader: InstanceId,
        target: Fact,
        probe: Probe,
        rows: impl Iterator<Item = (Selector, LocId)>,
        subs: &mut Subscriptions,
    ) -> Option<CallProbe> {
        let key = probe.selector();
        let residual = matches!(target, Fact::Effects(_));
        let mut opaque = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(), scanned(types, residual, key, it.seq().take(it.index@), opaque)))]
        for (field, _) in rows {
            if key.overlaps(field, types) {
                if !residual || !field.erases_origin() {
                    return Some(CallProbe::Known);
                }
                opaque = true;
            }
        }
        if let Some((kind, name)) = probe.asked() {
            opaque = opaque || residual && self.observes(types, kind, name, subs, reader);
        }
        if opaque {
            Some(CallProbe::Opaque)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(), old(subs).ready(), ensures old(self).installed(*final(self), site, base, change, *old(subs), *final(subs), old(jobs)@, final(jobs)@)))]
    pub(super) fn install(
        &mut self,
        site: Body,
        base: Provenance,
        change: Option<Edit>,
        subs: &mut Subscriptions,
        jobs: &mut Worklist,
    ) {
        let Some((kind, key)) = change else {
            return;
        };
        let reachable = !matches!(base, Provenance::Known(Members::Empty));
        if reachable && !site.invocation.runs_natively(site.runtime) {
            self.record(kind, key, subs, jobs);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(), old(subs).ready(), ensures old(self).recorded(*final(self), kind, key, *old(subs), *final(subs), old(jobs)@, final(jobs)@)))]
    pub(super) fn record(
        &mut self,
        kind: Change,
        key: Property,
        subs: &mut Subscriptions,
        jobs: &mut Worklist,
    ) {
        let target = Fact::Property(key.bucket());
        let row = materialize(&mut self.0, target.key().1, Vec::new);
        let entry = (kind, key.unresolved());
        if !row.contains(&entry) {
            row.push(entry);
            subs.announce(jobs, target, None);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(), old(subs).ready(), ensures self.observed(types, kind, key, *old(subs), *final(subs), owner, out)))]
    pub(super) fn observes(
        &self,
        types: &TypeTable,
        kind: Change,
        key: Property,
        subs: &mut Subscriptions,
        owner: InstanceId,
    ) -> bool {
        let row = key.bucket();
        if row.is_none() && kind != Change::Prototype {
            return true;
        }
        subs.subscribe(owner, Fact::Property(None), false);
        if self.touches(types, kind, key, None) {
            return true;
        }
        if row.is_none() {
            return false;
        }
        subs.subscribe(owner, Fact::Property(row), false);
        self.touches(types, kind, key, row)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == self.known(types, kind, key, name)))]
    fn touches(
        &self,
        types: &TypeTable,
        kind: Change,
        key: Property,
        name: Option<NameId>,
    ) -> bool {
        let Some(row) = self.0.get(Fact::Property(name).key().1) else {
            return false;
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant !matched(types, row@.take(it.index@), kind, key)))]
        for &(change, stored) in row {
            if change.covers(kind) && stored.overlaps(key, types) {
                return true;
            }
        }
        false
    }
}

impl Property {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.bucket()))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns overlap(types, self, other)))]
    pub(super) fn overlaps(self, other: Self, types: &TypeTable) -> bool {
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

    /// The least length of a list of which this key names only items.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |n: u32| n < u32::MAX ==> (out <= n ==> #[trigger] confined(types, self, n as nat)) && (confined(types, self, n as nat) && inhabited(types, self) ==> out <= n)))]
    fn extent(self, types: &TypeTable) -> u32 {
        let position = match self {
            Self::Field(name) => perry_mir::array_index(types.bytes(name)),
            Self::Item(position) => Some(position),
            _ => None,
        };
        match position {
            Some(position) => position.saturating_add(1),
            None => u32::MAX,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures !out ==> misses(types, self, u32::MAX as nat), out && inhabited(types, self) ==> !misses(types, self, u32::MAX as nat)))]
    fn names_item(self, types: &TypeTable) -> bool {
        match self {
            Self::Field(name) => perry_mir::array_index(types.bytes(name)).is_some(),
            Self::Symbol(_) | Self::AnySymbol => false,
            _ => true,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Write {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self is Property && changes(types, self, base, field)))]
    pub(super) fn overlaps(self, base: OriginId, field: Property, types: &TypeTable) -> bool {
        match self {
            Self::Property(target, key) => {
                (target.is_none() || target == Some(base)) && key.overlaps(field, types)
            }
            _ => false,
        }
    }
}

use Part::Data;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Selector {
    /// The report of a write to `target`. Without a target, the write can change any object.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |t: &TypeTable| #[trigger] reports(t, self, target, out)))]
    pub(super) fn write(self, open: bool, target: Option<OriginId>) -> Option<Write> {
        match self {
            Self::Reentry => Some(Write::Reentry),
            Self::Member(Data, Property::Any) if open => Some(Write::Reentry),
            Self::Member(_, key) | Self::Absent(key) => Some(Write::Property(target, key)),
            Self::Prototype => Some(Write::Property(target, Property::Any)),
            _ => None,
        }
    }

    /// What a write to the selected member changes on a receiver of one of the types.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns written(types, receivers@, self, native)))]
    pub(super) fn change(self, types: &TypeTable, receivers: &[Ty], native: bool) -> Option<Edit> {
        match self {
            Self::Member(_, key) => Some((Change::through(types, receivers), key)),
            Self::Prototype if native => Some((Change::Prototype, Property::Any)),
            Self::Prototype => Some((Change::Indirect, Property::Any)),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns anonymous(self)))]
    pub(super) fn erases_origin(self) -> bool {
        use Property::*;
        match self {
            Self::Member(_, k) | Self::Own(_, k) | Self::Enumerated(_, k) => {
                matches!(k, Any | Argument(_) | Index | AnySymbol)
            }
            _ => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |t: &TypeTable, q: Selector| keyed(q) && #[trigger] sees(t, q, self) ==> out || indexed(q, self)))]
    pub(super) fn answers_other_keys(self) -> bool {
        match self {
            Self::Member(_, key) | Self::Absent(key) | Self::Reconfigured(key) => {
                !matches!(key, Property::Field(_))
            }
            Self::Reentry | Self::Prototype | Self::Own(..) => true,
            _ => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns sees(types, self, other)))]
    pub(super) fn overlaps(self, other: Self, types: &TypeTable) -> bool {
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |layout: Layout| compact(layout) ==> (#[trigger] out.met(layout) ==> keeps(types, layout, self)) && (spares(types, layout, self) ==> out.met(layout))))]
    pub(super) fn needs(self, types: &TypeTable) -> Needs {
        let length = match self {
            Self::Member(Data, key) => key.extent(types),
            Self::Absent(key) if !key.names_item(types) => 0,
            Self::Member(..) | Self::Absent(_) | Self::Reconfigured(_) | Self::Prototype => {
                u32::MAX
            }
            _ => 0,
        };
        let properties = match self {
            Self::Member(Data, key) => key.overlaps(Property::AnySymbol, types),
            Self::Member(..) | Self::Reconfigured(_) | Self::Prototype | Self::Integrity => true,
            _ => false,
        };
        Needs { length, properties }
    }

    /// What the storage of an object needs after dynamic code writes to it.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |layout: Layout| compact(layout) ==> (#[trigger] out.met(layout) ==> keeps(types, layout, self) && viewed(types, layout, self)) && (spares(types, layout, self) && viewed(types, layout, self) ==> out.met(layout))))]
    pub(super) fn dynamic_needs(self, types: &TypeTable) -> Needs {
        let needs = self.needs(types);
        match self {
            Self::Member(Data, _) => needs.join(Needs::of_list()),
            _ => needs,
        }
    }
}

/// What the storage of an object needs after a write.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct Needs {
    /// The least length of a list that the write neither resizes nor leaves with a hole.
    length: u32,
    /// Attributes, accessors, symbol keys, a prototype or an integrity level.
    properties: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Needs {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |layout: Layout| compact(layout) ==> #[trigger] out.met(layout) == !(layout is Tuple)))]
    pub(super) fn of_list() -> Self {
        Self {
            length: u32::MAX,
            properties: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |layout: Layout| #[trigger] out.met(layout) == (self.met(layout) && other.met(layout))))]
    pub(super) fn join(self, other: Self) -> Self {
        let length = if self.length < other.length {
            other.length
        } else {
            self.length
        };
        Self {
            length,
            properties: self.properties || other.properties,
        }
    }

    /// The layout that an object with `layout` has to take.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(next) => !self.met(layout) && self.met(next), None => self.met(layout) }))]
    pub(super) fn reshaped(self, types: &TypeTable, layout: Layout) -> Option<Layout> {
        match layout {
            Layout::Tuple(slots) if types.ty_slice(slots).len() < self.length as usize => {
                Some(Layout::Array(Ty::NEVER))
            }
            Layout::Dictionary(item) if self.properties && item != Ty::DYNAMIC => {
                Some(Layout::Dictionary(Ty::DYNAMIC))
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Value {
    pub(super) ty: Ty,
    pub(super) origin: Provenance,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Value {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(key) ==> names_all(final(types), self.ty, key)))]
    pub(super) fn computed_key(self, types: &mut TypeTable, ctx: &Context) -> Option<Property> {
        match (types.kind(self.ty), self.origin) {
            (TyKind::Bottom, _) => None,
            (TyKind::Literal(name), _) => Some(Property::Field(types.intern_symbol(ctx, name))),
            (TyKind::Symbol, _) => Some(Property::AnySymbol),
            (TyKind::String, Provenance::Parameter(i)) => Some(Property::Argument(i)),
            (TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_), _) => {
                Some(Property::Element)
            }
            _ if types.converts_to_text(self.ty) => Some(Property::Index),
            _ => Some(Property::Any),
        }
    }

    pub(super) fn pending(ty: Ty) -> Self {
        Self {
            ty,
            origin: Provenance::Pending,
        }
    }

    pub(super) fn dynamic(origin: Provenance) -> Self {
        Self {
            ty: Ty::DYNAMIC,
            origin,
        }
    }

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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

    /// Whether the value can be an object that the origin does not list.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures if out { may_be(self, None) } else { forall |object: Option<OriginId>| #[trigger] may_be(self, object) ==> lists(self, object) }))]
    pub(super) fn is_open(self) -> bool {
        matches!(self, Self::Open(_))
    }
}

impl Property {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns canonical(self)))]
    pub(super) fn unresolved(self) -> Self {
        match self {
            Self::Argument(_) => Self::Any,
            _ => self,
        }
    }

    /// The key that the caller passes for a key parameter of the callee.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures imported(final(types), fixed(call.args@, call.spread), self, out)))]
    pub(super) fn import_property(
        self,
        types: &mut TypeTable,
        ctx: &Context,
        call: Actuals<'_>,
    ) -> Self {
        let Self::Argument(index) = self else {
            return self;
        };
        let Some(value) = supplied(call.args, call.spread).0.get(index as usize) else {
            return Self::Any;
        };
        match (types.kind(value.ty), value.origin) {
            (TyKind::Literal(name), _) => Self::Field(types.intern_symbol(ctx, name)),
            (_, Provenance::Parameter(j)) => Self::Argument(j),
            _ => Self::Any,
        }
    }
}

/// An array spread stands for any number of arguments. Only the prefix has fixed positions.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.0@ == fixed(args@, spread), out.1 == if spread is None { Some(args.len()) } else { None }))]
pub(super) fn supplied<T>(args: &[T], spread: Option<usize>) -> (&[T], Option<usize>) {
    match spread {
        Some(i) => (&args[..i.min(args.len())], None),
        None => (args, Some(args.len())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Selector {
    pub(super) fn reconfigured(self) -> Option<Property> {
        let (Self::Member(Part::Getter | Part::Setter, key) | Self::Reconfigured(key)) = self
        else {
            return None;
        };
        match key {
            Property::AnySymbol | Property::Symbol(_) => None,
            _ => Some(key),
        }
    }

    /// The key of the members that the selector stores.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.stored_key()))]
    pub(super) fn stored_key(self) -> Option<Property> {
        match self {
            Self::Member(_, key)
            | Self::Own(_, key)
            | Self::Enumerated(_, key)
            | Self::Absent(key)
            | Self::Reconfigured(key) => Some(key),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures rekeyed(final(types), fixed(call.args@, call.spread), self, out)))]
    pub(super) fn import_key(
        self,
        types: &mut TypeTable,
        ctx: &Context,
        call: Actuals<'_>,
    ) -> Self {
        let Some(key) = self.stored_key() else {
            return self;
        };
        let key = key.import_property(types, ctx, call);
        match self {
            Self::Member(part, _) => Self::Member(part, key),
            Self::Own(part, _) => Self::Own(part, key),
            Self::Enumerated(part, _) => Self::Enumerated(part, key),
            Self::Absent(_) => Self::Absent(key),
            Self::Reconfigured(_) => Self::Reconfigured(key),
            _ => self,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires finite(candidates), ensures exclusive(types, field, candidates.remaining(), out)))]
pub(super) fn exclusive_data(
    types: &TypeTable,
    field: Property,
    candidates: impl Iterator<Item = (Selector, LocId)>,
) -> Option<LocId> {
    let mut slot = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(), sole(types, field, it.seq().take(it.index@), slot)))]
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
