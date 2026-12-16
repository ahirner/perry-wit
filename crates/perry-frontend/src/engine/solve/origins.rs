//! A value carries aliases or a scalar dependency. Layout representatives never identify objects.
use super::*;
use crate::engine::types::{
    EdgeId, ExprIdx, Interned, InvocationId, KeySpan, NameId, OriginId, OriginSetId, OriginUnion,
    OriginWord, ProjectionId, PropertySpan,
};
use rustc_hash::{FxBuildHasher, FxHashMap};

type PropertySet = indexmap::IndexSet<(Part, Property), FxBuildHasher>;
type OriginSets = Interned<OriginSetId, Box<[OriginWord]>, FxBuildHasher>;

mod apply;
mod exposure;
mod projections;
mod values;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Value {
    pub(super) ty: Ty,
    pub(super) origin: Provenance,
}

impl Value {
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Members {
    Empty,
    One(OriginId),
    Set(OriginSetId),
}

impl Members {
    fn words(self, sets: &OriginSets) -> impl Iterator<Item = OriginWord> {
        let (one, rest): (_, &[_]) = match self {
            Self::Empty => (None, &[]),
            Self::One(id) => (Some(OriginWord::one(id)), &[]),
            Self::Set(key) => (None, &sets[key]),
        };
        one.into_iter().chain(rest.iter().copied())
    }
}

impl Provenance {
    fn field(base: Self, name: NameId) -> Self {
        match base {
            Self::Pending => Self::Pending,
            Self::Known(members) if members != Members::Empty => Self::Field(members, name),
            _ => Self::EMPTY,
        }
    }

    fn members(self) -> Members {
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum CallProbe {
    Known,
    Opaque,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Probe {
    Call(CallProbe),
    Field(NameId),
    Iterator,
    Holes,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Inventory {
    Own,
    Accessors,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Part {
    Data,
    Getter,
    Setter,
}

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

impl Property {
    fn overlaps(self, other: Self, types: &TypeTable) -> bool {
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
                matches!(perry_mir::array_index(types.name_str(name).as_bytes()), Some(i) if i as usize == position)
            }
            (Field(name), Element) | (Element, Field(name)) => {
                activation::numeric_name(types.name_str(name))
            }
            _ => self == other,
        }
    }
}

#[derive(Clone, Copy)]
enum PropertyOp {
    Get,
    Own,
    Copy { getter: bool },
    Set(Value),
}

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
    Inspect(Inventory),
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

use Part::{Data, Getter, Setter};
use Selector::Member;

impl Selector {
    pub(super) const COLLECTION: [Self; 2] = [Self::CollectionKey, Self::CollectionValue];

    fn property(self) -> Option<Property> {
        match self {
            Self::Member(_, k) | Self::Own(_, k) | Self::Enumerated(_, k) => Some(k),
            _ => None,
        }
    }

    // When both receiver and key are unknown, exposure covers the payload.
    // Its type still constrains storage, but it cannot identify a callback.
    fn residual(self, mut value: Value) -> Value {
        if matches!(
            self.property(),
            Some(Property::Any | Property::Argument(_) | Property::Index | Property::Symbol(None))
        ) {
            value.origin = Provenance::UNKNOWN;
        }
        value
    }

    fn overlaps(self, other: Self, types: &TypeTable) -> bool {
        use Selector::*;
        match (self, other) {
            (Member(x, a) | Own(x, a), Member(y, b)) => x == y && a.overlaps(b, types),
            (Absent(key), Member(Data, Property::Field(name)))
            | (Member(Data, Property::Field(name)), Absent(key)) => {
                key.overlaps(Property::Field(name), types)
            }
            _ => self == other,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ArgumentPack {
    All,
    Rest { first: u32, slot: LocId },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Port {
    Parameter(u32),
    Pack(ArgumentPack),
    Receiver,
    Binding(LocalIdx),
    Global,
    Class(ClassId, ClassHome),
    Function(BoxedId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Operation {
    Expression(ExprIdx),
    Pair(ExprIdx),
    Results(ExprIdx),
    Keyed(ExprIdx, Property),
    Invocation(InvocationId),
    Settler(BoxedId),
    Bound(ExprIdx),
    Binding(LocalIdx),
    External(LocalIdx),
    Generated(Option<ExprIdx>, Runtime),
    Recursive,
    Step(ExprIdx),
    Pack(ArgumentPack),
    Builtin(Home, Option<ExprIdx>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Role {
    Call(usize),
    Construct(usize),
    BoundCall,
    BoundConstruct,
    Get(Property),
    Set(Property),
}

impl From<usize> for Role {
    fn from(index: usize) -> Self {
        Self::Call(index)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Edge {
    caller: InstanceId,
    operation: Operation,
    role: Role,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Site {
    owner: InstanceId,
    operation: Operation,
    context: Option<(EdgeId, Option<EdgeId>)>,
}

impl Site {
    fn new(owner: InstanceId, operation: Operation) -> Self {
        Self {
            owner,
            operation,
            context: None,
        }
    }

    fn import(self, edge: EdgeId) -> Self {
        let context = match self.context {
            None => (edge, None),
            Some((parent, _)) => (edge, Some(parent)),
        };
        Self {
            context: Some(context),
            ..self
        }
    }

    fn allocate_at(self, edge: EdgeId, call: Site) -> Self {
        match (call.context, self.context) {
            (None, _) => self.import(edge),
            (Some((outer, _)), None) => self.import(edge).import(outer),
            (Some((outer, _)), Some(_)) => self.import(outer),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct InvocationKey {
    site: Site,
    role: Role,
    arity: usize,
    spread: Option<usize>,
}

#[derive(Clone, Copy)]
struct InvocationInputs {
    outcome: OriginId,
    key: InvocationKey,
    known: LocId,
    deferred: LocId,
    receiver: LocId,
    args: LocationSpan,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Origin<B = Provenance> {
    Input(InstanceId, Port),
    Alloc(Site),
    Load(Site, Selector, B),
    Invoke(InvocationId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Target {
    Named(OriginId),
    Residual(InstanceId),
}

impl Target {
    fn fact(self) -> Fact {
        match self {
            Self::Named(id) => Fact::Origin(id),
            Self::Residual(owner) => Fact::Effects(owner),
        }
    }
}

#[derive(Clone, Copy)]
struct Projection {
    address: (Target, Selector),
    slot: LocId,
    next: Option<ProjectionId>,
    indirect: Option<ProjectionId>,
}

impl std::borrow::Borrow<(Target, Selector)> for Projection {
    fn borrow(&self) -> &(Target, Selector) {
        &self.address
    }
}

impl std::hash::Hash for Projection {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.address.hash(state);
    }
}

impl PartialEq for Projection {
    fn eq(&self, other: &Self) -> bool {
        self.address == other.address
    }
}
impl Eq for Projection {}

#[derive(Default)]
pub(super) struct Scope {
    outputs: Option<OriginId>,
    residual: Option<ProjectionId>,
}

#[derive(Clone, Copy)]
enum Visibility {
    Private,
    Output(Option<OriginId>),
    Exposed(Option<OriginId>),
}

impl Visibility {
    fn exposed(self) -> bool {
        matches!(self, Self::Exposed(_))
    }

    fn next(self) -> Option<OriginId> {
        match self {
            Self::Private => None,
            Self::Output(next) | Self::Exposed(next) => next,
        }
    }
}

struct Object {
    name: Origin,
    visibility: Visibility,
    slots: Option<ProjectionId>,
}

impl Object {
    fn accepts_caller_properties(&self, delivery: Delivery) -> bool {
        !matches!(self.name, Origin::Alloc(_)) || delivery != Delivery::Never
    }

    fn new(name: Origin) -> Self {
        Self {
            name,
            visibility: Visibility::Private,
            slots: None,
        }
    }
}

#[derive(Clone, Copy)]
struct Iteration {
    source: ExprIdx,
    binding: LocalIdx,
    names: KeySpan,
}

/// Evaluated operands retain their values when a later write invalidates a projection.
#[derive(Default)]
pub(super) struct Observations {
    enumeration: FxHashMap<Operation, Iteration>,
    names: Pool<KeySpan, NameId>,
    properties: Pool<PropertySpan, (Part, Property)>,
    operands: FxHashMap<Operation, Value>,
}

impl Observations {
    pub(super) fn clear(&mut self) {
        self.names.clear();
        self.properties.clear();
        self.enumeration.clear();
        self.operands.clear();
    }

    fn bind_keys(
        &mut self,
        binding: LocalIdx,
        source: ExprIdx,
        entries: impl IntoIterator<Item = (NameId, Value)>,
    ) {
        let names = self.names.extend(entries.into_iter().map(|(key, value)| {
            self.operands
                .insert(Operation::Keyed(source, Property::Field(key)), value);
            key
        }));
        self.enumeration.insert(
            Operation::Binding(binding),
            Iteration {
                source,
                binding,
                names,
            },
        );
    }
}

#[derive(Default)]
struct ShapeReads {
    chain: Option<Provenance>,
    missing: Option<(Provenance, Provenance)>,
    own: Option<PropertySpan>,
    accessors: Option<PropertySpan>,
}

impl ShapeReads {
    fn inventory(&mut self, kind: Inventory) -> &mut Option<PropertySpan> {
        match kind {
            Inventory::Own => &mut self.own,
            Inventory::Accessors => &mut self.accessors,
        }
    }
}

#[derive(Default)]
pub(super) struct ReadCache {
    shapes: FxHashMap<Provenance, ShapeReads>,
    projections: FxHashMap<(Provenance, Selector), (Provenance, Provenance)>,
}

impl ReadCache {
    pub(super) fn clear(&mut self) {
        self.shapes.clear();
        self.projections.clear();
    }
}

#[derive(Default)]
pub(super) struct Origins {
    #[cfg(test)]
    work: tests::Work,
    pub(super) module: Option<InstanceId>,
    index: FxHashMap<Origin<()>, OriginId>,
    objects: IdxVec<OriginId, Object>,
    slots: Interned<ProjectionId, Projection, FxBuildHasher>,
    pub(super) scopes: IdxVec<InstanceId, Scope>,
    sets: OriginSets,
    scratch: OriginUnion,
    edges: Interned<EdgeId, Edge, FxBuildHasher>,
    images: FxHashMap<(EdgeId, OriginId), LocId>,
    candidates: FxHashMap<LocId, PropertySet>,
    reconfigured: BitSet,
    escaped_accessors: rustc_hash::FxHashSet<Option<NameId>>,
    calls: IdxVec<InvocationId, InvocationInputs>,
    requests: FxHashMap<InvocationKey, InvocationId>,
}

impl Origins {
    pub(super) fn sizes(&self) -> [usize; 5] {
        [
            self.objects.len(),
            self.sets.len(),
            self.slots.len(),
            self.edges.len(),
            self.images.len(),
        ]
    }

    fn owner(&self, name: Origin) -> InstanceId {
        match name {
            Origin::Input(owner, _) | Origin::Load(Site { owner, .. }, ..) => owner,
            Origin::Invoke(id) => self.calls[id].key.site.owner,
            Origin::Alloc(site) => site
                .context
                .map_or(site.owner, |(edge, _)| self.edges[edge].caller),
        }
    }

    fn next_entry(&self, head: &mut Option<ProjectionId>) -> Option<(Selector, LocId)> {
        let row = self.slots[(*head)?];
        *head = row.next;
        Some((row.address.1, row.slot))
    }

    fn entries(
        &self,
        mut head: Option<ProjectionId>,
    ) -> impl Iterator<Item = (Selector, LocId)> + '_ {
        std::iter::from_fn(move || self.next_entry(&mut head))
    }

    fn lookup(&self, base: OriginId, key: Selector) -> Option<LocId> {
        self.slots
            .lookup(&(Target::Named(base), key))
            .map(|row| row.slot)
    }

    // Named reads also see computed keys, array positions and deletions.
    fn indirect(&self, head: Option<ProjectionId>) -> Option<ProjectionId> {
        let row = self.slots[head?];
        match row.address.1 {
            Member(_, Property::Field(_)) => row.indirect,
            Member(..) | Selector::Absent(_) => head,
            _ => row.indirect,
        }
    }

    fn candidates(
        &self,
        target: Target,
        key: Selector,
    ) -> impl Iterator<Item = (Selector, LocId)> + '_ {
        let (exact, mut rows) = match key {
            Member(part, name @ Property::Field(_))
            | Selector::Own(part, name @ Property::Field(_)) => {
                (Some(Member(part, name)), self.head(target))
            }
            Member(..) | Selector::Own(..) | Selector::Enumerated(..) | Selector::Absent(_) => {
                (None, self.head(target))
            }
            _ => (Some(key), None),
        };
        let direct = exact.and_then(|k| self.slots.lookup(&(target, k)).map(|row| (k, row.slot)));
        direct.into_iter().chain(std::iter::from_fn(move || {
            if exact.is_some() {
                rows = self.indirect(rows);
            }
            self.next_entry(&mut rows)
        }))
    }

    fn head(&self, target: Target) -> Option<ProjectionId> {
        match target {
            Target::Named(id) => self.objects[id].slots,
            Target::Residual(owner) => self.scopes[owner].residual,
        }
    }

    fn ids(&self, origin: Provenance) -> impl Iterator<Item = OriginId> {
        origin.members().words(&self.sets).flat_map(OriginWord::ids)
    }

    /// Exposed objects can also observe writes made through an unknown receiver.
    fn targets(&self, reader: InstanceId, bases: Provenance) -> impl Iterator<Item = Target> {
        let mut ids = self.ids(bases);
        let mut residual = bases.is_open();
        std::iter::from_fn(move || {
            if let Some(id) = ids.next() {
                let object = &self.objects[id];
                debug_assert_eq!(self.owner(object.name), reader);
                residual |= object.visibility.exposed();
                Some(Target::Named(id))
            } else {
                std::mem::take(&mut residual).then_some(Target::Residual(reader))
            }
        })
    }

    pub(super) fn join(&mut self, a: Provenance, b: Provenance) -> Provenance {
        match (a, b) {
            (_, Provenance::Pending) => a,
            (Provenance::Pending, _) => b,
            _ if a == b => a,
            (Provenance::Field(left, x), Provenance::Field(right, y)) if x == y => {
                Provenance::field(
                    self.union(&[Provenance::Known(left), Provenance::Known(right)]),
                    x,
                )
            }
            _ => self.union(&[a, b]),
        }
    }

    /// Intern only the final set, even when a projection reads many overlapping slots.
    fn union(&mut self, sources: &[Provenance]) -> Provenance {
        let mut inputs = sources
            .iter()
            .copied()
            .filter(|&r| r != Provenance::Pending);
        let Some(first) = inputs.next() else {
            return Provenance::Pending;
        };
        let mut open = first.is_open();
        let mut members = first.members();
        let mut merging = false;
        for source in inputs {
            open |= source.is_open();
            let next = source.members();
            if next == Members::Empty || next == members {
                continue;
            }
            if members == Members::Empty {
                members = next;
                continue;
            }
            if !merging {
                self.scratch.extend(members.words(&self.sets));
                merging = true;
            }
            self.scratch.extend(next.words(&self.sets));
        }
        if merging {
            members = Members::Set(self.sets.intern(self.scratch.finish()));
        }
        if open {
            Provenance::Open(members)
        } else {
            Provenance::Known(members)
        }
    }
}

impl Reader {
    pub(super) fn site(self, origins: &Origins) -> (InstanceId, Option<Point>) {
        match self {
            Self::Body(id) => (id, None),
            Self::Callback(call) => (
                origins.calls[call].key.site.owner,
                Some(Point::Invocation(call)),
            ),
        }
    }
}

impl Facts {
    fn read_cache(&mut self, reader: InstanceId) -> &mut ReadCache {
        self.subscriptions.check_reader(reader);
        &mut self.cache
    }

    pub(super) fn include_callbacks(&self, work: &mut Worklist) {
        if work.is_empty() {
            return;
        }
        for id in self.origins.calls.ids() {
            let inputs = &self.origins.calls[id];
            if work.contains(Reader::Body(inputs.key.site.owner))
                && self.values[inputs.known].origin != Provenance::Pending
            {
                work.insert(Reader::Callback(id));
            }
        }
    }

    pub(super) fn callback_effect(&self, call: InvocationId) -> Fact {
        Fact::Origin(self.origins.calls[call].outcome)
    }

    fn invocation(&mut self, key: InvocationKey) -> InvocationId {
        if let Some(&call) = self.origins.requests.get(&key) {
            return call;
        }
        let outcome = self
            .origins
            .objects
            .push(Object::new(Origin::Invoke(self.origins.calls.next_id())));
        let inputs = InvocationInputs {
            outcome,
            key,
            known: self.alloc(Ty::BOTTOM),
            deferred: self.alloc(Ty::BOTTOM),
            receiver: self.alloc(Ty::BOTTOM),
            args: self.alloc_locations(std::iter::repeat_n(Ty::BOTTOM, key.arity)),
        };
        let call = self.origins.calls.push(inputs);
        self.origins.requests.insert(key, call);
        call
    }

    fn intern(&mut self, name: Origin) -> OriginId {
        let key = match name {
            Origin::Input(owner, port) => Origin::Input(owner, port),
            Origin::Alloc(site) => Origin::Alloc(site),
            Origin::Load(site, selector, _) => Origin::Load(site, selector, ()),
            Origin::Invoke(call) => return self.origins.calls[call].outcome,
        };
        if let Some(&id) = self.origins.index.get(&key) {
            if let (Origin::Load(site, selector, old), Origin::Load(_, _, added)) =
                (self.origins.objects[id].name, name)
            {
                let bases = self.origins.join(old, added);
                if bases != old {
                    self.origins.objects[id].name = Origin::Load(site, selector, bases);
                    self.mark(Fact::Origin(id));
                }
            }
            return id;
        }
        let id = self.origins.objects.push(Object::new(name));
        self.origins.index.insert(key, id);
        id
    }

    fn allocation(&mut self, site: Site) -> Provenance {
        Provenance::one(self.intern(Origin::Alloc(site)))
    }

    fn builtin(&mut self, owner: InstanceId, index: ExprIdx, home: Home) -> Provenance {
        self.allocation(Site::new(owner, Operation::Builtin(home, Some(index))))
    }

    fn input(&mut self, owner: InstanceId, port: Port) -> Provenance {
        Provenance::one(self.intern(Origin::Input(owner, port)))
    }

    /// Read a completed projection without creating facts. A free input has no
    /// checking evidence here, except for the unique module frame.
    pub(super) fn written_elements(&self, types: &mut TypeTable, origin: Provenance) -> Option<Ty> {
        let origins = &self.origins;
        let mut element = Ty::BOTTOM;
        if origin.is_open() {
            return None;
        }
        for origin in origins.ids(origin) {
            let objects = match origins.objects[origin].name {
                Origin::Alloc(_) => Provenance::one(origin),
                Origin::Load(_, key, bases) => {
                    let Provenance::Known(Members::One(base)) = bases else {
                        return None;
                    };
                    let Origin::Input(_, Port::Binding(local)) = origins.objects[base].name else {
                        return None;
                    };
                    let binding = origins.index.get(&Origin::Alloc(Site::new(
                        origins.module?,
                        Operation::Binding(local),
                    )))?;
                    self.values[origins.lookup(*binding, key)?].origin
                }
                Origin::Input(..) | Origin::Invoke(_) => return None,
            };
            if objects.is_open() || objects.members() == Members::Empty {
                return None;
            }
            for object in origins.ids(objects) {
                if !matches!(origins.objects[object].name, Origin::Alloc(_)) {
                    return None;
                }
                let owner = origins.owner(origins.objects[object].name);
                for (key, slot) in origins
                    .targets(owner, Provenance::one(object))
                    .flat_map(|target| origins.entries(origins.head(target)))
                {
                    if key.overlaps(Member(Data, Property::Element), types) {
                        element = types.join(element, self.values[slot].ty);
                    }
                }
            }
        }
        (element != Ty::BOTTOM).then_some(element)
    }

    fn slot(&mut self, target: Target, key: Selector) -> LocId {
        if let Some(row) = self.origins.slots.lookup(&(target, key)) {
            return row.slot;
        }
        let next = self.origins.head(target);
        let slot = self.alloc(Ty::BOTTOM);
        let indirect = self.origins.indirect(next);
        let id = self.origins.slots.insert(Projection {
            address: (target, key),
            slot,
            next,
            indirect,
        });
        let head = Some(id);
        self.mark(target.fact());
        match target {
            Target::Named(id) => {
                self.origins.objects[id].slots = head;
                if next.is_none() && !matches!(self.origins.objects[id].name, Origin::Invoke(_)) {
                    self.publish(id);
                }
            }
            Target::Residual(owner) => self.origins.scopes[owner].residual = head,
        }
        slot
    }

    fn publish(&mut self, id: OriginId) {
        let object = &self.origins.objects[id];
        // Allocations travel with the return, throw or store that reaches them.
        if !matches!(object.name, Origin::Alloc(_))
            && matches!(object.visibility, Visibility::Private)
        {
            let owner = self.origins.owner(object.name);
            let previous = self.origins.scopes[owner].outputs.replace(id);
            self.origins.objects[id].visibility = Visibility::Output(previous);
            self.mark(Fact::Effects(owner));
        }
    }

    pub(super) fn write_origin(&mut self, loc: LocId, origin: Provenance) {
        debug_assert_eq!(loc, self.resolve(loc).0);
        let old = self.values[loc].origin;
        let next = self.origins.join(old, origin);
        if old != next {
            self.values[loc].origin = next;
            self.mark(Fact::Storage(loc));
        }
    }

    fn write_slot(&mut self, types: &mut TypeTable, slot: LocId, value: Value) -> bool {
        let old = self.values[slot];
        self.write(types, slot, value.ty);
        self.write_origin(slot, value.origin);
        old != self.values[slot]
    }
}

impl Origins {
    fn projections<'a>(
        &'a self,
        values: &'a IdxVec<LocId, Value>,
        types: &'a TypeTable,
        subscriptions: &'a mut Subscriptions,
        reader: InstanceId,
        target: Target,
        key: Selector,
    ) -> (Delivery, impl Iterator<Item = (Selector, Value)> + 'a) {
        let delivery = subscriptions.read(reader, target.fact());
        let rows = self
            .candidates(target, key)
            .filter_map(move |(field, slot)| {
                #[cfg(test)]
                self.work.visit_projection();
                let (selected, read) = match (key, field) {
                    (Selector::Enumerated(..), Member(part, name)) => {
                        let own = Selector::Enumerated(part, name);
                        (own, own)
                    }
                    _ if key.overlaps(field, types) => (field, key),
                    _ => return None,
                };
                subscriptions.read(reader, Fact::Storage(slot));
                let value = match target {
                    Target::Named(_) => values[slot],
                    Target::Residual(_) => read.residual(values[slot]),
                };
                Some((selected, value))
            });
        (delivery, rows)
    }
}
