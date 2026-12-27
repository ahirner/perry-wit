//! A value carries aliases or a scalar dependency. Layout representatives never identify objects.
use super::*;
use crate::engine::plans::{SiteRows, lookup};
use crate::engine::types::{
    Bitmap, ExprIdx, InvocationId, KeySpan, Keyed, NameId, OriginId, OriginNode, OriginSetId,
    OriginSets, OriginUnion, OriginWord, ProjectionId,
};
use perry_mir::join::Monotone;
use rustc_hash::{FxBuildHasher, FxHashMap};
use std::hash::BuildHasher;

pub(super) use super::property::{
    CallProbe, Inventory, Members, Part, Probe, Property, Provenance, Selector, Value,
};

type PropertySet = indexmap::IndexSet<(Part, Property), FxBuildHasher>;

use super::sites::{ArgumentPack, Operation, Role, Site};

mod apply;
mod exposure;
mod inventory;
mod projections;
mod slots;
mod walk;
use slots::{Cursor, Interest, Projection, Target};
mod values;

#[cfg(test)]
mod tests;

impl Members {
    #[inline]
    fn gather(self, sets: &OriginSets, scratch: &mut OriginUnion) {
        match self {
            Self::Set(id) => sets.accumulate(id, scratch),
            Self::One(id) => scratch.extend([OriginWord::one(id)]),
            Self::Empty => (),
        }
    }
}

impl Provenance {
    fn may_be_opaque(self) -> bool {
        self.is_open() || self == Self::EMPTY
    }

    fn field(base: Self, name: NameId) -> Self {
        match base {
            Self::Pending => Self::Pending,
            Self::Known(members) if members != Members::Empty => Self::Field(members, name),
            _ => Self::EMPTY,
        }
    }
}

/// The owner of the objects that exist once in a program.
fn everywhere() -> InstanceId {
    IdxVec::<InstanceId, ()>::default().next_id()
}

#[derive(Clone, Copy)]
enum PropertyOp {
    Get,
    Own,
    Copy(inventory::Parts),
    Set(Value),
}

use Part::{Data, Getter, Setter};
use Selector::Member;

impl Selector {
    pub(super) const COLLECTION: [Self; 2] = [Self::CollectionKey, Self::CollectionValue];
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Port {
    Parameter(u32),
    Pack(ArgumentPack),
    Receiver,
    Binding(LocalIdx),
    /// Every object that unknown code can reach.
    Unknown,
    Global,
    Class(ClassId, ClassHome),
    Function(BoxedId),
}

impl Site {
    fn expression(self) -> Option<ExprIdx> {
        match self.operation {
            Operation::Expression(index) | Operation::Keyed(index, _) => Some(index),
            _ => None,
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
    function: LocId,
    receiver: LocId,
    args: LocationSpan,
}

use slots::{Object, Origin};
impl Origin {
    fn identity(self) -> Origin<()> {
        match self {
            Self::Input(owner, port) => Origin::Input(owner, port),
            Self::Alloc(site) => Origin::Alloc(site),
            Self::Load(site, selector, _) => Origin::Load(site, selector, ()),
            Self::Invoke(call) => Origin::Invoke(call),
        }
    }
}

type Slots = Keyed<ProjectionId, (Target, Selector), Projection, FxBuildHasher>;
#[cfg(test)]
thread_local! { static SLOT_PROBES: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0,0)) }; }
impl Slots {
    fn row(&self, id: ProjectionId) -> (Selector, Projection) {
        #[cfg(test)]
        SLOT_PROBES.update(|(rows, keys)| (rows + 1, keys));
        let (&(_, key), &row) = self.row_at(id);
        (key, row)
    }
    fn locate(&self, address: (Target, Selector)) -> Option<ProjectionId> {
        #[cfg(test)]
        SLOT_PROBES.update(|(rows, keys)| (rows, keys + 1));
        self.id(&address)
    }
}

#[derive(Default)]
pub(super) struct Scope {
    ports: Vec<(Port, OriginId)>,
    pub(super) open: bool,
    /// Unknown code calls no built-in function.
    pub(super) builtin: bool,
}

impl Object {
    fn new(name: Origin) -> Self {
        Self {
            name,
            exposed: false,
            calls: Interest::Idle,
            properties: Interest::Idle,
            slots: None,
            feeds: None,
            denotes: None,
        }
    }
}

#[derive(Clone, Copy)]
struct Iteration {
    binding: LocalIdx,
    entries: KeySpan,
}

pub(super) enum KeySource {
    Element(InstanceId),
    Initializer,
}

/// Evaluated operands retain their values when a later write invalidates a projection.
#[derive(Default)]
pub(super) struct Observations {
    bindings: SiteRows<Iteration, LocalIdx>,
    alternatives: SiteRows<Iteration>,
    entries: Pool<KeySpan, (NameId, Value)>,
    operands: IdxVec<ExprIdx, Option<Value>>,
    evaluated: Vec<ExprIdx>,
}

impl Observations {
    fn operand(&self, site: ExprIdx) -> Option<Value> {
        *self.operands.get(site)?
    }

    pub(super) fn clear(&mut self) {
        self.bindings = SiteRows::default();
        self.alternatives = SiteRows::default();
        self.entries.clear();
        for site in self.evaluated.drain(..) {
            self.operands[site] = None;
        }
    }
}

pub(super) use inventory::ShapeReads;

#[derive(Default)]
pub(super) struct Origins {
    #[cfg(test)]
    work: tests::Work,
    pub(super) module: Option<InstanceId>,
    index: hashbrown::HashTable<OriginId>,
    objects: IdxVec<OriginId, Object>,
    slots: Slots,
    residual: Option<ProjectionId>,
    /// What unknown code writes to the objects that it reaches. A slot joins the types of its
    /// writes, and a dynamic value would hide the others.
    unknown_writes: indexmap::IndexMap<Selector, Vec<Ty>, FxBuildHasher>,
    pub(super) scopes: IdxVec<InstanceId, Scope>,
    sets: OriginSets,
    scratch: OriginUnion,
    /// The slots that code writes after it created their object.
    rewritten: BitSet,
    inventories: inventory::Inventories,
    literals: BitSet,
    exposed_sets: Bitmap,
    calls: Keyed<InvocationId, InvocationKey, InvocationInputs, FxBuildHasher>,
}

struct Targets {
    ids: walk::Walk,
    residual: bool,
}

impl Provenance {
    fn targets(self) -> Targets {
        Targets {
            ids: self.members().walk(),
            residual: self.is_open(),
        }
    }
}

impl Targets {
    /// Exposed objects can also observe writes made through an unknown receiver.
    fn next(&mut self, origins: &Origins) -> Option<Target> {
        if let Some(id) = self.ids.next(&origins.sets) {
            let object = &origins.objects[id];
            self.residual |= object.exposed;
            Some(Target::Named(id))
        } else {
            std::mem::take(&mut self.residual).then_some(Target::Residual)
        }
    }
}

#[inline]
fn same_origin_identity(name: Origin, key: Origin<()>) -> bool {
    match (name, key) {
        (Origin::Alloc(a), Origin::Alloc(b)) => a == b,
        (Origin::Load(sa, ka, _), Origin::Load(sb, kb, _)) => ka == kb && sa == sb,
        (Origin::Input(ia, pa), Origin::Input(ib, pb)) => ia == ib && pa == pb,
        (Origin::Invoke(a), Origin::Invoke(b)) => a == b,
        _ => false,
    }
}

impl Origins {
    pub(super) fn sizes(&self) -> [usize; 2] {
        [self.objects.len(), self.slots.len()]
    }

    fn find(&self, key: Origin<()>) -> Option<OriginId> {
        self.index
            .find(FxBuildHasher.hash_one(key), |&id| {
                same_origin_identity(self.objects[id].name, key)
            })
            .copied()
    }

    pub(super) fn caller(&self, call: InvocationId) -> InstanceId {
        self.calls.row_at(call).0.site.owner
    }

    fn owner(&self, name: Origin) -> InstanceId {
        match name {
            Origin::Input(owner, _)
            | Origin::Load(Site { owner, .. }, ..)
            | Origin::Alloc(Site { owner, .. }) => owner,
            Origin::Invoke(id) => self.calls[id].site.owner,
        }
    }

    fn entries(&self, head: Option<ProjectionId>) -> impl Iterator<Item = (Selector, LocId)> + '_ {
        let mut rows = Cursor::All(head);
        std::iter::from_fn(move || rows.entry(&self.slots))
    }

    #[cfg(test)]
    fn lookup(&self, base: OriginId, key: Selector) -> Option<LocId> {
        self.slots
            .get(&(Target::Named(base), key))
            .map(|row| row.slot)
    }

    fn head(&self, target: Target) -> Option<ProjectionId> {
        match target {
            Target::Named(id) => self.objects[id].slots,
            Target::Residual => self.residual,
        }
    }

    fn ids(&self, origin: Provenance) -> impl Iterator<Item = OriginId> {
        let mut ids = origin.members().walk();
        std::iter::from_fn(move || ids.next(&self.sets))
    }

    fn may_be(&self, origin: Provenance, id: OriginId) -> bool {
        origin.is_open() || self.ids(origin).any(|other| other == id)
    }

    #[inline]
    fn join_members(&mut self, a: Members, b: Members) -> Members {
        match (a, b) {
            (Members::Empty, m) | (m, Members::Empty) => m,
            (m, n) if m == n => m,
            (Members::Set(id), Members::One(x)) | (Members::One(x), Members::Set(id)) => {
                Members::Set(self.sets.include(id, OriginWord::one(x)))
            }
            (Members::Set(x), Members::Set(y)) => Members::Set(self.sets.merge(x, y)),
            (Members::One(x), Members::One(y)) => Members::Set(self.sets.pair(x, y)),
        }
    }

    #[inline]
    pub(super) fn join(&mut self, a: Provenance, b: Provenance) -> Provenance {
        match (a, b) {
            (_, Provenance::Pending) => a,
            (Provenance::Pending, _) => b,
            _ if a == b => a,
            (Provenance::Field(left, x), Provenance::Field(right, y)) if x == y => {
                Provenance::field(
                    self.join(Provenance::Known(left), Provenance::Known(right)),
                    x,
                )
            }
            _ => {
                let open = a.is_open() | b.is_open();
                let members = self.join_members(a.members(), b.members());
                if open {
                    Provenance::Open(members)
                } else {
                    Provenance::Known(members)
                }
            }
        }
    }

    /// An open set stands for every exposed object without listing it.
    pub(super) fn absorb(&mut self, origin: Provenance) -> Provenance {
        if !origin.is_open() || origin.members() == Members::Empty {
            return origin;
        }
        let private: Vec<_> = self
            .ids(origin)
            .filter(|&id| !self.objects[id].exposed)
            .map(Provenance::one)
            .collect();
        let private = self.union(&private);
        self.join(Provenance::UNKNOWN, private)
    }

    /// Intern only the final set, even when a projection reads many overlapping slots.
    fn union<'a>(&mut self, sources: impl IntoIterator<Item = &'a Provenance>) -> Provenance {
        let mut inputs = sources
            .into_iter()
            .copied()
            .filter(|&r| r != Provenance::Pending)
            .peekable();
        let Some(first) = inputs.next() else {
            return Provenance::Pending;
        };
        let mut open = first.is_open();
        let mut members = first.members();
        let mut merging = false;
        while let Some(source) = inputs.next() {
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
                if inputs.peek().is_none() {
                    members = self.join_members(members, next);
                    break;
                }
                self.scratch.start();
                members.gather(&self.sets, &mut self.scratch);
                merging = true;
            }
            next.gather(&self.sets, &mut self.scratch);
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
                origins.calls[call].site.owner,
                Some(Point::Invocation(call)),
            ),
            Self::Name(id) => (
                origins.owner(origins.objects[id].name),
                Some(Point::Name(id)),
            ),
        }
    }
}

impl Facts {
    pub(super) fn include_callbacks(&self, work: &mut Worklist) {
        if work.is_empty() {
            return;
        }
        for (id, key, inputs) in self.origins.calls.rows() {
            if Reader::Body(key.site.owner).pending(work)
                && self.values[inputs.function].origin != Provenance::Pending
            {
                work.insert(Reader::Callback(id));
            }
        }
        for (id, object) in self.origins.objects.iter_enumerated() {
            if object.denotes.is_some()
                && Reader::Body(self.origins.owner(object.name)).pending(work)
            {
                work.insert(Reader::Name(id));
            }
        }
    }

    fn invocation(&mut self, key: InvocationKey) -> InvocationId {
        if let Some(call) = self.origins.calls.id(&key) {
            return call;
        }
        let inputs = InvocationInputs {
            outcome: self.origins.objects.next_id(),
            function: self.alloc(Ty::BOTTOM),
            receiver: self.alloc(Ty::BOTTOM),
            args: self.alloc_locations(std::iter::repeat_n(Ty::BOTTOM, key.arity)),
        };
        let call = self.origins.calls.insert_row(key, inputs);
        self.origins.objects.push(Object::new(Origin::Invoke(call)));
        call
    }

    fn extend_load_bases(&mut self, id: OriginId, added: Members) {
        if let Origin::Load(site, selector, old) = self.origins.objects[id].name
            && old != added
        {
            let bases = self
                .origins
                .join(Provenance::Known(old), Provenance::Known(added))
                .members();
            if bases != old {
                self.origins.objects[id].name = Origin::Load(site, selector, bases);
                self.mark(Fact::Origin(id));
            }
        }
    }

    /// Whether the origin only names objects. A member of the global object is one itself.
    fn is_name(&self, name: Origin) -> bool {
        match name {
            Origin::Input(_, port) => matches!(
                port,
                Port::Parameter(_) | Port::Receiver | Port::Binding(_) | Port::Unknown
            ),
            Origin::Load(_, Member(Data, Property::Field(_)), Members::One(base)) => !matches!(
                self.origins.objects[base].name,
                Origin::Input(_, Port::Global)
            ),
            Origin::Load(..) => true,
            Origin::Alloc(_) | Origin::Invoke(_) => false,
        }
    }

    fn intern(&mut self, name: Origin) -> OriginId {
        if let Origin::Invoke(call) = name {
            return self.origins.calls.row_at(call).1.outcome;
        }
        let key = name.identity();
        if let Some(id) = self.origins.find(key) {
            if let Origin::Load(_, _, added) = name {
                self.extend_load_bases(id, added);
            }
            return id;
        }
        let id = self.origins.objects.push(Object::new(name));
        if self.is_name(name) {
            let denotes = self.alloc(Ty::BOTTOM);
            self.origins.objects[id].denotes = Some(denotes);
            if matches!(name, Origin::Input(..)) {
                let builtin = self.origins.scopes[self.origins.owner(name)].builtin;
                let feeds = self.alloc(if builtin { Ty::BOTTOM } else { Ty::DYNAMIC });
                self.origins.objects[id].feeds = Some(feeds);
            }
            self.pending.insert(Reader::Name(id));
        }
        self.origins
            .index
            .insert_unique(FxBuildHasher.hash_one(key), id, |&origin| {
                FxBuildHasher.hash_one(self.origins.objects[origin].name.identity())
            });
        id
    }

    fn allocation(&mut self, site: Site) -> Provenance {
        Provenance::one(self.intern(Origin::Alloc(site)))
    }

    fn builtin(&mut self, owner: InstanceId, index: ExprIdx, home: Home) -> Provenance {
        self.allocation(Site::new(owner, Operation::Builtin(home, Some(index))))
    }

    pub(super) fn creates(&self, body: InstanceId, id: OriginId) -> bool {
        matches!(self.origins.objects[id].name, Origin::Alloc(site) if site.owner == body)
    }

    /// Unknown code is one more name. It stands for the objects that it can reach.
    pub(super) fn reach_unknown(&mut self, id: OriginId) {
        let unknown = self.intern(Origin::Input(everywhere(), Port::Unknown));
        if let Some(objects) = self.origins.objects[unknown].denotes {
            self.write_origin(objects, Provenance::one(id));
        }
    }

    pub(super) fn open_ports(&mut self, owner: InstanceId) {
        if self.origins.scopes[owner].builtin
            || std::mem::replace(&mut self.origins.scopes[owner].open, true)
        {
            return;
        }
        for i in 0..self.origins.scopes[owner].ports.len() {
            self.open_port(self.origins.scopes[owner].ports[i].1);
        }
    }

    fn open_port(&mut self, id: OriginId) {
        let loc = match self.origins.objects[id].feeds {
            Some(feeds) => feeds,
            None => self.slot(Target::Named(id), Member(Data, Property::Element)),
        };
        self.write_origin(loc, Provenance::UNKNOWN);
    }

    fn register_port(&mut self, owner: InstanceId, port: Port, id: OriginId) {
        if self.origins.scopes[owner].ports.iter().any(|p| p.0 == port) {
            return;
        }
        self.origins.scopes[owner].ports.push((port, id));
        if self.origins.scopes[owner].open {
            self.open_port(id);
        }
        self.mark(Fact::Interface(owner));
    }

    fn input(&mut self, owner: InstanceId, port: Port) -> Provenance {
        let id = match port {
            Port::Global | Port::Class(..) | Port::Function(_) => {
                return Provenance::one(self.intern(Origin::Input(everywhere(), port)));
            }
            Port::Pack(pack) => self.intern(Origin::Alloc(Site::new(owner, Operation::Pack(pack)))),
            _ => self.intern(Origin::Input(owner, port)),
        };
        self.register_port(owner, port, id);
        Provenance::one(id)
    }

    fn slot(&mut self, target: Target, key: Selector) -> LocId {
        if let Some(row) = self.origins.slots.get(&(target, key)) {
            return row.slot;
        }
        let next = self.origins.head(target);
        let slot = self.alloc(Ty::BOTTOM);
        let id = slots::link(&mut self.origins.slots, target, key, slot, next);
        let head = Some(id);
        self.mark(target.fact());
        match target {
            Target::Named(id) => {
                if key == Selector::Prototype && !self.origins.objects[id].is_name() {
                    self.add_source(DynamicSource::AssignedPrototype);
                }
                self.origins.objects[id].slots = head;
                if let Member(part, name) = key {
                    self.publish_property(id, part, name);
                }
            }
            Target::Residual => self.origins.residual = head,
        }
        slot
    }

    fn rewrite(&mut self, slot: LocId) {
        if self.origins.rewritten.insert(slot.index()) {
            self.mark(Fact::Storage(slot));
        }
    }

    fn interest(
        &mut self,
        id: OriginId,
        offer: Interest,
        select: impl FnOnce(&mut Object) -> &mut Interest,
    ) -> Interest {
        let state = select(&mut self.origins.objects[id]);
        if !state.advance(offer) {
            return *state;
        }
        self.mark(Fact::Origin(id));
        offer
    }

    fn require_properties(&mut self, base: OriginId) {
        self.interest(base, Interest::Ready, |o| &mut o.properties);
    }

    /// Whether code can replace an item of the array by an accessor or a constant. Code without a
    /// visible call can do so to an exposed array.
    pub(super) fn array_boundary(&mut self, reader: InstanceId, origin: Provenance) -> bool {
        let mut exposed = origin.is_open();
        let mut bases = origin.members().walk();
        while let Some(base) = bases.next(&self.origins.sets) {
            let object = &self.origins.objects[base];
            if object.properties == Interest::Ready {
                return true;
            }
            exposed |= object.exposed;
            if object.is_name() {
                self.interest(base, Interest::Waiting, |o| &mut o.properties);
            }
            self.subscriptions.read(reader, Fact::Origin(base));
        }
        exposed && self.has_source(reader, DynamicSource::ReconfiguredArray)
    }

    pub(super) fn write_origin(&mut self, loc: LocId, origin: Provenance) -> bool {
        let old = self.values[loc].origin;
        let next = self.origins.join(old, origin);
        if old == next {
            return false;
        }
        self.values.trace(loc, next);
        self.mark(Fact::Storage(loc));
        true
    }

    fn write_slot(&mut self, types: &mut TypeTable, slot: LocId, value: Value) -> bool {
        let changed = self.write(types, slot, value.ty);
        self.write_origin(slot, value.origin) || changed
    }
}
