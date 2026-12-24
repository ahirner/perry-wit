//! A value carries aliases or a scalar dependency. Layout representatives never identify objects.
use super::*;
use crate::engine::plans::{SiteRows, lookup};
use crate::engine::types::{
    Bitmap, EdgeId, ExprIdx, Interned, InvocationId, KeySpan, Keyed, NameId, OriginId, OriginNode,
    OriginSetId, OriginSets, OriginUnion, OriginWord, ProjectionId, SubstitutionId,
};
use perry_mir::join::Monotone;
use rustc_hash::{FxBuildHasher, FxHashMap};
use std::hash::BuildHasher;

pub(super) use super::property::{
    CallProbe, Inventory, Members, Part, Probe, Property, Provenance, Selector, Value,
};

type PropertySet = indexmap::IndexSet<(Part, Property), FxBuildHasher>;

use super::sites::{ArgumentPack, Edge, Operation, Role, Site};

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
    known: LocId,
    deferred: LocId,
    receiver: LocId,
    args: LocationSpan,
}

use slots::{Object, Origin, Visibility};
impl Origin {
    fn caller_binding(self) -> bool {
        matches!(
            self,
            Self::Input(_, Port::Parameter(_))
                | Self::Load(_, Selector::Capture(_) | Selector::Member(Part::Data, _), _)
        )
    }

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
    transfers: apply::Transfers,
    outputs: Vec<OriginId>,
    residual: Option<ProjectionId>,
    /// Objects of the body with a location for what its calls pass in their place.
    received: Vec<(OriginId, LocId)>,
}

impl Object {
    fn new(name: Origin) -> Self {
        Self {
            name,
            visibility: Visibility::Private,
            calls: [Interest::Idle; 2],
            properties: Interest::Idle,
            slots: None,
            rev: 0,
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
        self.bindings.0.clear();
        self.alternatives.0.clear();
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
    pub(super) scopes: IdxVec<InstanceId, Scope>,
    sets: OriginSets,
    scratch: OriginUnion,
    substitutions: apply::Substitutions,
    edges: Interned<EdgeId, Edge, FxBuildHasher>,
    images: FxHashMap<(EdgeId, OriginId), LocId>,
    slot_owners: IdxVec<LocId, Option<OriginId>>,
    load_targets: FxHashMap<(EdgeId, OriginId), OriginId>,
    inventories: inventory::Inventories,
    literals: BitSet,
    exposed_sets: Bitmap,
    calls: Keyed<InvocationId, InvocationKey, InvocationInputs, FxBuildHasher>,
}

struct Targets {
    ids: walk::Walk,
    reader: InstanceId,
    residual: bool,
}

impl Provenance {
    fn targets(self, reader: InstanceId) -> Targets {
        Targets {
            ids: self.members().walk(),
            reader,
            residual: self.is_open(),
        }
    }
}

impl Targets {
    /// Exposed objects can also observe writes made through an unknown receiver.
    fn next(&mut self, origins: &Origins) -> Option<Target> {
        if let Some(id) = self.ids.next(&origins.sets) {
            let object = &origins.objects[id];
            debug_assert_eq!(origins.owner(object.name), self.reader);
            self.residual |= object.visibility.exposed();
            Some(Target::Named(id))
        } else {
            std::mem::take(&mut self.residual).then_some(Target::Residual(self.reader))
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
    pub(super) fn retire_instance(&mut self, id: InstanceId) {
        self.scopes[id].transfers = Default::default();
    }

    pub(super) fn sizes(&self) -> [usize; 5] {
        [
            self.objects.len(),
            self.sets.len(),
            self.slots.len(),
            self.edges.len(),
            self.images.len(),
        ]
    }

    fn find(&self, key: Origin<()>) -> Option<OriginId> {
        self.index
            .find(FxBuildHasher.hash_one(key), |&id| {
                same_origin_identity(self.objects[id].name, key)
            })
            .copied()
    }

    fn owner(&self, name: Origin) -> InstanceId {
        match name {
            Origin::Input(owner, _) | Origin::Load(Site { owner, .. }, ..) => owner,
            Origin::Invoke(id) => self.calls[id].site.owner,
            Origin::Alloc(site) => site
                .context
                .map_or(site.owner, |(edge, _)| self.edges[edge].caller),
        }
    }

    fn entries(&self, head: Option<ProjectionId>) -> impl Iterator<Item = (Selector, LocId)> + '_ {
        let mut rows = Cursor::All(head);
        std::iter::from_fn(move || rows.entry(&self.slots))
    }

    fn lookup(&self, base: OriginId, key: Selector) -> Option<LocId> {
        self.slots
            .get(&(Target::Named(base), key))
            .map(|row| row.slot)
    }

    fn head(&self, target: Target) -> Option<ProjectionId> {
        match target {
            Target::Named(id) => self.objects[id].slots,
            Target::Residual(owner) => self.scopes[owner].residual,
        }
    }

    fn ids(&self, origin: Provenance) -> impl Iterator<Item = OriginId> {
        let mut ids = origin.members().walk();
        std::iter::from_fn(move || ids.next(&self.sets))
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
                && self.values[inputs.known].origin != Provenance::Pending
            {
                work.insert(Reader::Callback(id));
            }
        }
    }

    fn invocation(&mut self, key: InvocationKey) -> InvocationId {
        if let Some(call) = self.origins.calls.id(&key) {
            return call;
        }
        let inputs = InvocationInputs {
            outcome: self.origins.objects.next_id(),
            known: self.alloc(Ty::BOTTOM),
            deferred: self.alloc(Ty::BOTTOM),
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
                    let Members::One(base) = bases else {
                        return None;
                    };
                    let Origin::Input(_, Port::Binding(local)) = origins.objects[base].name else {
                        return None;
                    };
                    let binding = origins.find(Origin::Alloc(Site::new(
                        origins.module?,
                        Operation::Binding(local),
                    )))?;
                    self.values[origins.lookup(binding, key)?].origin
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
                let mut targets = Provenance::one(object).targets(owner);
                while let Some(target) = targets.next(origins) {
                    for (key, slot) in origins.entries(origins.head(target)) {
                        if key.overlaps(Member(Data, Property::Element), types) {
                            element = types.join(element, self.values[slot].ty);
                        }
                    }
                }
            }
        }
        (element != Ty::BOTTOM).then_some(element)
    }

    fn slot(&mut self, target: Target, key: Selector) -> LocId {
        if let Some(row) = self.origins.slots.get(&(target, key)) {
            return row.slot;
        }
        let next = self.origins.head(target);
        let slot = self.alloc(Ty::BOTTOM);
        if let Target::Named(id) = target {
            *self.origins.slot_owners.slot(slot) = Some(id);
        }
        let id = slots::link(&mut self.origins.slots, target, key, slot, next);
        let head = Some(id);
        self.mark(target.fact());
        if key == Selector::Prototype {
            let owner = match target {
                Target::Named(id) => self.origins.owner(self.origins.objects[id].name),
                Target::Residual(owner) => owner,
            };
            self.subscriptions.announce(
                &mut self.pending,
                Fact::Prototypes(owner),
                Some(Execution::Initial),
            );
        }
        match target {
            Target::Named(id) => {
                self.origins.objects[id].slots = head;
                if let Member(part, name) = key {
                    self.publish_property(id, part, name);
                }
                if next.is_none() && !matches!(self.origins.objects[id].name, Origin::Invoke(_)) {
                    self.publish(id);
                }
            }
            Target::Residual(owner) => self.origins.scopes[owner].residual = head,
        }
        slot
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
        if offer == Interest::Waiting && !matches!(self.origins.objects[id].name, Origin::Invoke(_))
        {
            self.publish(id);
        }
        self.mark(Fact::Origin(id));
        offer
    }

    fn publish(&mut self, id: OriginId) {
        let object = &self.origins.objects[id];
        // Allocations travel with the return, throw or store that reaches them.
        if !matches!(object.name, Origin::Alloc(_))
            && matches!(object.visibility, Visibility::Private)
        {
            let owner = self.origins.owner(object.name);
            self.origins.scopes[owner].outputs.push(id);
            self.origins.objects[id].visibility = Visibility::Output;
            self.mark(Fact::Effects(owner));
        }
    }

    pub(super) fn bump_origin_rev(&mut self, fact: Fact) {
        match fact {
            Fact::Origin(id) => {
                let rev = &mut self.origins.objects[id].rev;
                *rev = rev.saturating_add(1);
            }
            Fact::Storage(loc) => {
                if let Some(id) = self.origins.slot_owners.get(loc).copied().flatten() {
                    let rev = &mut self.origins.objects[id].rev;
                    *rev = rev.saturating_add(1);
                }
            }
            _ => {}
        }
    }

    // Every call context shares the representation emitted at one allocation site.
    fn storage_owner(&mut self, base: OriginId) -> OriginId {
        match self.origins.objects[base].name {
            Origin::Alloc(site) if site.context.is_some() => {
                self.intern(Origin::Alloc(Site::new(site.owner, site.operation)))
            }
            _ => base,
        }
    }

    fn require_properties(&mut self, base: OriginId) {
        let base = self.storage_owner(base);
        self.interest(base, Interest::Ready, |o| &mut o.properties);
    }

    // A caller can write through an opaque result or pass it to another function.
    pub(super) fn array_boundary(&mut self, reader: InstanceId, origin: Provenance) -> bool {
        self.property_array(reader, origin)
            || origin.is_open() && self.has_source(reader, DynamicSource::ReconfiguredArray)
    }

    pub(super) fn property_array(&mut self, reader: InstanceId, origin: Provenance) -> bool {
        let mut bases = origin.members().walk();
        while let Some(base) = bases.next(&self.origins.sets) {
            let base = self.storage_owner(base);
            let object = &self.origins.objects[base];
            if object.properties == Interest::Ready {
                return true;
            }
            if object.name.caller_binding() {
                self.interest(base, Interest::Waiting, |o| &mut o.properties);
            }
            self.subscriptions.read(reader, Fact::Origin(base));
        }
        false
    }

    pub(super) fn write_origin(&mut self, loc: LocId, origin: Provenance) -> bool {
        debug_assert_eq!(loc, self.resolve(loc).0);
        let old = self.values[loc].origin;
        let next = self.origins.join(old, origin);
        if old == next {
            return false;
        }
        self.values[loc].origin = next;
        self.mark(Fact::Storage(loc));
        true
    }

    fn received(&mut self, owner: InstanceId, id: OriginId) -> LocId {
        let received = &self.origins.scopes[owner].received;
        if let Some(&(_, loc)) = received.iter().find(|(object, _)| *object == id) {
            return loc;
        }
        let loc = self.alloc(Ty::BOTTOM);
        self.origins.scopes[owner].received.push((id, loc));
        self.mark(Fact::Effects(owner));
        loc
    }

    pub(super) fn flow(&mut self, loc: LocId, value: Value) {
        self.write_origin(loc, value.origin);
        self.widen_range(loc, value.range, Feedback::Possible);
    }

    pub(super) fn widen_range(&mut self, loc: LocId, range: Range, feedback: Feedback) {
        let next = self.values[loc].range.widen(range, feedback, Ends::Lengths);
        if next != self.values[loc].range {
            self.values[loc].range = next;
            self.mark(Fact::Storage(loc));
        }
    }

    fn write_slot(&mut self, types: &mut TypeTable, slot: LocId, value: Value) -> bool {
        let old = self.values[slot];
        self.write(types, slot, value.ty);
        self.flow(slot, value);
        old != self.values[slot]
    }
}
