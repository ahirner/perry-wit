//! A value carries aliases or a scalar dependency. Layout representatives never identify objects.
use super::*;
use crate::engine::plans::{SiteRows, lookup};
use crate::engine::types::{
    EdgeId, ExprIdx, Interned, InvocationId, KeySpan, NameId, OriginId, OriginNode, OriginSetId,
    OriginSets, OriginUnion, OriginWord, ProjectionId, PropertySpan, SubstitutionId, sets,
};
use rustc_hash::{FxBuildHasher, FxHashMap};
use std::hash::BuildHasher;

pub(super) use super::property::{
    CallProbe, Inventory, Members, Part, Probe, Property, Provenance, Selector, Value,
};

impl property::Literals for TypeTable {
    type Context = Context;

    fn intern_symbol(&mut self, ctx: &Context, name: shapes::TypeName) -> NameId {
        self.intern_name(name.get(ctx))
    }
}

impl property::Names for TypeTable {
    fn bytes(&self, name: NameId) -> &[u8] {
        self.name_str(name).as_bytes()
    }
    fn numeric(&self, name: NameId) -> bool {
        activation::numeric_name(self.name_str(name))
    }
}

type PropertySet = indexmap::IndexSet<(Part, Property), FxBuildHasher>;

use super::sites::{ArgumentPack, Role};
type Operation = sites::Operation<Home>;
type Site = sites::Site<Home>;

mod apply;
mod exposure;
mod inventory;
mod projections;
mod slots;
mod walk;
use slots::{Cursor, Interest, Projection, Target};
mod values;

#[cfg(test)]
use super::subscriptions::Cache;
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

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Edge {
    caller: InstanceId,
    operation: Operation,
    role: Role,
}

impl Site {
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

type Origin<B = Members> = slots::Origin<Site, Port, B>;
type Object = slots::Object<Site, Port>;
use slots::Visibility;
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

type Slots = Interned<ProjectionId, Projection, FxBuildHasher>;
#[cfg(test)]
thread_local! { static SLOT_PROBES: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0,0)) }; }
impl slots::Rows for Slots {
    fn row(&self, id: perry_mir::scan::Position<ProjectionId>) -> Projection {
        #[cfg(test)]
        SLOT_PROBES.update(|(rows, keys)| (rows + 1, keys));
        self[id.index()]
    }
    fn locate(
        &self,
        address: perry_mir::scan::Position<(Target, Selector)>,
    ) -> Option<ProjectionId> {
        #[cfg(test)]
        SLOT_PROBES.update(|(rows, keys)| (rows, keys + 1));
        self.id(&address.index())
    }
    fn append(&mut self, row: Projection) -> ProjectionId {
        self.insert(row)
    }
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
    outputs: Vec<OriginId>,
    residual: Option<ProjectionId>,
}

impl Object {
    fn new(name: Origin) -> Self {
        Self {
            name,
            visibility: Visibility::Private,
            calls: [Interest::Idle; 2],
            slots: None,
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

pub(super) type ReadCache = inventory::ReadCache;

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
    inventories: inventory::Inventories,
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

    fn find(&self, key: Origin<()>) -> Option<OriginId> {
        self.index
            .find(FxBuildHasher.hash_one(key), |&id| {
                self.objects[id].name.identity() == key
            })
            .copied()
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

    fn entries(&self, head: Option<ProjectionId>) -> impl Iterator<Item = (Selector, LocId)> + '_ {
        let mut rows = Cursor::all(head);
        std::iter::from_fn(move || rows.entry(&self.slots))
    }

    fn lookup(&self, base: OriginId, key: Selector) -> Option<LocId> {
        self.slots
            .lookup(&(Target::Named(base), key))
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
                if let (Members::Set(id), Members::One(x)) | (Members::One(x), Members::Set(id)) =
                    (members, next)
                    && inputs.peek().is_none()
                {
                    members = Members::Set(sets::include(&mut self.sets, id, x));
                    break;
                }
                self.scratch.start();
                members.gather(&self.sets, &mut self.scratch);
                merging = true;
            }
            next.gather(&self.sets, &mut self.scratch);
        }
        if merging {
            members = Members::Set(sets::intern(&mut self.sets, self.scratch.finish()));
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
        if let Origin::Invoke(call) = name {
            return self.origins.calls[call].outcome;
        }
        let key = name.identity();
        if let Some(id) = self.origins.find(key) {
            if let (Origin::Load(site, selector, old), Origin::Load(_, _, added)) =
                (self.origins.objects[id].name, name)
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
        let id = slots::link(&mut self.origins.slots, target, key, slot, next);
        let head = Some(id);
        self.mark(target.fact());
        if key == Selector::Prototype {
            let owner = match target {
                Target::Named(id) => self.origins.owner(self.origins.objects[id].name),
                Target::Residual(owner) => owner,
            };
            self.subscriptions.record(
                &mut self.pending,
                Fact::Prototypes(owner),
                Execution::Initial,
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

    fn call_interest(&mut self, id: OriginId, which: CallProbe, offer: Interest) -> Interest {
        self.origins.objects[id].note(id, which, offer, &mut self.subscriptions, &mut self.pending)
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

    fn write_slot(&mut self, types: &mut TypeTable, slot: LocId, value: Value) -> bool {
        let old = self.values[slot];
        self.write(types, slot, value.ty);
        self.write_origin(slot, value.origin);
        old != self.values[slot]
    }
}

impl Origins {
    fn selection<'a, const PROJECT: bool>(
        &'a self,
        values: &'a IdxVec<LocId, Value>,
        reader: InstanceId,
        target: Target,
        key: Selector,
    ) -> slots::Selection<'a, Slots, PROJECT> {
        slots::Selection {
            column: slots::Column {
                table: &self.slots,
                target,
                head: self.head(target),
            },
            values,
            reader,
            key,
            #[cfg(test)]
            work: &self.work,
        }
    }

    fn projections<'a>(
        &'a self,
        values: &'a IdxVec<LocId, Value>,
        types: &'a TypeTable,
        subscriptions: &'a mut Subscriptions,
        reader: InstanceId,
        target: Target,
        key: Selector,
    ) -> (Delivery, impl Iterator<Item = (Selector, Value)> + 'a) {
        let selection = self.selection::<true>(values, reader, target, key);
        let (delivery, mut cursor) = selection.projections(subscriptions);
        let rows = std::iter::from_fn(move || selection.project(types, &mut cursor, subscriptions));
        (delivery, rows)
    }
}
