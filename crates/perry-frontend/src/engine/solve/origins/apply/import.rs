//! DAG-aware substitution of origin sets, objects, and allocation slots across calls.
use super::*;
use crate::engine::relation::Flow;
use crate::engine::types::{Scoped, SetImageId, TransferId};

pub(super) struct Application<'a> {
    pub(super) edge: EdgeId,
    pub(super) read_edge: EdgeId,
    pub(super) actuals: Actuals<'a>,
    transfer: TransferId,
    objects: SubstitutionId,
    sets: SetImageId,
}

#[derive(Clone, Copy)]
enum Image {
    Visiting,
    Known(Provenance),
}

#[derive(Clone, Copy)]
enum Progress {
    Words {
        cur: usize,
        end: usize,
        active: OriginWord,
    },
    Children([Option<OriginSetId>; 2]),
    Ready(Provenance),
}

struct SetImage {
    progress: Progress,
    pending: Vec<Provenance>,
    cyclic: bool,
}

#[derive(Default)]
pub(in crate::engine::solve::origins) struct Transfers {
    contexts: Interned<TransferId, (Reader, EdgeId, Option<EdgeId>), FxBuildHasher>,
    rows: FxHashMap<(TransferId, OriginId), SyncedAlloc>,
}

#[cfg(test)]
impl Transfers {
    pub(in crate::engine::solve::origins) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Revision {
    source: u32,
    dest: u32,
}

// Source and destination revisions cover stored values. Only substitutions can
// change between two imports of the same edge with both revisions intact.
type Slot = (LocId, Expected);
type Checks = smallvec::SmallVec<[Slot; 4]>;

#[derive(Clone)]
enum SlotChecks {
    Empty,
    One(Slot),
    Many(std::rc::Rc<Checks>),
}

impl SlotChecks {
    fn as_slice(&self) -> &[Slot] {
        match self {
            Self::Empty => &[],
            Self::One(slot) => std::slice::from_ref(slot),
            Self::Many(slots) => slots,
        }
    }
}

#[derive(Clone, Copy)]
enum Expected {
    Pending,
    Stored(LocId),
}

#[derive(Clone)]
struct SyncedAlloc {
    object: OriginId,
    revision: Revision,
    slots: SlotChecks,
}

impl Origins {
    fn revision(&self, source: OriginId, dest: OriginId) -> Revision {
        Revision {
            source: self.objects[source].rev,
            dest: self.objects[dest].rev,
        }
    }
}

fn has_argument_key(key: Selector) -> bool {
    matches!(
        key,
        Member(_, Property::Argument(_))
            | Selector::Own(_, Property::Argument(_))
            | Selector::Enumerated(_, Property::Argument(_))
            | Selector::Absent(Property::Argument(_))
            | Selector::Reconfigured(Property::Argument(_))
    )
}

#[derive(Default)]
pub(in crate::engine::solve::origins) struct Substitutions {
    objects: Scoped<OriginId, SubstitutionId, Image>,
    sets: Scoped<OriginSetId, SetImageId, SetImage>,
    visiting_readers: FxHashMap<SubstitutionId, smallvec::SmallVec<[SetImageId; 2]>>,
    dependents: FxHashMap<SetImageId, smallvec::SmallVec<[SetImageId; 2]>>,
    pending_pool: Vec<Vec<Provenance>>,
}

impl Facts {
    pub(super) fn enter_application<'a>(
        &mut self,
        edge: EdgeId,
        read_edge: EdgeId,
        actuals: Actuals<'a>,
    ) -> Application<'a> {
        let owner = actuals.site.owner;
        let reader = self.subscriptions.reader(owner);
        let outer = actuals.site.context.map(|(edge, _)| edge);
        let transfer = self.origins.scopes[owner]
            .transfers
            .contexts
            .insert((reader, edge, outer));
        let substitutions = &self.origins.substitutions;
        Application {
            edge,
            read_edge,
            actuals,
            transfer,
            objects: substitutions.objects.start(),
            sets: substitutions.sets.start(),
        }
    }
}

impl Substitutions {
    pub(super) fn leave(&mut self, app: Application<'_>) {
        if !self.visiting_readers.is_empty() {
            if app.objects.index() == 0 {
                self.visiting_readers.clear();
            } else {
                self.visiting_readers.retain(|&k, _| k < app.objects);
            }
        }
        if !self.dependents.is_empty() {
            if app.sets.index() == 0 {
                self.dependents.clear();
            } else {
                self.dependents.retain(|&k, _| k < app.sets);
            }
        }
        self.objects.leave(app.objects);
        self.sets.leave(app.sets);
    }

    fn notify_set(&mut self, root: SetImageId, origin: Provenance) {
        let mut stack = smallvec::SmallVec::<[SetImageId; 4]>::new();
        stack.push(root);
        while let Some(row) = stack.pop() {
            self.sets.at(row).pending.push(origin);
            if let Some(parents) = self.dependents.get(&row) {
                stack.extend(parents.iter().copied());
            }
        }
    }

    fn link_dependent(&mut self, child_row: SetImageId, parent_row: SetImageId) {
        let parents = self.dependents.entry(child_row).or_default();
        if !parents.contains(&parent_row) {
            parents.push(parent_row);
        }
        self.sets.at(parent_row).cyclic = true;
    }

    #[inline]
    fn recycle_pending(&mut self, mut buf: Vec<Provenance>) {
        if buf.capacity() > 0 && self.pending_pool.len() < 32 {
            buf.clear();
            self.pending_pool.push(buf);
        }
    }
}

impl Solver<'_, '_> {
    pub(super) fn import_value(
        &mut self,
        app: &Application<'_>,
        loc: LocId,
        to: Destination,
    ) -> (Value, Delivery) {
        let (value, delivery) = self.subscribed_value(app.actuals.site.owner, loc);
        let effect = self.bind_value_effect(app, to, value, value);
        (effect.source, delivery)
    }

    fn bind_value_effect(
        &mut self,
        app: &Application<'_>,
        to: Destination,
        value: Value,
        target: Value,
    ) -> Flow<Value> {
        let origin = match value.origin {
            Provenance::Pending | Provenance::EMPTY | Provenance::UNKNOWN => value.origin,
            Provenance::Parameter(i) => {
                if let Some(effect) = app.actuals.scalar_effect(to, i, target)
                    && !self.types.may_reference(effect.source.ty)
                    && effect.target.origin == target.origin
                {
                    return effect;
                }
                Provenance::EMPTY
            }
            origin => self.import_slot_origin(app, origin),
        };
        Flow {
            source: Value { origin, ..value },
            target,
        }
    }

    fn import_slot_origin(&mut self, app: &Application<'_>, origin: Provenance) -> Provenance {
        match origin {
            Provenance::Field(base, name) => {
                Provenance::field(self.import_origin(app, Provenance::Known(base)), name)
            }
            origin => self.import_origin(app, origin),
        }
    }

    pub(super) fn import_origin(
        &mut self,
        app: &Application<'_>,
        origin: Provenance,
    ) -> Provenance {
        let mapped = match origin.members() {
            Members::Empty => return origin,
            Members::One(id) => self.import_object(app, id, None),
            Members::Set(set) => self.import_set_node(app, set).0,
        };
        if origin.is_open() {
            self.facts.origins.join(mapped, Provenance::UNKNOWN)
        } else {
            mapped
        }
    }

    // Before recursing, leave the current input visible to back edges. A recursive
    // visit finishes the row, so only the innermost visit commits the step.
    fn import_set_node(
        &mut self,
        app: &Application<'_>,
        set: OriginSetId,
    ) -> (Provenance, Option<SetImageId>) {
        let Origins {
            sets,
            substitutions,
            ..
        } = &mut self.facts.origins;
        let (row, _) = substitutions.sets.bind(set, app.sets, || SetImage {
            progress: match sets.node(set) {
                OriginNode::Words((cur, end)) => Progress::Words {
                    cur,
                    end,
                    active: OriginWord::empty(),
                },
                OriginNode::Fork(_, children) => Progress::Children(children.map(Some)),
            },
            pending: substitutions.pending_pool.pop().unwrap_or_default(),
            cyclic: false,
        });
        loop {
            let origins = &mut self.facts.origins;
            let mapped = origins.substitutions.sets.at(row);
            let mut cursor = mapped.progress;
            let value = match &mut cursor {
                Progress::Ready(value) if mapped.pending.is_empty() => {
                    return (*value, mapped.cyclic.then_some(row));
                }
                Progress::Ready(value) => {
                    mapped.pending.push(*value);
                    None
                }
                Progress::Words { cur, end, active } => {
                    while active.is_empty() && *cur < *end {
                        *active = origins.sets.pool()[*cur];
                        *cur += 1;
                    }
                    active
                        .pop()
                        .map(|id| self.import_object(app, id, Some(row)))
                }
                Progress::Children([first, last]) => {
                    first.take().or_else(|| last.take()).map(|child| {
                        let (value, dependency) = self.import_set_node(app, child);
                        if let Some(child) = dependency {
                            self.facts.origins.substitutions.link_dependent(child, row);
                        }
                        value
                    })
                }
            };
            if let Some(next) = value {
                let mapped = self.facts.origins.substitutions.sets.at(row);
                if !matches!(mapped.progress, Progress::Ready(_)) {
                    mapped.progress = cursor;
                    if next != Provenance::Pending && mapped.pending.last() != Some(&next) {
                        mapped.pending.push(next);
                    }
                }
                continue;
            }
            let origins = &mut self.facts.origins;
            let terms = std::mem::take(&mut origins.substitutions.sets.at(row).pending);
            let value = origins.union(&terms);
            origins.substitutions.recycle_pending(terms);
            let mapped = origins.substitutions.sets.at(row);
            mapped.progress = Progress::Ready(value);
            return (value, mapped.cyclic.then_some(row));
        }
    }

    #[inline]
    pub(super) fn import_object(
        &mut self,
        app: &Application<'_>,
        id: OriginId,
        subscriber: Option<SetImageId>,
    ) -> Provenance {
        #[cfg(test)]
        {
            self.facts.origins.work.imports += 1;
        }
        let objects = &mut self.facts.origins.substitutions.objects;
        let (row, fresh) = objects.bind(id, app.objects, || Image::Visiting);
        if fresh {
            return self.instantiate_object(app, id, row);
        }
        match *objects.at(row) {
            Image::Known(origin) => origin,
            Image::Visiting => self.import_cyclic_object(app, id, row, subscriber),
        }
    }

    #[cold]
    fn import_cyclic_object(
        &mut self,
        app: &Application<'_>,
        id: OriginId,
        row: SubstitutionId,
        subscriber: Option<SetImageId>,
    ) -> Provenance {
        if let Some(set_row) = subscriber {
            let subs = &mut self.facts.origins.substitutions;
            let readers = subs.visiting_readers.entry(row).or_default();
            if !readers.contains(&set_row) {
                readers.push(set_row);
            }
            subs.sets.at(set_row).cyclic = true;
        }
        // Only a back edge needs a persistent approximation.
        let key = (app.read_edge, id);
        let image = match self.facts.origins.images.get(&key) {
            Some(&loc) => loc,
            None => {
                let loc = self.facts.alloc(Ty::BOTTOM);
                self.facts.origins.images.insert(key, loc);
                loc
            }
        };
        self.subscribed_value(app.actuals.site.owner, image)
            .0
            .origin
    }

    #[inline(never)]
    fn instantiate_object(
        &mut self,
        app: &Application<'_>,
        id: OriginId,
        row: SubstitutionId,
    ) -> Provenance {
        let actuals = app.actuals;
        let reader = actuals.site.owner;
        let origin = match self.facts.origins.objects[id].name {
            Origin::Input(instance, port) => match port {
                Port::Pack(pack) => {
                    let i = match pack {
                        ArgumentPack::All => 0,
                        ArgumentPack::Rest { first, .. } => first,
                    };
                    let site = Site::new(instance, Operation::Pack(pack))
                        .allocate_at(app.edge, actuals.site);
                    let base = self.facts.allocation(site);
                    for &arg in actuals.rest(i) {
                        self.store(reader, base, Member(Data, Property::Element), arg);
                    }
                    base
                }
                Port::Parameter(i) => match actuals.spread {
                    Some(start) if start <= i as usize => {
                        actuals.rest(i).iter().fold(Provenance::EMPTY, |r, v| {
                            self.facts.origins.join(r, v.origin)
                        })
                    }
                    _ => match actuals.fixed(i) {
                        Some(value) => value.origin,
                        None if matches!(actuals.site.operation, Operation::Generated(..)) => {
                            Provenance::UNKNOWN
                        }
                        None => Provenance::EMPTY,
                    },
                },
                Port::Receiver => {
                    if self
                        .index
                        .view(self.instances[instance].template)
                        .captures_this
                    {
                        self.load(actuals.site, actuals.function, Selector::This)
                    } else {
                        actuals.receiver
                    }
                }
                Port::Global | Port::Class(..) | Port::Function(_) => {
                    self.facts.input(reader, port)
                }
                Port::Binding(local) => {
                    if self.index.locals.rows[local].owner == TemplateId::INIT
                        || matches!(actuals.function, Provenance::Pending | Provenance::EMPTY)
                    {
                        self.binding_origin(reader, local)
                    } else {
                        self.load(actuals.site, actuals.function, Selector::Binding(local))
                    }
                }
            },
            Origin::Alloc(site) => {
                let cached = self.facts.origins.scopes[reader]
                    .transfers
                    .rows
                    .get(&(app.transfer, id))
                    .cloned();
                let base = match &cached {
                    Some(entry) => Provenance::one(entry.object),
                    None => self
                        .facts
                        .allocation(site.allocate_at(app.edge, actuals.site)),
                };
                *self.facts.origins.substitutions.objects.at(row) = Image::Known(base);
                if let Some(entry) = cached
                    && self.alloc_sync_hit(app, id, entry)
                {
                    return base;
                }
                if self.facts.origins.has_no_transfer(id) {
                    self.facts.subscriptions.read(reader, Fact::Origin(id));
                    return base;
                }
                self.transfer_slots(app, id, base);
                return base;
            }
            Origin::Invoke(call) => self.apply_callback(call, Some(app)),
            Origin::Load(site, orig_key, bases) => {
                self.facts.subscriptions.read(reader, Fact::Origin(id));
                let bases = self.import_origin(app, Provenance::Known(bases));
                let key = orig_key.import_key(self.types, self.ctx, actuals);
                let (data, later) = self.read_projection(reader, bases, key);
                if later == Members::Empty {
                    data
                } else if let Some(override_site) = self.load_site_override(reader, later) {
                    let load = self.facts.intern(Origin::Load(override_site, key, later));
                    self.facts.origins.join(data, Provenance::one(load))
                } else if !has_argument_key(orig_key) {
                    let load = match self
                        .facts
                        .origins
                        .load_targets
                        .get(&(app.read_edge, id))
                        .copied()
                    {
                        Some(load) => {
                            self.facts.extend_load_bases(load, later);
                            load
                        }
                        None => {
                            let site = Site {
                                owner: reader,
                                ..site.import(app.read_edge)
                            };
                            let load = self.facts.intern(Origin::Load(site, key, later));
                            self.facts
                                .origins
                                .load_targets
                                .insert((app.read_edge, id), load);
                            load
                        }
                    };
                    self.facts.origins.join(data, Provenance::one(load))
                } else {
                    let site = Site {
                        owner: reader,
                        ..site.import(app.read_edge)
                    };
                    let load = self.facts.intern(Origin::Load(site, key, later));
                    self.facts.origins.join(data, Provenance::one(load))
                }
            }
        };
        let slot = self.facts.origins.images.get(&(app.read_edge, id)).copied();
        let (origin, changed) = if let Some(slot) = slot {
            let changed = self.facts.write_origin(slot, origin);
            (self.facts.values[slot].origin, changed)
        } else {
            (origin, false)
        };
        let bindings = &mut self.facts.origins.substitutions;
        *bindings.objects.at(row) = Image::Known(origin);
        if !bindings.visiting_readers.is_empty()
            && let Some(readers) = bindings.visiting_readers.remove(&row)
            && changed
        {
            for set in readers {
                bindings.notify_set(set, origin);
            }
        }
        origin
    }

    fn synced_slot(
        &mut self,
        caller: InstanceId,
        (id, object): (OriginId, OriginId),
        (orig_key, key): (Selector, Selector),
        slot: LocId,
        value: Value,
        class: bool,
    ) -> Option<Expected> {
        if self.types.has_layout(value.ty)
            || matches!(key, Selector::Sent | Member(Getter | Setter, _))
        {
            return None;
        }
        let field = !class && matches!(key, Member(Data, Property::Field(_)));
        let observe =
            field || !class && matches!(key, Selector::CollectionKey | Selector::CollectionValue);
        let same = object == id && key == orig_key && self.facts.values[slot] == value;
        if same && (!field || !self.facts.origins.has_overlapping_slots(id)) {
            return Some(Expected::Stored(slot));
        }
        if !observe && value == Value::pending(Ty::BOTTOM) && !matches!(key, Selector::Capture(_)) {
            return Some(Expected::Pending);
        }
        let storage = if field {
            self.facts.origins.sole_slot(object, key)
        } else {
            self.facts.origins.lookup(object, key)
        };
        let storage = storage.filter(|&loc| self.facts.values[loc] == value)?;
        if observe && !same {
            self.facts.subscriptions.read(caller, Fact::Origin(object));
            self.facts
                .subscriptions
                .read(caller, Fact::Storage(storage));
        }
        Some(Expected::Stored(storage))
    }

    fn alloc_sync_hit(&mut self, app: &Application<'_>, id: OriginId, cached: SyncedAlloc) -> bool {
        let revision = cached.revision;
        if self.facts.origins.revision(id, cached.object) != revision {
            return false;
        }
        for &(slot, expected) in cached.slots.as_slice() {
            let expected = match expected {
                Expected::Pending => Provenance::Pending,
                Expected::Stored(dest) => self.facts.values[dest].origin,
            };
            if self.import_slot_origin(app, self.facts.values[slot].origin) != expected {
                return false;
            }
        }
        self.facts.origins.revision(id, cached.object) == revision
    }

    pub(super) fn transfer_slots(&mut self, app: &Application<'_>, id: OriginId, base: Provenance) {
        let caller = app.actuals.site.owner;
        let name = self.facts.origins.objects[id].name;
        let allocated = matches!(name, Origin::Alloc(_));
        let dest_alloc = match (allocated, base) {
            (true, Provenance::Known(Members::One(object))) => Some(object),
            _ => None,
        };
        // Origin::Load already subscribed Fact::Origin(id) in instantiate_object for this app.
        let timing = if matches!(name, Origin::Load(..)) {
            Delivery::Never
        } else {
            self.facts.subscriptions.read(caller, Fact::Origin(id))
        };
        let accepts_demands = self.facts.origins.objects[id].accepts_caller_properties(timing)
            && self.facts.origins.inventories.has_demands(id);
        let start = dest_alloc.map(|object| (object, self.facts.origins.revision(id, object)));
        let mut cacheable = start.is_some()
            && !accepts_demands
            && !self.facts.origins.objects[id]
                .calls
                .contains(&Interest::Waiting);
        if self.facts.origins.objects[id].visibility.exposed() && base != Provenance::one(id) {
            self.expose(base);
        }
        if accepts_demands {
            self.connect_demands(app.edge, id, base);
        }
        if self.facts.origins.objects[id].properties == Interest::Waiting
            && self.facts.array_boundary(caller, base)
        {
            self.facts.require_properties(id);
        }
        for probe in [CallProbe::Known, CallProbe::Opaque] {
            if self.facts.origins.objects[id].calls[probe as usize] == Interest::Waiting
                && self.can_call(caller, base, probe)
            {
                self.facts
                    .interest(id, Interest::Ready, |o| &mut o.calls[probe as usize]);
            }
        }
        let class =
            allocated && matches!(self.allocation_site(id), Some(SiteResolution::ClassNew(_)));
        let mut slots = Checks::new();
        let mut rows = Cursor::All(self.facts.origins.objects[id].slots);
        while let Some((orig_key, slot)) = rows.entry(&self.facts.origins.slots) {
            if cacheable && has_argument_key(orig_key) {
                cacheable = false;
            }
            let key = orig_key.import_key(self.types, self.ctx, app.actuals);
            if let Selector::Lookup(probe) = key {
                cacheable = false;
                if let Some(found) = self.presence(caller, base, probe) {
                    self.facts.write(self.types, slot, found.evidence());
                }
                continue;
            }
            let to = match name {
                Origin::Input(_, Port::Parameter(i)) => Destination::Member(i),
                _ => Destination::Storage,
            };
            let (stored, delivery) = self.subscribed_value(caller, slot);
            let effect = self.bind_value_effect(app, to, stored, Value::dynamic(base));
            let mut value = effect.source;
            if key == Member(Data, Property::Element)
                && let Some(element) = self.copied_element(app.actuals, id, stored, base)
                && !self.types.is_open(value.ty)
            {
                let (_, absence) = self.types.strip_nullish(value.ty);
                value.ty = self.types.with_absences(element, absence);
            }
            if let Some(object) = dest_alloc {
                if let Some(expected) =
                    self.synced_slot(caller, (id, object), (orig_key, key), slot, value, class)
                {
                    if cacheable {
                        match self.facts.values[slot].origin {
                            Provenance::Pending | Provenance::EMPTY | Provenance::UNKNOWN => {}
                            Provenance::Parameter(_) => cacheable = false,
                            _ => slots.push((slot, expected)),
                        }
                    }
                    continue;
                }
                cacheable = false;
                self.store(caller, base, key, value);
                match key {
                    // Only demand travels back. Keep the argument in the caller until substitution.
                    Selector::Sent => {
                        let sent = self.facts.slot(Target::Named(object), key);
                        if self.facts.read_storage(caller, sent).1 != Ty::BOTTOM {
                            self.facts.write(self.types, slot, Ty::VOID);
                        }
                    }
                    Member(Data, Property::Field(_))
                    | Selector::CollectionKey
                    | Selector::CollectionValue
                        if !class =>
                    {
                        let needed = self.field_layout(caller, object, key, value.ty);
                        if needed != value.ty {
                            self.write_loc(slot, needed);
                        }
                    }
                    _ => {}
                }
                continue;
            }
            self.import_effect(delivery, |solver| {
                solver.mutate(caller, Value::dynamic(effect.target.origin), key, value);
            });
            if let Selector::Capture(local) = key
                && let Some(view) = self.read_local_value(caller, local)
                && view != value.ty
            {
                self.constrain_record(caller, value.origin, view);
            }
        }
        if cacheable
            && let Some((object, revision)) = start
            && revision.source != u32::MAX
            && revision.dest != u32::MAX
            && revision == self.facts.origins.revision(id, object)
        {
            self.facts.origins.scopes[caller].transfers.rows.insert(
                (app.transfer, id),
                SyncedAlloc {
                    object,
                    revision,
                    slots: match slots.as_slice() {
                        [] => SlotChecks::Empty,
                        &[one] => SlotChecks::One(one),
                        _ => SlotChecks::Many(std::rc::Rc::new(slots)),
                    },
                },
            );
        }
    }
}

#[test]
fn recursive_set_includes_each_back_edge_once() {
    for (n, stride) in [(2, 0), (4, 0), (8, 0), (16, 0), (17, 32)] {
        super::super::tests::inspect("", |s, owner| {
            let site = Site::new(owner, Operation::Recursive);
            s.facts.subscriptions.active_site = Some((owner, None));
            let edge = super::super::tests::call_edge(s, owner, 0);
            let mut sites = IdxVec::<ExprIdx, _>::default();
            let mut expected = Vec::new();
            let mut bases = Vec::new();
            let mut loads = Vec::new();
            let mut pad = 0u32;
            for _ in 0..n {
                for _ in 0..stride {
                    s.facts.input(owner, Port::Parameter(pad));
                    pad += 1;
                }
                let at = Site::new(owner, Operation::Pair(sites.push(())));
                let base = s.facts.allocation(at);
                bases.push(base);
                loads.push(Provenance::one(s.facts.intern(Origin::Load(
                    at,
                    Selector::CollectionKey,
                    base.members(),
                ))));
                expected.push(s.facts.allocation(at.allocate_at(edge, site)));
            }
            let sources = s.facts.origins.union(&loads);
            if stride > 0 {
                let Members::Set(root) = sources.members() else {
                    panic!("expected fork set");
                };
                assert!(matches!(
                    s.facts.origins.sets.node(root),
                    OriginNode::Fork(..)
                ));
            }
            for base in bases {
                for (key, value) in [
                    (Selector::CollectionKey, base),
                    (Selector::CollectionValue, sources),
                ] {
                    s.store(owner, base, key, Value::dynamic(value));
                }
            }
            let actuals = Actuals::plain(site, &[]);
            let app = s.facts.enter_application(edge, edge, actuals);
            let before = s.facts.origins.work.imports;
            let observed = s.import_origin(&app, sources);
            let count = s.facts.origins.work.imports;
            let reread = s.import_origin(&app, sources);
            let target = s.facts.origins.union(&expected);
            assert_eq!((observed, reread), (target, target));
            assert_eq!(
                s.facts.origins.work.imports, count,
                "replayed stable members"
            );
            // Each load imports its base, that base's key and a pending back edge.
            assert!(count - before <= 4 * n, "restarted a suspended set");
            s.facts.origins.substitutions.leave(app);

            if stride > 0 {
                // Identity-mapped Fork sets return unchanged without interning new sets.
                let params: Vec<_> = (0..pad)
                    .map(|i| s.facts.input(owner, Port::Parameter(i)))
                    .collect();
                let args: Vec<_> = params.iter().copied().map(Value::dynamic).collect();
                let identity = s.facts.origins.union(&params);
                let sets_before = s.facts.origins.sets.len();
                let id_app = s
                    .facts
                    .enter_application(edge, edge, Actuals::plain(site, &args));
                assert_eq!(s.import_origin(&id_app, identity), identity);
                assert_eq!(s.facts.origins.sets.len(), sets_before);
                s.facts.origins.substitutions.leave(id_app);
            }
        });
    }
}

#[test]
fn allocation_transfers_follow_new_slots_actuals_and_subscriptions() {
    super::super::tests::inspect("", |s, owner| {
        s.facts.subscriptions.active_site = Some((owner, None));
        let site = Site::new(owner, Operation::Recursive);
        let edge = super::super::tests::call_edge(s, owner, 0);
        let [formal, first, second] = [0, 1, 2].map(|i| s.facts.input(owner, Port::Parameter(i)));
        let base = s.facts.allocation(site);
        let apply = |s: &mut Solver<'_, '_>, arg| {
            let args = [Value::dynamic(arg)];
            let app = s
                .facts
                .enter_application(edge, edge, Actuals::plain(site, &args));
            let mapped = s.import_origin(&app, base);
            s.facts.origins.substitutions.leave(app);
            let Provenance::Known(Members::One(id)) = mapped else {
                panic!()
            };
            id
        };
        for i in 0..16 {
            s.store(
                owner,
                base,
                Member(Data, Property::Item(i)),
                Value::dynamic(formal),
            );
            apply(s, first);
            apply(s, first);
            let transfers = &s.facts.origins.scopes[owner].transfers.rows;
            assert_eq!(transfers.len(), 1);
            assert_eq!(
                transfers.values().next().unwrap().slots.as_slice().len(),
                i as usize + 1
            );
        }
        let target = apply(s, second);
        let both = s.facts.origins.join(first, second);
        for i in 0..16 {
            let slot = s
                .facts
                .origins
                .lookup(target, Member(Data, Property::Item(i)))
                .unwrap();
            assert_eq!(s.facts.values[slot].origin, both);
        }
    });
}
