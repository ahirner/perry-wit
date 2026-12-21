//! DAG-aware substitution of origin sets, objects, and allocation slots across calls.
use super::*;
use crate::engine::types::{Scoped, SetImageId};

pub(super) struct Application<'a> {
    pub(super) edge: EdgeId,
    pub(super) read_edge: EdgeId,
    pub(super) actuals: Actuals<'a>,
    objects: SubstitutionId,
    sets: SetImageId,
}

#[derive(Clone, Copy)]
enum Image {
    Visiting,
    Known(Provenance),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Identity {
    Changed,
    Fresh,
    Matched,
}

enum Progress {
    Words {
        start: u32,
        cur: u32,
        end: u32,
        active: OriginWord,
        current: Option<OriginId>,
        identity: Identity,
    },
    Fork {
        left: OriginSetId,
        right: OriginSetId,
        mapped_left: Option<(Provenance, bool)>,
    },
    Ready(Provenance, bool),
}

struct SetImage {
    progress: Progress,
    pending: Vec<Provenance>,
    cyclic: bool,
}

pub(in crate::engine::solve::origins) type AllocSyncKey = (u32, EdgeId, u32, OriginId);

#[derive(Clone, Copy)]
pub(in crate::engine::solve::origins) struct SyncedSlot {
    slot: LocId,
    expected: Provenance,
}

#[derive(Clone, Copy)]
pub(in crate::engine::solve::origins) struct SyncedAlloc {
    object: OriginId,
    src_rev: u32,
    dst_rev: u32,
    start: u32,
    len: u16,
    reader_gen: u16,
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

impl Substitutions {
    pub(super) fn enter<'a>(
        &self,
        edge: EdgeId,
        read_edge: EdgeId,
        actuals: Actuals<'a>,
    ) -> Application<'a> {
        Application {
            edge,
            read_edge,
            actuals,
            objects: self.objects.start(),
            sets: self.sets.start(),
        }
    }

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
    fn take_pending(&mut self) -> Vec<Provenance> {
        self.pending_pool.pop().unwrap_or_default()
    }

    #[inline]
    fn recycle_pending(&mut self, mut buf: Vec<Provenance>) {
        if buf.capacity() > 0 && self.pending_pool.len() < 32 {
            buf.clear();
            self.pending_pool.push(buf);
        }
    }
}

fn push_word_origins(pending: &mut Vec<Provenance>, mut word: OriginWord) {
    while let Some(id) = word.pop() {
        pending.push(Provenance::one(id));
    }
}

impl Solver<'_, '_> {
    pub(super) fn import_value(&mut self, app: &Application<'_>, loc: LocId) -> (Value, Delivery) {
        let (value, delivery) = self.subscribed_value(app.actuals.site.owner, loc);
        let origin = match value.origin {
            Provenance::Pending | Provenance::EMPTY | Provenance::UNKNOWN => {
                return (value, delivery);
            }
            Provenance::Parameter(i) => {
                if app.actuals.spread.is_none()
                    && let Some(actual) = app.actuals.args.get(i as usize)
                    && !self.types.may_reference(actual.ty)
                {
                    return (*actual, delivery);
                }
                Provenance::EMPTY
            }
            Provenance::Field(base, name) => {
                Provenance::field(self.import_origin(app, Provenance::Known(base)), name)
            }
            origin => self.import_origin(app, origin),
        };
        (Value { origin, ..value }, delivery)
    }

    pub(super) fn import_origin(
        &mut self,
        app: &Application<'_>,
        origin: Provenance,
    ) -> Provenance {
        let mapped = match origin.members() {
            Members::Empty => return origin,
            Members::One(id) => self.import_object(app, id, None),
            Members::Set(set) => self.import_set(app, set),
        };
        if origin.is_open() {
            self.facts.origins.join(mapped, Provenance::UNKNOWN)
        } else {
            mapped
        }
    }

    /// Reentry can finish a leaf or fork while a member is being imported.
    /// Once complete, only changed back edges can add new contributions,
    /// propagating up any `Fork` parents that observed a provisional child.
    fn import_set(&mut self, app: &Application<'_>, set: OriginSetId) -> Provenance {
        self.import_set_node(app, set).0
    }

    fn import_set_node(
        &mut self,
        app: &Application<'_>,
        set: OriginSetId,
    ) -> (Provenance, bool, SetImageId, bool) {
        if let Some((row, mapped)) = self.facts.origins.substitutions.sets.get(set, app.sets)
            && let Progress::Ready(value, unchanged) = mapped.progress
            && mapped.pending.is_empty()
        {
            return (value, unchanged, row, mapped.cyclic);
        }
        let Origins {
            sets: origin_sets,
            substitutions,
            ..
        } = &mut self.facts.origins;
        let (row, _) = substitutions.sets.bind(set, app.sets, || {
            let progress = match origin_sets.node(set) {
                OriginNode::Words((start, end)) => Progress::Words {
                    start: start as u32,
                    cur: start as u32,
                    end: end as u32,
                    active: OriginWord::empty(),
                    current: None,
                    identity: Identity::Fresh,
                },
                OriginNode::Fork(_, [left, right]) => Progress::Fork {
                    left,
                    right,
                    mapped_left: None,
                },
            };
            SetImage {
                progress,
                pending: Vec::new(),
                cyclic: false,
            }
        });
        loop {
            let origins = &mut self.facts.origins;
            let mapped = origins.substitutions.sets.at(row);
            match &mut mapped.progress {
                Progress::Ready(value, unchanged) if mapped.pending.is_empty() => {
                    return (*value, *unchanged, row, mapped.cyclic);
                }
                Progress::Ready(value, _) => {
                    mapped.pending.push(*value);
                }
                Progress::Fork {
                    left,
                    right,
                    mapped_left,
                } => {
                    let (left, right, left_done) = (*left, *right, *mapped_left);
                    if let Some((left_val, left_unchanged)) = left_done {
                        let (right_val, right_unchanged, child_row, child_cyclic) =
                            self.import_set_node(app, right);
                        if child_cyclic {
                            self.facts
                                .origins
                                .substitutions
                                .link_dependent(child_row, row);
                        }
                        let origins = &mut self.facts.origins;
                        let mapped = origins.substitutions.sets.at(row);
                        if !matches!(mapped.progress, Progress::Fork { .. }) {
                            continue;
                        }
                        let (value, unchanged) =
                            if left_unchanged && right_unchanged && mapped.pending.is_empty() {
                                (Provenance::Known(Members::Set(set)), true)
                            } else if mapped.pending.is_empty() {
                                let value = origins.join(left_val, right_val);
                                (value, value == Provenance::Known(Members::Set(set)))
                            } else {
                                mapped.pending.push(left_val);
                                mapped.pending.push(right_val);
                                let terms = std::mem::take(&mut mapped.pending);
                                let value = origins.union(&terms);
                                origins.substitutions.recycle_pending(terms);
                                (value, value == Provenance::Known(Members::Set(set)))
                            };
                        let mapped = origins.substitutions.sets.at(row);
                        mapped.progress = Progress::Ready(value, unchanged);
                        return (value, unchanged, row, mapped.cyclic);
                    }
                    let (val, unchanged, child_row, child_cyclic) = self.import_set_node(app, left);
                    if child_cyclic {
                        self.facts
                            .origins
                            .substitutions
                            .link_dependent(child_row, row);
                    }
                    let mapped = self.facts.origins.substitutions.sets.at(row);
                    if let Progress::Fork { mapped_left, .. } = &mut mapped.progress {
                        *mapped_left = Some((val, unchanged));
                    }
                    continue;
                }
                Progress::Words {
                    start,
                    cur,
                    end,
                    active,
                    current,
                    identity,
                } => {
                    let id = match *current {
                        Some(id) => Some(id),
                        None => loop {
                            if let Some(id) = active.pop() {
                                break Some(id);
                            }
                            if *cur == *end {
                                break None;
                            }
                            *active = origins.sets.pool()[*cur as usize];
                            *cur += 1;
                        },
                    };
                    if let Some(id) = id {
                        *current = Some(id);
                        let next = self.import_object(app, id, Some(row));
                        let origins = &mut self.facts.origins;
                        let needs_buf = matches!(
                            origins.substitutions.sets.at(row).progress,
                            Progress::Words {
                                identity: Identity::Fresh | Identity::Matched,
                                ..
                            }
                        ) && next != Provenance::one(id)
                            && origins.substitutions.sets.at(row).pending.capacity() == 0;
                        let recycled = needs_buf.then(|| origins.substitutions.take_pending());
                        let mapped = origins.substitutions.sets.at(row);
                        if let Progress::Words {
                            start,
                            cur,
                            current,
                            identity,
                            ..
                        } = &mut mapped.progress
                        {
                            *current = None;
                            if *identity != Identity::Changed {
                                if next == Provenance::one(id) {
                                    *identity = Identity::Matched;
                                    continue;
                                }
                                if let Some(buf) = recycled {
                                    mapped.pending = buf;
                                }
                                let had_prior = *identity == Identity::Matched;
                                *identity = Identity::Changed;
                                if had_prior {
                                    let cur_word = (*cur - 1) as usize;
                                    let pool = origins.sets.pool();
                                    for &word in &pool[*start as usize..cur_word] {
                                        push_word_origins(&mut mapped.pending, word);
                                    }
                                    push_word_origins(
                                        &mut mapped.pending,
                                        pool[cur_word].before(id),
                                    );
                                }
                            }
                            if next != Provenance::Pending && mapped.pending.last() != Some(&next) {
                                mapped.pending.push(next);
                            }
                        }
                        continue;
                    }
                    let (start, end, was_identity) = (
                        *start as usize,
                        *end as usize,
                        *identity != Identity::Changed,
                    );
                    if was_identity && mapped.pending.is_empty() {
                        let pool = origins.sets.pool();
                        let value = if end - start == 1 {
                            let mut word = pool[start];
                            match word.pop() {
                                Some(id) if word.is_empty() => Provenance::one(id),
                                _ => Provenance::Known(Members::Set(set)),
                            }
                        } else {
                            Provenance::Known(Members::Set(set))
                        };
                        let mapped = origins.substitutions.sets.at(row);
                        mapped.progress = Progress::Ready(value, true);
                        return (value, true, row, mapped.cyclic);
                    }
                    if was_identity {
                        for &word in &origins.sets.pool()[start..end] {
                            push_word_origins(&mut mapped.pending, word);
                        }
                    }
                }
            }
            let terms = std::mem::take(&mut mapped.pending);
            let value = origins.union(&terms);
            origins.substitutions.recycle_pending(terms);
            let unchanged = value == Provenance::Known(Members::Set(set));
            let mapped = origins.substitutions.sets.at(row);
            mapped.progress = Progress::Ready(value, unchanged);
            return (value, unchanged, row, mapped.cyclic);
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
        if let Some((row, image)) = objects.get(id, app.objects) {
            return match *image {
                Image::Known(origin) => origin,
                Image::Visiting => self.import_cyclic_object(app, id, row, subscriber),
            };
        }
        let (row, _) = objects.bind(id, app.objects, || Image::Visiting);
        self.instantiate_object(app, id, row)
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
                    let start = actuals.spread.map_or(i as usize, |s| s.min(i as usize));
                    for &arg in actuals.args.iter().skip(start) {
                        self.store(reader, base, Member(Data, Property::Element), arg);
                    }
                    base
                }
                Port::Parameter(i) => match actuals.spread {
                    Some(start) if start <= i as usize => actuals
                        .args
                        .iter()
                        .skip(start)
                        .fold(Provenance::EMPTY, |r, v| {
                            self.facts.origins.join(r, v.origin)
                        }),
                    _ => match actuals.args.get(i as usize) {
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
                let callback = self.active_callback(reader);
                let outer = actuals
                    .site
                    .context
                    .map_or(u32::MAX, |(edge, _)| edge.raw());
                let sync_key = (callback, app.edge, outer, id);
                let cached = self.facts.origins.synced_allocs.get(&sync_key).copied();
                let base = match cached {
                    Some(entry) => Provenance::one(entry.object),
                    None => self
                        .facts
                        .allocation(site.allocate_at(app.edge, actuals.site)),
                };
                *self.facts.origins.substitutions.objects.at(row) = Image::Known(base);
                if let Some(entry) = cached
                    && self.alloc_sync_hit(app, reader, id, entry)
                {
                    return base;
                }
                let object = &self.facts.origins.objects[id];
                if object.slots.is_none()
                    && !object.visibility.exposed()
                    && object.calls[0] != Interest::Waiting
                    && object.calls[1] != Interest::Waiting
                    && !self.facts.origins.inventories.has_demands(id)
                {
                    self.facts.subscriptions.read(reader, Fact::Origin(id));
                    return base;
                }
                self.transfer_slots(app, id, base, Some((sync_key, cached)));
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

    fn allocated_slot_synced(
        &mut self,
        caller: InstanceId,
        (id, object): (OriginId, OriginId),
        (orig_key, key): (Selector, Selector),
        slot: LocId,
        value: Value,
        class: bool,
    ) -> bool {
        debug_assert!(matches!(
            self.facts.origins.objects[object].name,
            Origin::Alloc(_)
        ));
        if self.types.has_layout(value.ty)
            || matches!(key, Selector::Sent | Member(Getter | Setter, _))
        {
            return false;
        }
        let self_slot = object == id && key == orig_key && self.facts.values[slot] == value;
        if !class && matches!(key, Member(Data, Property::Field(_))) {
            let storage = if self_slot {
                if !self.facts.origins.has_overlapping_slots(id) {
                    Some(slot)
                } else {
                    self.facts.origins.sole_slot(id, key)
                }
            } else {
                self.facts
                    .origins
                    .sole_slot(object, key)
                    .filter(|&storage| self.facts.values[storage] == value)
            };
            let Some(storage) = storage else {
                return false;
            };
            if !self_slot {
                self.facts.subscriptions.read(caller, Fact::Origin(object));
                self.facts
                    .subscriptions
                    .read(caller, Fact::Storage(storage));
            }
            return true;
        }
        if !class && matches!(key, Selector::CollectionKey | Selector::CollectionValue) {
            if self_slot {
                return true;
            }
            let Some(storage) = self.facts.origins.lookup(object, key) else {
                return false;
            };
            if self.facts.values[storage] != value {
                return false;
            }
            self.facts.subscriptions.read(caller, Fact::Origin(object));
            self.facts
                .subscriptions
                .read(caller, Fact::Storage(storage));
            return true;
        }
        self_slot
            || (value == Value::pending(Ty::BOTTOM) && !matches!(key, Selector::Capture(_)))
            || self
                .facts
                .origins
                .lookup(object, key)
                .is_some_and(|storage| self.facts.values[storage] == value)
    }

    #[inline]
    fn active_callback(&self, owner: InstanceId) -> u32 {
        match self.facts.subscriptions.active_site {
            Some((site_owner, Some(Point::Invocation(call)))) if site_owner == owner => call.raw(),
            _ => u32::MAX,
        }
    }

    fn alloc_sync_hit(
        &mut self,
        app: &Application<'_>,
        caller: InstanceId,
        id: OriginId,
        cached: SyncedAlloc,
    ) -> bool {
        let object = cached.object;
        let src_rev = self.facts.origins.objects[id].rev;
        let dst_rev = self.facts.origins.objects[object].rev;
        if cached.src_rev != src_rev
            || cached.dst_rev != dst_rev
            || cached.reader_gen != self.facts.origins.instance_gen(caller)
        {
            return false;
        }
        let start = cached.start as usize;
        let end = start + cached.len as usize;
        for index in start..end {
            let entry = self.facts.origins.synced_slots[index];
            let raw = self.facts.values[entry.slot].origin;
            let mapped = match raw {
                Provenance::Field(base, name) => {
                    Provenance::field(self.import_origin(app, Provenance::Known(base)), name)
                }
                origin => self.import_origin(app, origin),
            };
            if mapped != entry.expected {
                return false;
            }
        }
        self.facts.origins.objects[id].rev == src_rev
            && self.facts.origins.objects[object].rev == dst_rev
    }

    pub(super) fn transfer_slots(
        &mut self,
        app: &Application<'_>,
        id: OriginId,
        base: Provenance,
        sync_target: Option<(AllocSyncKey, Option<SyncedAlloc>)>,
    ) {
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
        let mut cacheable = sync_target.is_some()
            && dest_alloc.is_some()
            && !accepts_demands
            && self.facts.origins.objects[id].calls[0] != Interest::Waiting
            && self.facts.origins.objects[id].calls[1] != Interest::Waiting;
        let start_revs = dest_alloc.map(|object| {
            (
                self.facts.origins.objects[id].rev,
                self.facts.origins.objects[object].rev,
            )
        });
        if self.facts.origins.objects[id].visibility.exposed() && base != Provenance::one(id) {
            self.expose(base);
        }
        if accepts_demands {
            self.connect_demands(app.edge, id, base);
        }
        for probe in [CallProbe::Known, CallProbe::Opaque] {
            if self.facts.origins.objects[id].calls[probe as usize] == Interest::Waiting
                && self.can_call(caller, base, probe)
            {
                self.facts.call_interest(id, probe, Interest::Ready);
            }
        }
        let class =
            allocated && matches!(self.allocation_site(id), Some(SiteResolution::ClassNew(_)));
        let mut dynamic_slots = smallvec::SmallVec::<[SyncedSlot; 4]>::new();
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
            if let Some(object) = dest_alloc {
                let raw = self.facts.values[slot];
                let value = if matches!(
                    raw.origin,
                    Provenance::Pending | Provenance::EMPTY | Provenance::UNKNOWN
                ) {
                    self.facts.subscriptions.read(caller, Fact::Storage(slot));
                    if self.allocated_slot_synced(
                        caller,
                        (id, object),
                        (orig_key, key),
                        slot,
                        raw,
                        class,
                    ) {
                        continue;
                    }
                    cacheable = false;
                    raw
                } else {
                    if matches!(raw.origin, Provenance::Parameter(_)) {
                        cacheable = false;
                    }
                    let (value, _) = self.import_value(app, slot);
                    if self.allocated_slot_synced(
                        caller,
                        (id, object),
                        (orig_key, key),
                        slot,
                        value,
                        class,
                    ) {
                        if cacheable {
                            dynamic_slots.push(SyncedSlot {
                                slot,
                                expected: value.origin,
                            });
                        }
                        continue;
                    }
                    cacheable = false;
                    value
                };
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
            let (value, delivery) = self.import_value(app, slot);
            self.import_effect(delivery, |solver| {
                solver.mutate(caller, Value::dynamic(base), key, value);
            });
            if let Selector::Capture(local) = key
                && let Some(view) = self.read_local_value(caller, local)
                && view != value.ty
            {
                self.constrain_record(caller, value.origin, view);
            }
        }
        if cacheable
            && let (Some((sync_key, prior)), Some(object), Some((src_rev, dst_rev))) =
                (sync_target, dest_alloc, start_revs)
            && self.facts.origins.objects[id].rev == src_rev
            && self.facts.origins.objects[object].rev == dst_rev
            && let Ok(len) = u16::try_from(dynamic_slots.len())
        {
            let start = match prior {
                Some(prev) if prev.len >= len => {
                    let s = prev.start as usize;
                    self.facts.origins.synced_slots[s..s + len as usize]
                        .copy_from_slice(&dynamic_slots);
                    prev.start
                }
                _ => {
                    let s = self.facts.origins.synced_slots.len() as u32;
                    self.facts.origins.synced_slots.extend(dynamic_slots);
                    s
                }
            };
            let reader_gen = self.facts.origins.instance_gen(caller);
            self.facts.origins.synced_allocs.insert(
                sync_key,
                SyncedAlloc {
                    object,
                    src_rev,
                    dst_rev,
                    start,
                    len,
                    reader_gen,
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
            let app = s.facts.origins.substitutions.enter(edge, edge, actuals);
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
                let id_app =
                    s.facts
                        .origins
                        .substitutions
                        .enter(edge, edge, Actuals::plain(site, &args));
                assert_eq!(s.import_origin(&id_app, identity), identity);
                assert_eq!(s.facts.origins.sets.len(), sets_before);
                s.facts.origins.substitutions.leave(id_app);
            }
        });
    }
}
