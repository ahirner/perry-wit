use super::origins::{Property, ShapeReads};
use super::property::Changes;
pub(super) use super::subscriptions::Subscriptions;
use super::*;
use std::ops::Index;

#[derive(Default)]
pub(super) struct Facts {
    pub(super) values: Locations,
    pub(super) origins: Origins,
    pub(super) subscriptions: Subscriptions,
    pub(super) pending: Worklist,
    pub(super) escaping: BitSet,
    pub(super) dynamic: BitSet,
    pub(super) escaped_constructors: BitSet,
    pub(super) dynamic_epoch: u32,
    pub(super) identified: BitSet,
    pub(super) assigned: BitSet,
    /// All objects of a declared record type share one location.
    pub(super) records: IdxVec<Ty, Option<LocId>>,
    pub(super) flags: ProgramFlags,
    pub(super) changes: Changes,
    pub(super) reads_constructor: bool,
}

pub(super) struct ResolvedFacts {
    pub(super) locations: IdxVec<LocId, Ty>,
    pub(super) objects: BitSet,
    pub(super) declared: IdxVec<Ty, Option<LocId>>,
    pub(super) escaping_env_templates: BitSet,
    pub(super) flags: ProgramFlags,
}

/// Facts shared by all reachable functions and their module initializer.
#[derive(Debug, Default)]
pub(crate) struct ProgramFlags {
    /// Inline scalar bitmask (following `cranelift-bitset`'s `ScalarBitSet` pattern) for the
    /// fixed `DynamicSource` flags without heap allocation.
    sources: u64,
    pub(crate) homes: Homes,
    pub(crate) reads_function_name: bool,
    pub(crate) reads_function_length: bool,
    pub(crate) throws_symbol: bool,
    pub(crate) uses_global_this: bool,
    pub(crate) reads_prototype: bool,
    pub(crate) reads_to_string_tag: bool,
    pub(super) mutates_dynamic: bool,
    pub(super) shows_descriptors: bool,
    pub(super) coerces_indexed_property: bool,
    pub(super) assigns_object_to_dynamic: bool,
    pub(super) tests_integrity: bool,
}

impl ProgramFlags {
    pub(super) fn observes(&self, source: DynamicSource) -> bool {
        (self.sources & (1u64 << source.index())) != 0
    }
    pub(crate) fn sparse_arrays(&self) -> bool {
        self.observes(DynamicSource::SparseArrays)
    }
    pub(crate) fn error_views(&self) -> bool {
        self.homes.intersects(Homes::of(&[Home::ErrorPrototype]))
    }
    pub(crate) fn bigint_array_views(&self) -> bool {
        self.homes.intersects(Homes::of(&[
            Home::BigInt64ArrayPrototype,
            Home::BigUint64ArrayPrototype,
        ]))
    }
    pub(in crate::engine) fn observes_integrity(&self) -> bool {
        self.mutates_dynamic || self.shows_descriptors || self.tests_integrity
    }
}

impl Facts {
    pub(super) fn new() -> Self {
        Self {
            // Every object reaches `Object.prototype`, and the runtime makes arrays and strings
            // from dynamic values, as `JSON.parse` and string concatenation do.
            flags: ProgramFlags {
                homes: Homes::of(&[
                    Home::ObjectPrototype,
                    Home::ArrayPrototype,
                    Home::StringPrototype,
                ]),
                ..ProgramFlags::default()
            },
            ..Self::default()
        }
    }

    pub(super) fn has_source(&mut self, reader: InstanceId, source: DynamicSource) -> bool {
        self.subscriptions.read(reader, Fact::Source(source));
        self.flags.observes(source)
    }

    /// Record that dynamic code can hold objects with these prototypes.
    pub(super) fn reach(&mut self, homes: Homes) {
        let added = homes.without(self.flags.homes);
        self.flags.homes.insert(homes);
        for home in added.iter() {
            self.mark(Fact::ReachedPrototype(home as u8));
        }
    }

    pub(super) fn reaches(&mut self, reader: InstanceId, homes: Homes) -> bool {
        let reached = self.flags.homes.intersects(homes);
        if !reached {
            for home in homes.iter() {
                self.subscriptions
                    .read(reader, Fact::ReachedPrototype(home as u8));
            }
        }
        reached
    }

    pub(super) fn modified(&mut self, kind: Change, key: Property) {
        self.changes
            .record(kind, key, &mut self.subscriptions, &mut self.pending);
    }

    pub(super) fn modified_at(
        &mut self,
        types: &TypeTable,
        reader: InstanceId,
        kind: Change,
        key: Property,
    ) -> bool {
        self.changes
            .observes(types, kind, key, &mut self.subscriptions, reader)
    }

    pub(super) fn add_source(&mut self, source: DynamicSource) {
        use DynamicSource::*;
        let mask = 1u64 << source.index();
        if (self.flags.sources & mask) != 0 {
            return;
        }
        self.flags.sources |= mask;
        // A dynamic write can leave a hole only if a compiled array also escaped.
        if matches!(source, DynamicArray | DynamicElementWrite) {
            if self.flags.observes(DynamicArray) && self.flags.observes(DynamicElementWrite) {
                self.add_source(SparseArrays);
            }
        } else {
            self.mark(Fact::Source(source));
        }
    }

    pub(super) fn mark(&mut self, fact: Fact) {
        self.bump_origin_rev(fact);
        self.subscriptions.announce(&mut self.pending, fact, None);
    }

    pub(super) fn mark_dynamic(&mut self, template: Option<TemplateId>) {
        if let Some(template) = template
            && self.dynamic.insert(template.index())
        {
            self.dynamic_epoch = self.dynamic_epoch.wrapping_add(1);
            self.mark(Fact::Flag(Flag::Dynamic(template)));
        }
    }

    pub(super) fn escape_constructor(&mut self, index: &ModuleIndex<'_>, id: ClassId) {
        for ancestor in index.ancestry(id) {
            if self.escaped_constructors.insert(ancestor.0 as usize) {
                self.dynamic_epoch = self.dynamic_epoch.wrapping_add(1);
                self.mark(Fact::Flag(Flag::EscapedConstructor(ancestor)));
            }
            self.mark_dynamic(index.class(ancestor).identity_template());
        }
    }
    pub(super) fn len(&self) -> usize {
        self.values.len()
    }

    pub(super) fn alloc(&mut self, initial: Ty) -> LocId {
        self.values.push(initial)
    }

    pub(super) fn alloc_record(&mut self, layout: Ty) -> LocId {
        let loc = self.alloc(layout);
        self.values.objects.insert(loc.index());
        loc
    }

    pub(super) fn object_roots(&self) -> Vec<LocId> {
        (self.values.ids())
            .filter(|&loc| self.resolve(loc).0 == loc && self.values.objects.contains(loc.index()))
            .collect()
    }

    pub(super) fn holds_object(&self, loc: LocId) -> bool {
        let (root, _) = self.resolve(loc);
        self.values.objects.contains(root.index())
    }

    pub(super) fn alloc_locations(
        &mut self,
        values: impl ExactSizeIterator<Item = Ty>,
    ) -> LocationSpan {
        self.values.append(values)
    }

    pub(super) fn root(&mut self, loc: LocId) -> LocId {
        self.values.root(loc)
    }

    pub(super) fn resolve(&self, loc: LocId) -> (LocId, Ty) {
        self.values.resolve(loc)
    }

    pub(super) fn nests(&mut self, types: &TypeTable, a: LocId, b: LocId) -> bool {
        types.contains_cell(self.values[a].ty, b, |loc| self.read_layout(loc))
            || types.contains_cell(self.values[b].ty, a, |loc| self.read_layout(loc))
    }

    pub(super) fn holds(&mut self, types: &TypeTable, ty: Ty, loc: LocId) -> bool {
        let root = self.root(loc);
        types.contains_cell(ty, root, |loc| self.read_layout(loc))
    }

    pub(super) fn read_layout(&mut self, loc: LocId) -> (LocId, Ty) {
        self.read_storage(self.subscriptions.active_site.map(|(owner, _)| owner), loc)
    }

    pub(super) fn read_storage(
        &mut self,
        reader: impl Into<Option<InstanceId>>,
        loc: LocId,
    ) -> (LocId, Ty) {
        let (root, value) = self.resolve(loc);
        if let Some(reader) = reader.into() {
            self.subscriptions.read(reader, Fact::Storage(root));
        }
        (root, value)
    }

    pub(super) fn query(&mut self, reader: InstanceId, flag: Flag) -> bool {
        self.subscriptions.read(reader, Fact::Flag(flag));
        match flag {
            Flag::Escape(id) => self.escaping.contains(id.index()),
            Flag::Dynamic(id) => self.dynamic.contains(id.index()),
            Flag::Identity(id) => self.identified.contains(id.index()),
            Flag::Assigned(name) => self.assigned.contains(name.index()),
            Flag::EscapedConstructor(id) => self.escaped_constructors.contains(id.0 as usize),
        }
    }

    /// Whether two storage locations can be unified into one backing array layout without
    /// widening a declared array into `Ty::DYNAMIC`.
    pub(super) fn can_share_locations(
        &mut self,
        types: &mut TypeTable,
        a: LocId,
        b: LocId,
    ) -> bool {
        let (ra, va) = self.read_layout(a);
        let (rb, vb) = self.read_layout(b);
        if ra == rb {
            return true;
        }
        // Flattening can collect adjacent levels in one union. A nullish-only
        // leaf has no nested position to align with a parent's child. Merging
        // them through fresh formal locations would grow another level per call.
        !(types.is_nullish_only(va) && types.has_layout(vb)
            || types.is_nullish_only(vb) && types.has_layout(va)
            || types.contains_cell(va, rb, |l| self.read_layout(l))
            || types.contains_cell(vb, ra, |l| self.read_layout(l)))
    }

    pub(super) fn object_location(&self, types: &TypeTable, ty: Ty) -> Option<LocId> {
        types
            .object_layout(ty)
            .or_else(|| self.records.get(ty).copied().flatten())
    }

    /// Rebase the logical alternatives without taking a snapshot of the mutable layout.
    fn join_list_views(
        &mut self,
        types: &mut TypeTable,
        left: Ty,
        right: Ty,
        storage: LocId,
    ) -> Ty {
        let joined = match (types.kind(left), types.kind(right)) {
            (TyKind::Array(a), TyKind::Array(b)) => {
                let item = types.join(a, b);
                types.tracked_array_ty(item, storage)
            }
            (TyKind::Tuple(_), TyKind::Tuple(_))
            | (TyKind::Object { .. }, TyKind::Object { .. })
            | (TyKind::Generic { .. }, TyKind::Generic { .. }) => {
                let a = types.array_at(left, storage);
                let b = types.array_at(right, storage);
                types.join(a, b)
            }
            _ if self.records.get(left).copied().flatten().is_some() => return left,
            _ if self.records.get(right).copied().flatten().is_some() => return right,
            _ => types.cell(storage, CellKind::Array),
        };
        types.map_children(joined, |types, child| self.join_layouts(types, child))
    }

    /// Merge compatible mutable array storages that meet in a union (directly or inside tuples,
    /// records, or nested containers) so every alias observes writes through the shared layout.
    pub(super) fn join_layouts(&mut self, types: &mut TypeTable, ty: Ty) -> Ty {
        if !types.has_layout(ty) {
            return ty;
        }
        let rebuilt = types.map_children(ty, |types, child| self.join_layouts(types, child));
        let TyKind::Union(span) = types.kind(rebuilt) else {
            return rebuilt;
        };
        if !types.ty_slice(span).iter().any(|&ty| types.has_layout(ty)) {
            return rebuilt;
        }
        let members = types.items(span);
        let mut groups: Vec<(LocId, Ty)> = Vec::new();
        // Decide which tuples need an array layout against the original alternatives.
        // Another tuple becoming an array cannot justify the conversion.
        for id in members.clone() {
            let member = types[id];
            let Some(loc) = self.object_location(types, member) else {
                continue;
            };
            let mut member = member;
            if let TyKind::Tuple(slots) = types.kind(member) {
                let element = types.union_span(slots);
                if members.clone().any(|id| types.kind(types[id]).is_array()) {
                    self.store_list(types, loc);
                    self.write(types, loc, element);
                    member = types.tracked_array_ty(element, loc);
                }
            }
            let mut group = (loc, member);
            groups.retain(|&(other, peer)| {
                let pair = [group, (other, peer)];
                if pair
                    .iter()
                    .all(|&(_, ty)| types.object_layout(ty).is_none())
                {
                    return true;
                }
                let [a, b] = pair.map(|(loc, ty)| match types.array_storage_loc(ty) {
                    None if types.record_layout(ty).is_none() => types.kind(self.resolve(loc).1),
                    _ => types.kind(ty),
                });
                let [arrays, objects] = [
                    pair.map(|(_, ty)| types.array_storage_loc(ty).is_some()),
                    pair.map(|(loc, _)| self.holds_object(loc)),
                ];
                let lists = objects == [false; 2] && arrays[0] == arrays[1];
                let one = lists || objects == [true; 2] && types.describe_one_object(a, b);
                if !one || !self.can_share_locations(types, group.0, other) {
                    return true;
                }
                self.merge_layouts(types, group.0, other);
                // This view must stay stable if an unrelated join moves the storage root.
                let rep = other.min(group.0);
                group = (rep, self.join_list_views(types, peer, group.1, rep));
                false
            });
            groups.push(group);
        }
        let mut kept = Vec::new();
        for id in members {
            let member = types[id];
            if self.object_location(types, member).is_some() {
                continue;
            }
            if let TyKind::Array(element) = types.kind(member)
                && let Some((rep, ty)) = groups.iter_mut().find(|(rep, ty)| {
                    let root = self.read_layout(*rep).0;
                    types.array_storage_loc(*ty).is_some()
                        && !types.contains_cell(element, root, |l| self.read_layout(l))
                })
            {
                self.write(types, *rep, element);
                *ty = self.join_list_views(types, *ty, member, *rep);
            } else if let Some((peer, array)) = kept
                .iter()
                .enumerate()
                .find_map(|(at, &peer)| Some((at, self.join_elements(types, peer, member)?)))
            {
                kept[peer] = array;
            } else {
                kept.push(member);
            }
        }
        kept.extend(groups.into_iter().map(|(_, ty)| ty));
        types.union(&kept)
    }

    /// Merge two arrays whose elements differ only in the locations of their layouts.
    fn join_elements(&mut self, types: &mut TypeTable, left: Ty, right: Ty) -> Option<Ty> {
        let (TyKind::Array(a), TyKind::Array(b)) = (types.kind(left), types.kind(right)) else {
            return None;
        };
        if !types.has_layout(a) || !types.has_layout(b) {
            return None;
        }
        let element = types.join(a, b);
        let element = self.join_layouts(types, element);
        let alternatives = |ty| match types.kind(ty) {
            TyKind::Union(members) => types.ty_slice(members).len(),
            _ => 1,
        };
        let same = [a, b].map(alternatives) == [alternatives(element); 2];
        same.then(|| types.array(element))
    }

    pub(super) fn finish(mut self) -> ResolvedFacts {
        for alias in self.values.ids() {
            let root = self.root(alias);
            if self.values.objects.contains(root.index()) {
                self.values.objects.insert(alias.index());
            } else {
                self.values.objects.remove(alias.index());
            }
        }
        ResolvedFacts {
            locations: self.values.types(),
            objects: self.values.objects,
            declared: self.records,
            escaping_env_templates: self.escaping,
            flags: self.flags,
        }
    }
}

impl Index<LocId> for Facts {
    type Output = Ty;

    fn index(&self, loc: LocId) -> &Ty {
        &self.values[self.resolve(loc).0].ty
    }
}

impl Subscriptions {
    pub(super) fn check_reader(&self, reader: InstanceId) {
        assert!(matches!(self.active_site,Some((owner,_)) if owner==reader));
    }

    pub(super) fn read_cache(
        &mut self,
        reader: InstanceId,
    ) -> &mut rustc_hash::FxHashMap<Provenance, ShapeReads> {
        self.check_reader(reader);
        &mut self.cache
    }

    pub(super) fn delivery(&self, fact: Fact) -> Delivery {
        let (kind, id) = fact.key();
        match self.rows[kind].get(id) {
            Some(row) => row.delivery,
            None => Delivery::Never,
        }
    }

    #[inline]
    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) -> Delivery {
        self.subscribe(reader, fact, false)
    }

    #[inline]
    pub(super) fn project(&mut self, reader: InstanceId, fact: Fact) -> Delivery {
        self.subscribe(reader, fact, true)
    }

    pub(super) fn observed(&self, fact: Fact) -> bool {
        let (kind, id) = fact.key();
        match self.rows[kind].get(id) {
            Some(row) => !row.readers.is_empty(),
            None => false,
        }
    }

    pub(super) fn retain(&mut self, mut live: impl FnMut(Reader) -> bool) {
        for row in self.rows.iter_mut().flatten() {
            row.readers.retain(|reader| live(*reader));
        }
    }

    pub(super) fn count(&self) -> usize {
        self.rows.iter().flatten().map(|r| r.readers.len()).sum()
    }
}

#[test]
fn merging_equal_layouts_resubscribes_readers_of_the_retired_location() {
    let mut types = TypeTable::new();
    let mut facts = Facts::new();
    let earlier = facts.alloc(Ty::NUMBER);
    let left = facts.alloc(Ty::NUMBER);
    let right = facts.alloc(Ty::NUMBER);

    let reader = IdxVec::<InstanceId, ()>::default().next_id();

    facts.read_storage(reader, right);
    let a = types.tracked_array_ty(Ty::NUMBER, left);
    let b = types.tracked_array_ty(Ty::NUMBER, right);
    let choices = types.union(&[a, b]);
    let view = facts.join_layouts(&mut types, choices);
    let mut wave = std::collections::VecDeque::new();
    facts.pending.drain(&mut wave);
    assert_eq!(wave, [Reader::Body(reader)]);
    facts.read_storage(reader, right);
    facts.write(&mut types, left, Ty::VOID);
    facts.pending.drain(&mut wave);
    assert_eq!(wave, [Reader::Body(reader)]);
    assert!(types.may_be_undefined(facts[right]));

    let call = IdxVec::<InvocationId, ()>::default().next_id();
    facts.subscriptions.active_site = Some((reader, Some(Point::Invocation(call))));
    assert_eq!(facts.join_layouts(&mut types, choices), view);
    facts.subscriptions.active_site = None;
    facts.merge_layouts(&mut types, earlier, left);
    facts.pending.drain(&mut wave);
    assert_eq!(wave, [Reader::Callback(call)]);
    assert_eq!(facts.resolve(right).0, earlier);
    assert_eq!(facts.join_layouts(&mut types, choices), view);
}

#[test]
fn nested_array_joins_reach_a_fixed_point_in_one_pass() {
    let mut types = TypeTable::new();
    let mut facts = Facts::new();
    let [a, b] = [(); 2].map(|_| {
        let row = types.tracked_array_ty(Ty::NUMBER, facts.alloc(Ty::NUMBER));
        types.tracked_array_ty(row, facts.alloc(row))
    });
    let slot = facts.alloc(Ty::BOTTOM);
    facts.write(&mut types, slot, Ty::NEVER);
    assert_eq!(facts[slot], Ty::NEVER, "empty cell stayed pending");
    assert!(!facts.join(&mut types, slot, Ty::NEVER));
    facts.write(&mut types, slot, a);
    facts.write(&mut types, slot, b);
    for input in [a, b] {
        assert!(!facts.join(&mut types, slot, input));
    }
}
