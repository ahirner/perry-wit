use super::origins::{Property, ShapeReads};
use super::property::Changes;
pub(super) use super::subscriptions::Subscriptions;
use super::*;
use std::ops::Index;

#[derive(Default)]
pub(super) struct Facts {
    pub(super) values: IdxVec<LocId, Value>,
    pub(super) origins: Origins,
    parents: IdxVec<LocId, LocId>,
    pub(super) subscriptions: Subscriptions,
    pub(super) pending: Worklist,
    pub(super) escaping: BitSet,
    pub(super) dynamic: BitSet,
    pub(super) escaped_constructors: BitSet,
    pub(super) dynamic_epoch: u32,
    pub(super) identified: BitSet,
    declared: BitSet,
    pub(super) self_nested: BitSet,
    pub(super) declared_arrays: BitSet,
    pub(super) flags: ProgramFlags,
    pub(super) changes: Changes,
    pub(super) reads_constructor: bool,
}

pub(super) struct ResolvedFacts {
    pub(super) locations: IdxVec<LocId, Ty>,
    pub(super) self_nested_locs: BitSet,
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
        let known = self.flags.homes;
        self.flags.homes.insert(homes);
        if self.flags.homes != known {
            self.mark(Fact::Source(DynamicSource::ReachedPrototype));
        }
    }

    pub(super) fn reaches(&mut self, reader: InstanceId, homes: Homes) -> bool {
        self.subscriptions
            .read(reader, Fact::Source(DynamicSource::ReachedPrototype));
        self.flags.homes.intersects(homes)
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
        let id = self.values.push(Value::pending(initial));
        self.parents.push(id);
        id
    }

    pub(super) fn alloc_locations(
        &mut self,
        values: impl ExactSizeIterator<Item = Ty>,
    ) -> LocationSpan {
        let span = self.values.append_locations(values.map(Value::pending));
        for id in span.locations() {
            self.parents.push(id);
        }
        span
    }

    pub(super) fn expect_bindings(&mut self, locations: impl Iterator<Item = LocId>) {
        for loc in locations {
            self.values[loc].range = Range::Bottom;
        }
    }

    pub(super) fn root(&mut self, mut loc: LocId) -> LocId {
        while self.parents[loc] != loc {
            let next = self.parents[self.parents[loc]];
            self.parents[loc] = next;
            loc = next;
        }
        loc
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
            Flag::EscapedConstructor(id) => self.escaped_constructors.contains(id.0 as usize),
        }
    }

    pub(super) fn resolve(&self, mut loc: LocId) -> (LocId, Ty) {
        while self.parents[loc] != loc {
            loc = self.parents[loc];
        }
        (loc, self.values[loc].ty)
    }

    pub(super) fn settle(&mut self, loc: LocId, value: Ty) -> bool {
        let root = self.root(loc);
        if self.values[root].ty != Ty::BOTTOM || self.declared.contains(root.index()) {
            return false;
        }
        self.set(root, value);
        true
    }

    pub(super) fn write(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) {
        let root = self.root(loc);
        if self.join(types, root, value) {
            self.mark(Fact::Storage(root));
        }
    }

    pub(super) fn join(&mut self, types: &mut TypeTable, root: LocId, value: Ty) -> bool {
        if self.declared.contains(root.index()) {
            return false;
        }
        let old = self.values[root].ty;
        let (next, nested) = types.join_bounded(old, value);
        if nested {
            self.self_nested.insert(root.index());
        }
        let next = self.join_layouts(types, next);
        self.values[root].ty = next;
        old != next
    }

    /// Whether two array element layouts can share one backing array storage (same shape or
    /// compatible nullish/dynamic widening, without unifying unrelated representations).
    pub(super) fn can_share_elements(&mut self, types: &mut TypeTable, a: Ty, b: Ty) -> bool {
        if a == b
            || matches!(a, Ty::BOTTOM | Ty::NEVER | Ty::DYNAMIC)
            || matches!(b, Ty::BOTTOM | Ty::NEVER | Ty::DYNAMIC)
            || types.is_nullish_only(a)
            || types.is_nullish_only(b)
            || (types.is_function_set(a) && types.is_function_set(b))
        {
            return true;
        }
        let (pa, _) = types.strip_nullish(a);
        let (pb, _) = types.strip_nullish(b);
        if pa == pb {
            return true;
        }
        let mut element = |ty| match types.array_storage_loc(ty) {
            Some(loc) => Some(self.read_layout(loc).1),
            None => match types.kind(ty) {
                TyKind::Array(item) => Some(item),
                _ => None,
            },
        };
        if let (Some(a), Some(b)) = (element(pa), element(pb)) {
            return self.can_share_elements(types, a, b);
        }
        let Some(mut pairs) = types.paired_tuples(types.kind(pa), types.kind(pb)) else {
            return types.same_shape(pa, pb, true);
        };
        while let Some((l, r)) = pairs.next_match(types) {
            if !self.can_share_elements(types, l, r) {
                return false;
            }
        }
        true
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
        if !self.can_widen(ra, vb)
            || !self.can_widen(rb, va)
            || types.is_nullish_only(va) && types.has_layout(vb)
            || types.is_nullish_only(vb) && types.has_layout(va)
            || types.contains_cell(va, rb, |l| self.read_layout(l))
            || types.contains_cell(vb, ra, |l| self.read_layout(l))
        {
            return false;
        }
        if self.can_share_elements(types, va, vb) {
            return true;
        }
        // A shared signature may already cover every alternative of the
        // narrower input. A declared reference still needs matching positions.
        if (self.declared_arrays.contains(ra.index()) || self.declared_arrays.contains(rb.index()))
            && (types.may_reference(va) || types.may_reference(vb))
        {
            return false;
        }
        let covers = |wide, narrow| {
            types
                .alternatives(&narrow)
                .iter()
                .all(|t| types.alternatives(&wide).contains(t))
        };
        covers(va, vb) || covers(vb, va)
    }

    fn can_widen(&self, root: LocId, incoming: Ty) -> bool {
        incoming.widens_array(self.declared_arrays.contains(root.index()))
    }

    fn accepts_context(
        &mut self,
        types: &mut TypeTable,
        root: LocId,
        stored: Ty,
        element: Ty,
    ) -> bool {
        self.can_widen(root, element)
            && (stored == Ty::BOTTOM
                || self.can_share_elements(types, stored, element)
                    && types.accepts(element, stored))
            && !types.contains_cell(element, root, |l| self.read_layout(l))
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
            (TyKind::Tuple(_), TyKind::Tuple(_)) => {
                let a = types.array_at(left, storage);
                let b = types.array_at(right, storage);
                types.join(a, b)
            }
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
        if !types
            .ty_slice(span)
            .iter()
            .any(|&ty| types.list_layout(ty).is_some())
        {
            return rebuilt;
        }
        let members = types.items(span);
        let mut groups: Vec<(LocId, Ty)> = Vec::new();
        // Decide which tuples need an array layout against the original alternatives.
        // Another tuple becoming an array cannot justify the conversion.
        for id in members.clone() {
            let member = types[id];
            let Some(loc) = types.list_layout(member) else {
                continue;
            };
            let mut member = member;
            if let TyKind::Tuple(slots) = types.kind(member) {
                let element = types.union_span(slots);
                if members.clone().any(|id| {
                    let other = types[id];
                    if let Some(array) = types.array_storage_loc(other) {
                        let (root, stored) = self.read_layout(array);
                        self.can_widen(root, element)
                            && self.can_share_elements(types, stored, element)
                            && !types.contains_cell(element, root, |l| self.read_layout(l))
                    } else if let TyKind::Array(target) = types.kind(other) {
                        let root = self.read_layout(loc).0;
                        self.accepts_context(types, root, element, target)
                    } else {
                        false
                    }
                }) {
                    self.write(types, loc, element);
                    member = types.tracked_array_ty(element, loc);
                }
            }
            let positional = types.tuple_layout(member).is_some();
            let group = groups.iter_mut().find(|(other, peer)| {
                if (positional || types.tuple_layout(*peer).is_some())
                    && types
                        .paired_tuples(types.kind(member), types.kind(*peer))
                        .is_none()
                {
                    return false;
                }
                self.can_share_locations(types, loc, *other)
            });
            if let Some((rep, ty)) = group {
                self.merge_layouts(types, *rep, loc);
                // This view must stay stable if an unrelated join moves the storage root.
                *rep = (*rep).min(loc);
                *ty = self.join_list_views(types, *ty, member, *rep);
            } else {
                groups.push((loc, member));
            }
        }
        let mut kept = Vec::new();
        for id in members {
            let member = types[id];
            if types.list_layout(member).is_some() {
                continue;
            }
            if let TyKind::Array(element) = types.kind(member)
                && let Some((rep, ty)) = groups.iter_mut().find(|(rep, ty)| {
                    let (root, stored) = self.read_layout(*rep);
                    types.array_storage_loc(*ty).is_some()
                        && self.accepts_context(types, root, stored, element)
                })
            {
                self.write(types, *rep, element);
                *ty = self.join_list_views(types, *ty, member, *rep);
            } else {
                kept.push(member);
            }
        }
        kept.extend(groups.into_iter().map(|(_, ty)| ty));
        types.union(&kept)
    }

    pub(super) fn declare(&mut self, loc: LocId, value: Ty) {
        let root = self.root(loc);
        self.set(root, value);
        self.declared.insert(root.index());
    }

    pub(super) fn set(&mut self, loc: LocId, value: Ty) {
        if self.values[loc].ty != value {
            self.values[loc].ty = value;
            self.mark(Fact::Storage(loc));
        }
    }

    pub(super) fn merge_layouts(&mut self, types: &mut TypeTable, left: LocId, right: LocId) {
        let left = self.root(left);
        let right = self.root(right);
        if left == right {
            return;
        }
        let root = left.min(right);
        let alias = left.max(right);
        debug_assert_eq!(self.values[alias].origin, Provenance::Pending);
        debug_assert_eq!(self.values[root].origin, Provenance::Pending);
        let merged = self.values[alias].ty;
        let self_nested = types.contains_cell(merged, root, |loc| self.read_layout(loc))
            || types.contains_cell(self.values[root].ty, alias, |loc| self.read_layout(loc));
        self.parents[alias] = root;
        // Readers of the retired location must resubscribe even when its type matched.
        self.mark(Fact::Storage(alias));
        self.mark(Fact::Storage(root));
        if self_nested {
            self.self_nested.insert(root.index());
            self.set(root, Ty::OPEN);
        } else {
            self.write(types, root, merged);
        }
        if self.self_nested.contains(alias.index()) {
            self.self_nested.insert(root.index());
        }
        if self.declared_arrays.contains(alias.index()) {
            self.declared_arrays.insert(root.index());
        }
    }

    pub(super) fn finish(mut self) -> ResolvedFacts {
        for alias in self.parents.ids() {
            let root = self.root(alias);
            self.values[alias].ty = self.values[root].ty;
            if self.self_nested.contains(root.index()) {
                self.self_nested.insert(alias.index());
            }
        }
        ResolvedFacts {
            locations: self.values.map(|v| v.ty),
            self_nested_locs: self.self_nested,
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
fn incompatible_array_alternatives_leave_storage_unchanged() {
    let mut types = TypeTable::new();
    let mut facts = Facts::new();
    let numbers = facts.alloc(Ty::NUMBER);
    facts.declared_arrays.insert(numbers.index());
    let array = types.tracked_array_ty(Ty::NUMBER, numbers);
    let dynamic = types.array(Ty::DYNAMIC);
    let joined = types.union(&[array, dynamic]);
    facts.join_layouts(&mut types, joined);
    assert_eq!(facts[numbers], Ty::NUMBER);

    let origin = facts.alloc(Ty::BOTTOM);
    let tuple = types.tuple(&[Ty::STRING, Ty::BOOLEAN]);
    let positional = types.array_at(tuple, origin);
    let joined = types.union(&[positional, array]);
    facts.join_layouts(&mut types, joined);
    assert_eq!(facts[origin], Ty::BOTTOM);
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
