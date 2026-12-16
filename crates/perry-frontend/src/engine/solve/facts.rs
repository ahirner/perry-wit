use super::*;
use crate::engine::types::{NameId, OriginId};
use perry_mir::ValueKind;
use std::ops::Index;

/// Dynamic values and writes that can change the protocol used by reflective reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum DynamicSource {
    CallableProperty,
    DateValue,
    IteratorProtocol,
    ThenWrite,
    BoxedCall,
    DynamicArray,
    DynamicElementWrite,
    SparseArrays,
    /// Includes writes through known allocations, for readers without an origin.
    IteratorWrite(ValueKind),
    /// A write whose receiver could be any allocation of this kind.
    UnknownIteratorWrite(ValueKind),
}

impl DynamicSource {
    fn index(self) -> usize {
        match self {
            Self::CallableProperty => 0,
            Self::DateValue => 1,
            Self::IteratorProtocol => 2,
            Self::ThenWrite => 3,
            Self::BoxedCall => 4,
            Self::DynamicArray => 5,
            Self::DynamicElementWrite => 6,
            Self::SparseArrays => 7,
            Self::IteratorWrite(kind) => 8 + 2 * kind as usize,
            Self::UnknownIteratorWrite(kind) => 9 + 2 * kind as usize,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Fact {
    Flag(Flag),
    Storage(LocId),
    Origin(OriginId),
    Effects(InstanceId),
    EscapedAccessor(Option<NameId>),
    ClassInstances(ClassId),
    Exception(Ty),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Flag {
    Escape(TemplateId),
    /// The template's function values are dynamic objects from their creation.
    Dynamic(TemplateId),
    /// The class constructor itself escaped as a dynamic value.
    EscapedConstructor(ClassId),
    /// The closure template's values are compared with each other, so each evaluation allocates
    /// an environment that identifies it, even without captures.
    Identity(TemplateId),
    Source(DynamicSource),
}

/// The number of [Fact] kinds.
const KINDS: usize = 11;

impl Fact {
    fn key(self) -> (usize, usize) {
        match self {
            Self::Flag(Flag::Escape(id)) => (0, id.index()),
            Self::Storage(id) => (1, id.index()),
            Self::Flag(Flag::Dynamic(id)) => (2, id.index()),
            Self::Flag(Flag::EscapedConstructor(id)) => (3, id.0 as usize),
            Self::Flag(Flag::Identity(id)) => (4, id.index()),
            Self::Flag(Flag::Source(source)) => (5, source.index()),
            Self::Exception(ty) => (6, ty.index()),
            Self::Origin(id) => (7, id.index()),
            Self::Effects(id) => (8, id.index()),
            Self::EscapedAccessor(None) => (9, 0),
            Self::EscapedAccessor(Some(id)) => (9, id.index() + 1),
            Self::ClassInstances(id) => (10, id.0 as usize),
        }
    }
}

#[derive(Default)]
pub(super) struct Facts {
    pub(super) values: IdxVec<LocId, Value>,
    pub(super) origins: Origins,
    pub(super) cache: origins::ReadCache,
    parents: IdxVec<LocId, LocId>,
    pub(super) subscriptions: Subscriptions,
    pub(super) pending: Worklist,
    pub(super) changed: bool,
    pub(super) escaping: BitSet,
    pub(super) dynamic: BitSet,
    pub(super) escaped_constructors: BitSet,
    pub(super) identified: BitSet,
    declared: BitSet,
    pub(super) self_nested: BitSet,
    pub(super) declared_arrays: BitSet,
    pub(super) flags: ProgramFlags,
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
    sources: BitSet,
    pub(crate) homes: Homes,
    pub(crate) reads_function_name: bool,
    pub(crate) reads_function_length: bool,
    pub(crate) throws_symbol: bool,
    pub(crate) uses_global_this: bool,
    pub(crate) reads_prototype: bool,
    pub(crate) reads_to_string_tag: bool,
    pub(super) mutates_dynamic: bool,
    pub(super) shows_descriptors: bool,
    pub(super) tests_integrity: bool,
}

impl ProgramFlags {
    pub(super) fn observes(&self, source: DynamicSource) -> bool {
        self.sources.contains(source.index())
    }
    pub(crate) fn sparse_arrays(&self) -> bool {
        self.observes(DynamicSource::SparseArrays)
    }
    pub(crate) fn error_views(&self) -> bool {
        self.homes.intersects(Homes::of(&[Home::ErrorPrototype]))
    }
    pub(in crate::engine) fn observes_integrity(&self) -> bool {
        self.mutates_dynamic || self.shows_descriptors || self.tests_integrity
    }
}

impl Facts {
    pub(super) fn new(values: IdxVec<LocId, Ty>) -> Self {
        let mut parents = IdxVec::default();
        for id in values.ids() {
            parents.push(id);
        }
        Self {
            values: values.map(|&ty| Value::pending(ty)),
            parents,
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

    pub(super) fn observe_dynamic_source(&mut self, source: DynamicSource) {
        use DynamicSource::*;
        if !self.flags.sources.insert(source.index()) {
            return;
        }
        // A dynamic write can leave a hole only if a compiled array also escaped.
        match source {
            DynamicArray if self.flags.observes(DynamicElementWrite) => {
                self.observe_dynamic_source(SparseArrays)
            }
            DynamicElementWrite if self.flags.observes(DynamicArray) => {
                self.observe_dynamic_source(SparseArrays)
            }
            DynamicArray | DynamicElementWrite => (),
            _ => self.mark(Fact::Flag(Flag::Source(source))),
        }
    }

    pub(super) fn mark(&mut self, fact: Fact) {
        if cfg!(any(test, debug_assertions)) {
            self.changed = true;
        }
        let active = match self.subscriptions.active_site {
            Some((owner, _)) => Some(self.subscriptions.reader(owner)),
            None => None,
        };
        let (kind, id) = fact.key();
        if let Some(row) = self.subscriptions.rows[kind].get_mut(id) {
            for &reader in &row.readers {
                self.pending.insert(reader);
            }
            // A slot can wake its own reader before the scan finishes.
            row.readers.retain(|&reader| active == Some(reader));
            if !row.readers.is_empty() {
                self.cache.clear();
            }
        }
    }

    pub(super) fn mark_dynamic(&mut self, template: Option<TemplateId>) {
        if let Some(template) = template
            && self.dynamic.insert(template.index())
        {
            self.mark(Fact::Flag(Flag::Dynamic(template)));
        }
    }

    pub(super) fn escape_constructor(&mut self, index: &ModuleIndex<'_>, id: ClassId) {
        for ancestor in index.ancestry(id) {
            if self.escaped_constructors.insert(ancestor.0 as usize) {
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
            Flag::Source(source) => self.flags.observes(source),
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
        incoming != Ty::DYNAMIC || !self.declared_arrays.contains(root.index())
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
        match types.kind(ty) {
            TyKind::Union(_)
            | TyKind::Tuple(_)
            | TyKind::Array(_)
            | TyKind::Object { .. }
            | TyKind::Promise(..)
            | TyKind::Generic { .. } => {}
            _ => return ty,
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

#[derive(Default)]
pub(super) struct Subscriptions {
    pub(super) active_site: Option<(InstanceId, Option<Point>)>,
    rows: [Vec<Dependency>; KINDS],
}

#[derive(Default, Clone)]
pub(super) struct Dependency {
    readers: Vec<Reader>,
    pub(super) delivery: Delivery,
}

impl Subscriptions {
    pub(super) fn check_reader(&self, reader: InstanceId) {
        assert_eq!(self.active_site.map(|(owner, _)| owner), Some(reader));
    }

    fn reader(&self, owner: InstanceId) -> Reader {
        match self.active_site {
            Some((active, Some(Point::Invocation(call)))) if active == owner => {
                Reader::Callback(call)
            }
            _ => Reader::Body(owner),
        }
    }

    pub(super) fn row(&mut self, fact: Fact) -> &mut Dependency {
        let (kind, id) = fact.key();
        let column = &mut self.rows[kind];
        if column.len() <= id {
            column.resize(id + 1, Dependency::default());
        }
        &mut column[id]
    }

    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) -> Delivery {
        let reader = self.reader(reader);
        let row = self.row(fact);
        let readers = &mut row.readers;
        if readers.last().is_none_or(|&last| last < reader) {
            readers.push(reader);
        } else if readers.last() != Some(&reader)
            && let Err(i) = readers.binary_search(&reader)
        {
            readers.insert(i, reader);
        }
        row.delivery
    }

    pub(super) fn observed(&self, fact: Fact) -> bool {
        let (kind, id) = fact.key();
        self.rows[kind]
            .get(id)
            .is_some_and(|row| !row.readers.is_empty())
    }

    pub(super) fn retain(&mut self, mut live: impl FnMut(Reader) -> bool) {
        for row in self.rows.iter_mut().flatten() {
            row.readers.retain(|&reader| live(reader));
        }
    }

    pub(super) fn count(&self) -> usize {
        self.rows.iter().flatten().map(|r| r.readers.len()).sum()
    }
}

#[test]
fn incompatible_array_alternatives_leave_storage_unchanged() {
    let mut types = TypeTable::new();
    let mut facts = Facts::new(IdxVec::default());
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
    let mut facts = Facts::new(IdxVec::default());
    let earlier = facts.alloc(Ty::NUMBER);
    let left = facts.alloc(Ty::NUMBER);
    let right = facts.alloc(Ty::NUMBER);

    let reader = IdxVec::<InstanceId, ()>::default().next_id();

    facts.read_storage(reader, right);
    let a = types.tracked_array_ty(Ty::NUMBER, left);
    let b = types.tracked_array_ty(Ty::NUMBER, right);
    let choices = types.union(&[a, b]);
    let view = facts.join_layouts(&mut types, choices);
    assert_eq!(facts.pending.drain().next(), Some(Reader::Body(reader)));
    facts.read_storage(reader, right);
    facts.write(&mut types, left, Ty::VOID);
    assert_eq!(facts.pending.drain().next(), Some(Reader::Body(reader)));
    assert!(types.may_be_undefined(facts[right]));

    let call = IdxVec::<InvocationId, ()>::default().next_id();
    facts.subscriptions.active_site = Some((reader, Some(Point::Invocation(call))));
    assert_eq!(facts.join_layouts(&mut types, choices), view);
    facts.subscriptions.active_site = None;
    facts.merge_layouts(&mut types, earlier, left);
    assert_eq!(facts.pending.drain().next(), Some(Reader::Callback(call)));
    assert_eq!(facts.resolve(right).0, earlier);
    assert_eq!(facts.join_layouts(&mut types, choices), view);
}

#[test]
fn nested_array_joins_reach_a_fixed_point_in_one_pass() {
    let mut types = TypeTable::new();
    let mut facts = Facts::new(IdxVec::default());
    let [a, b] = [(); 2].map(|_| {
        let row = types.tracked_array_ty(Ty::NUMBER, facts.alloc(Ty::NUMBER));
        types.tracked_array_ty(row, facts.alloc(row))
    });
    let slot = facts.alloc(a);
    facts.write(&mut types, slot, b);
    for input in [a, b] {
        assert!(!facts.join(&mut types, slot, input));
    }
}
