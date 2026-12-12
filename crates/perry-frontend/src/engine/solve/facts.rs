use super::*;
use crate::engine::types::{NameId, OriginId, PropertiesId};
use perry_mir::ValueKind;
use std::ops::Index;

/// Dynamic values and writes that can change the protocol used by reflective reads.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum DynamicSource {
    CallableProperty,
    DateValue,
    IteratorProtocol,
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
            Self::IteratorWrite(kind) => 3 + 2 * kind as usize,
            Self::UnknownIteratorWrite(kind) => 4 + 2 * kind as usize,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Fact {
    Escape(TemplateId),
    Storage(LocId),
    Origin(OriginId),
    Effects(InstanceId),
    Exposed(InstanceId),
    Inventory(InstanceId),
    /// The template's function values are dynamic objects from their creation.
    Dynamic(TemplateId),
    /// The class constructor itself escaped as a dynamic value.
    EscapedConstructor(ClassId),
    /// The closure template's values are compared with each other, so each evaluation allocates
    /// an environment that identifies it, even without captures.
    Identity(TemplateId),
    /// A function may have an own `.call` or `.apply` property, which replaces the frozen built-in.
    MutatesCallOrApply,
    DynamicSource(DynamicSource),
    /// An array element may have been deleted or written sparsely.
    SparseWrites,
    /// A boxed callable dispatcher (`BoxedDispatcher`) has been requested.
    HasBoxedCall,
    Exception(Ty),
    /// A `"then"` property or prototype may have been added dynamically to a guest object.
    MutatesThen,
    /// A nullish-initialized field of this closed record was assigned a non-nullish value.
    WidenedRecord(PropertiesId),
}

/// The number of [Fact] kinds.
const KINDS: usize = 16;

impl Fact {
    fn key(self) -> (usize, usize) {
        match self {
            Self::Escape(id) => (0, id.index()),
            Self::Storage(id) => (1, id.index()),
            Self::Dynamic(id) => (2, id.index()),
            Self::EscapedConstructor(id) => (3, id.0 as usize),
            Self::Identity(id) => (4, id.index()),
            Self::MutatesCallOrApply => (5, 0),
            Self::DynamicSource(source) => (6, source.index()),
            Self::SparseWrites => (7, 0),
            Self::HasBoxedCall => (8, 0),
            Self::MutatesThen => (9, 0),
            Self::Exception(ty) => (10, ty.index()),
            Self::WidenedRecord(id) => (11, id.index()),
            Self::Origin(id) => (12, id.index()),
            Self::Effects(id) => (13, id.index()),
            Self::Exposed(id) => (14, id.index()),
            Self::Inventory(id) => (15, id.index()),
        }
    }
}

#[derive(Default)]
pub(super) struct Facts {
    pub(super) values: IdxVec<LocId, Value>,
    pub(super) origins: Origins,
    parents: IdxVec<LocId, LocId>,
    pub(super) dirty: [BitSet; KINDS],
    pub(super) escaping: BitSet,
    pub(super) boxed_locals: BitSet,
    pub(super) dynamic: BitSet,
    pub(super) escaped_constructors: BitSet,
    pub(super) identified: BitSet,
    declared: BitSet,
    pub(super) self_nested: BitSet,
    pub(super) declared_arrays: BitSet,
    /// The objects holding built-in functions that dynamic values reach.
    pub(super) homes: Homes,
    /// Whether a compiled array reaches dynamic code, whose writes can leave holes in it.
    pub(super) dynamic_arrays: bool,
    /// Whether any reachable read can observe `Function.prototype.name`.
    pub(super) reads_function_name: bool,
    pub(super) throws_symbol: bool,
    /// Whether any reachable read can observe `Function.prototype.length`.
    pub(super) reads_function_length: bool,
    /// Whether any reachable dynamic read can observe `.constructor` on an instance.
    pub(super) reads_constructor: bool,
    /// Whether any reachable expression mutates or deletes a property on a dynamic object.
    pub(super) mutates_dynamic: bool,
    /// Whether any reachable expression observes `globalThis`.
    pub(super) uses_global_this: bool,
    /// Whether any reachable expression observes `Symbol.toStringTag`.
    pub(super) reads_to_string_tag: bool,
    /// Whether any reachable expression can hold a built-in prototype: it reads a `prototype`
    /// or `__proto__` property, or asks for an object's prototype.
    pub(super) reads_prototype: bool,
    /// Whether any reachable expression takes a descriptor of a dynamic object.
    pub(super) shows_descriptors: bool,
    /// Whether any reachable expression tests the integrity of a dynamic object.
    pub(super) tests_integrity: bool,
    /// Whether any reachable expression may mutate a `.call` or `.apply` property on a function.
    pub(super) mutates_call_or_apply: bool,
    dynamic_sources: BitSet,
    /// Whether a boxed callable dispatcher has been requested.
    pub(super) has_boxed_call: bool,
    /// Whether a `"then"` property or prototype may have been written dynamically.
    pub(super) mutates_then: bool,
    /// Fields initialized with `undefined` or `null` that received a non-nullish write.
    pub(super) widened_fields: HashMap<PropertiesId, Vec<NameId>>,
}

pub(super) struct ResolvedFacts {
    pub(super) locations: IdxVec<LocId, Ty>,
    pub(super) self_nested_locs: BitSet,
    pub(super) escaping_env_templates: BitSet,
    pub(super) boxed_locals: BitSet,
    pub(super) flags: ProgramFlags,
}

/// What reachable code observes of built-in objects and function metadata, program-wide.
#[derive(Debug)]
pub(crate) struct ProgramFlags {
    pub(crate) homes: Homes,
    pub(crate) reads_function_name: bool,
    /// An unknown thrown value or rejection can carry a symbol where its source boxes one.
    pub(crate) throws_symbol: bool,
    pub(crate) reads_function_length: bool,
    pub(crate) uses_global_this: bool,
    /// Whether code can hold a built-in prototype ([Facts::reads_prototype]).
    pub(crate) reads_prototype: bool,
    /// Whether code mutates, describes or tests the integrity of a dynamic object, which tells a
    /// frozen object from an unfrozen one.
    pub(crate) observes_integrity: bool,
    /// Whether an error can become a dynamic value ([perry_mir::mark_error_views]), whose own
    /// properties dynamic code can change and whose name its prototype holds.
    pub(crate) error_views: bool,
    pub(crate) reads_to_string_tag: bool,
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
            homes: Homes::of(&[
                Home::ObjectPrototype,
                Home::ArrayPrototype,
                Home::StringPrototype,
            ]),
            ..Self::default()
        }
    }

    pub(super) fn observe_dynamic_source(&mut self, source: DynamicSource) {
        if self.dynamic_sources.insert(source.index()) {
            self.mark(Fact::DynamicSource(source));
        }
    }

    pub(super) fn widen_field(&mut self, props: PropertiesId, name: NameId) {
        let fields = self.widened_fields.entry(props).or_default();
        if !fields.contains(&name) {
            fields.push(name);
            self.mark(Fact::WidenedRecord(props));
        }
    }

    pub(super) fn mark(&mut self, fact: Fact) {
        let (kind, id) = fact.key();
        self.dirty[kind].insert(id);
    }

    /// Marks `id` and every superclass in its heritage chain as an escaped constructor whose
    /// statics and prototype methods may be observed or mutated dynamically.
    pub(super) fn escape_constructor(&mut self, index: &ModuleIndex<'_>, id: ClassId) {
        for ancestor in index.ancestry(id) {
            if self.escaped_constructors.insert(ancestor.0 as usize) {
                self.mark(Fact::EscapedConstructor(ancestor));
            }
            if let Some(template) = index.class(ancestor).identity_template()
                && self.dynamic.insert(template.index())
            {
                self.mark(Fact::Dynamic(template));
            }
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

    pub(super) fn activation(&mut self, values: Vec<Ty>) -> ActivationSpan {
        let span = self
            .values
            .append_activation(values.into_iter().map(Value::pending));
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

    pub(super) fn resolve(&self, mut loc: LocId) -> (LocId, Ty) {
        while self.parents[loc] != loc {
            loc = self.parents[loc];
        }
        (loc, self.values[loc].ty)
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
    pub(super) fn can_share_elements(&self, types: &mut TypeTable, a: Ty, b: Ty) -> bool {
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
        let array_elem = |ty| match types.array_storage_loc(ty) {
            Some(loc) => Some(self.resolve(loc).1),
            None => match types.kind(ty) {
                TyKind::Array(elem) => Some(elem),
                _ => None,
            },
        };
        if let (Some(la), Some(lb)) = (types.array_storage_loc(pa), types.array_storage_loc(pb))
            && self.resolve(la).0 == self.resolve(lb).0
        {
            return true;
        }
        if let (Some(la), Some(lb)) = (array_elem(pa), array_elem(pb)) {
            return self.can_share_elements(types, la, lb);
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
    pub(super) fn can_share_locations(&self, types: &mut TypeTable, a: LocId, b: LocId) -> bool {
        let (ra, va) = self.resolve(a);
        let (rb, vb) = self.resolve(b);
        if ra == rb {
            return true;
        }
        if !self.can_widen(ra, vb) || !self.can_widen(rb, va) {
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

    fn accepts_context(&self, types: &mut TypeTable, root: LocId, stored: Ty, element: Ty) -> bool {
        self.can_widen(root, element)
            && (stored == Ty::BOTTOM
                || self.can_share_elements(types, stored, element)
                    && types.accepts(element, stored))
            && !types.contains_cell(element, root, |l| self.resolve(l))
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
        let members = types.ty_slice(span).to_vec();
        let mut groups: Vec<(LocId, Ty)> = Vec::new();
        // Decide which tuples need an array layout against the original alternatives.
        // Another tuple becoming an array cannot justify the conversion.
        for &member in &members {
            let Some(loc) = types.list_layout(member) else {
                continue;
            };
            let mut member = member;
            if let TyKind::Tuple(slots) = types.kind(member) {
                let element = types.union_span(slots);
                if members.iter().any(|&other| {
                    if let Some(array) = types.array_storage_loc(other) {
                        let (root, stored) = self.resolve(array);
                        self.can_widen(root, element)
                            && self.can_share_elements(types, stored, element)
                            && !types.contains_cell(element, root, |l| self.resolve(l))
                    } else if let TyKind::Array(target) = types.kind(other) {
                        self.accepts_context(types, self.resolve(loc).0, element, target)
                    } else {
                        false
                    }
                }) {
                    self.write(types, loc, element);
                    member = types.tracked_array_ty(element, loc);
                }
            }
            let (root, value) = self.resolve(loc);
            let positional = types.tuple_layout(member).is_some();
            let group = groups.iter_mut().find(|(other, peer)| {
                if (positional || types.tuple_layout(*peer).is_some())
                    && types
                        .paired_tuples(types.kind(member), types.kind(*peer))
                        .is_none()
                {
                    return false;
                }
                let (rep, stored) = self.resolve(*other);
                root == rep
                    || self.can_share_locations(types, root, rep)
                        && !types.contains_cell(value, rep, |l| self.resolve(l))
                        && !types.contains_cell(stored, root, |l| self.resolve(l))
            });
            if let Some((rep, ty)) = group {
                self.merge_layouts(types, *rep, root);
                *rep = self.root(*rep);
                let state = self.values[*rep].ty;
                *ty = if positional {
                    let a = types.array_at(*ty, *rep);
                    let b = types.array_at(member, *rep);
                    types.join(a, b)
                } else if types.is_open(state)
                    || types.tracked_array(*ty).is_none() && types.tracked_array(member).is_none()
                {
                    types.cell(*rep, CellKind::Array)
                } else {
                    types.tracked_array_ty(state, *rep)
                };
            } else {
                groups.push((root, member));
            }
        }
        let mut kept = Vec::new();
        for member in members {
            if types.list_layout(member).is_some() {
                continue;
            }
            if let TyKind::Array(element) = types.kind(member)
                && let Some((rep, ty)) = groups.iter_mut().find(|(rep, ty)| {
                    types.array_storage_loc(*ty).is_some()
                        && self.accepts_context(types, *rep, self.values[*rep].ty, element)
                })
            {
                self.write(types, *rep, element);
                *ty = types.array_at_state(*ty, self.values[*rep].ty, *rep);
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
        debug_assert_eq!(self.values[alias].refs, Refs::Pending);
        debug_assert_eq!(self.values[root].refs, Refs::Pending);
        let merged = self.values[alias].ty;
        let self_nested = types.contains_cell(merged, root, |loc| self.resolve(loc))
            || types.contains_cell(self.values[root].ty, alias, |loc| self.resolve(loc));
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
            boxed_locals: self.boxed_locals,
            flags: ProgramFlags {
                homes: self.homes,
                reads_function_name: self.reads_function_name,
                throws_symbol: self.throws_symbol,
                reads_function_length: self.reads_function_length,
                uses_global_this: self.uses_global_this,
                reads_prototype: self.reads_prototype,
                observes_integrity: self.mutates_dynamic
                    || self.shows_descriptors
                    || self.tests_integrity,
                error_views: self.homes.intersects(Homes::of(&[Home::ErrorPrototype])),
                reads_to_string_tag: self.reads_to_string_tag,
            },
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
    pub(super) inputs: IdxVec<InstanceId, Vec<Fact>>,
    readers: [Vec<Vec<InstanceId>>; KINDS],
}

impl Subscriptions {
    pub(super) fn read_storage(
        &mut self,
        facts: &Facts,
        reader: Option<InstanceId>,
        loc: LocId,
    ) -> (LocId, Ty) {
        let (root, value) = facts.resolve(loc);
        if let Some(reader) = reader {
            self.read(reader, Fact::Storage(root));
        }
        (root, value)
    }

    pub(super) fn read_source(
        &mut self,
        reader: InstanceId,
        source: DynamicSource,
        facts: &Facts,
    ) -> bool {
        self.read(reader, Fact::DynamicSource(source));
        facts.dynamic_sources.contains(source.index())
    }

    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) {
        let (kind, id) = fact.key();
        let column = &mut self.readers[kind];
        if column.len() <= id {
            column.resize_with(id + 1, Vec::new);
        }
        let readers = &mut column[id];
        if let Err(index) = readers.binary_search(&reader) {
            readers.insert(index, reader);
            self.inputs[reader].push(fact);
        }
    }

    pub(super) fn observed(&self, fact: Fact) -> bool {
        let (kind, id) = fact.key();
        self.readers[kind]
            .get(id)
            .is_some_and(|readers| !readers.is_empty())
    }

    pub(super) fn forget(&mut self, reader: InstanceId) {
        for fact in self.inputs[reader].drain(..) {
            let (kind, id) = fact.key();
            if let Some(readers) = self.readers[kind].get_mut(id)
                && let Ok(index) = readers.binary_search(&reader)
            {
                readers.remove(index);
            }
        }
    }

    pub(super) fn affected<'a>(
        &'a self,
        dirty: &'a [BitSet; KINDS],
    ) -> impl Iterator<Item = InstanceId> + 'a {
        dirty
            .iter()
            .zip(&self.readers)
            .flat_map(|(dirty, readers)| {
                dirty
                    .iter()
                    .filter_map(|id| readers.get(id))
                    .flatten()
                    .copied()
            })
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
    let left = facts.alloc(Ty::NUMBER);
    let right = facts.alloc(Ty::NUMBER);
    let mut subscriptions = Subscriptions::default();
    let reader = subscriptions.inputs.push(Vec::new());
    subscriptions.read_storage(&facts, Some(reader), right);
    facts.merge_layouts(&mut types, left, right);
    assert_eq!(
        subscriptions.affected(&facts.dirty).collect::<Vec<_>>(),
        [reader]
    );
    subscriptions.forget(reader);
    facts.dirty.iter_mut().for_each(BitSet::make_empty);
    subscriptions.read_storage(&facts, Some(reader), right);
    facts.write(&mut types, left, Ty::VOID);
    assert_eq!(
        subscriptions.affected(&facts.dirty).collect::<Vec<_>>(),
        [reader]
    );
    assert!(types.may_be_undefined(facts[right]));
}
