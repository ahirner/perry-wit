//! Interned solver types, canonical unions, and monotone joins.
mod algebra;
pub(super) mod arrays;
pub(super) mod context;
mod fields;
pub(super) use fields::field_storage;
mod functions;
mod idx;
mod literals;
mod records;
mod unions;
mod values;
use algebra::{MAX_TYPE_DEPTH, Mode};
use perry_mir::{AbsenceStorage, join::Monotone};
use records::Pairing;
mod rewrite;
pub(super) use rewrite::{ChildPairs, Slot, TypeContext, try_map_slots};
mod wit;
use super::BitSet;
use crate::{Absence, shapes};
pub(crate) use idx::*;
pub(crate) use literals::comparison;
use perry_hir::types::Type as HirType;
use pliron::context::Context;
use std::collections::HashMap;
use unions::insert_type;
pub(crate) use wit::WitView;

#[derive(Clone, Copy)]
struct TypeInfo {
    kind: TyKind,
    open: bool,
    has_type_parameter: bool,
    has_layout: bool,
    has_tracked_array: bool,
    may_store_promise: bool,
    layout: Option<LocId>,
    depth: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TypeKey {
    Kind(TyKind),
    Layout(TyKind, LocId),
    // Mutable inputs retain their storage obligations when the current element equals
    // that of a fixed array. Only undeclared inputs can grow from later writes.
    ArrayInput { element: Ty, declared: bool },
}

#[derive(Default)]
pub(crate) struct TypeTable {
    entries: IdxVec<Ty, TypeInfo>,
    kind_index: HashMap<TypeKey, Ty>,
    members: Interned<TypeListId, Box<[Ty]>>,
    properties: Interned<PropertiesId, Box<[ObjectProp]>>,
    record_layouts: IdxVec<PropertiesId, Option<PropertiesId>>,
    unions: Vec<Ty>,
    cases: Interned<CasesId, Box<[VariantCase]>>,
    names: Interned<NameId, Box<str>>,
    scratch: Vec<Ty>,
    pub(crate) applications: HashMap<shapes::generics::InstanceKey, shapes::generics::Application>,
    wit_shapes: HashMap<wit::WitKey, Ty>,
    /// The built-in generic types whose storage of absences is not fixed.
    pub(in crate::engine) absence_storage: Vec<(shapes::TypeName, AbsenceStorage)>,
}

/// An interned list remains immutable while the table grows.
#[derive(Clone, Copy)]
pub(super) struct TypeItem(TypeListId, usize);

impl std::ops::Index<TypeItem> for TypeTable {
    type Output = Ty;
    fn index(&self, TypeItem(list, i): TypeItem) -> &Ty {
        &self.members[list][i]
    }
}

impl Ty {
    fn absence_in(self, states: Absence) -> Option<Absence> {
        self.absence().filter(|s| s.is_subset_of(states))
    }

    pub(crate) fn excluding(
        excluded: Absence,
        removed: &mut Option<Absence>,
    ) -> impl FnMut(&Ty) -> bool {
        move |member| match member.absence_in(excluded) {
            Some(state) => {
                removed.advance(Some(state));
                false
            }
            _ => true,
        }
    }
}

impl TypeTable {
    pub(crate) fn new() -> Self {
        let mut table = Self {
            kind_index: HashMap::with_capacity(64),
            ..Self::default()
        };
        for kind in INITIAL_KINDS {
            table.intern_kind(kind);
        }
        table
    }

    fn intern(&mut self, key: TypeKey) -> Ty {
        if let Some(&ty) = self.kind_index.get(&key) {
            return ty;
        }
        let (kind, layout) = match key {
            TypeKey::Kind(kind) => (kind, None),
            TypeKey::Layout(kind, loc) => (kind, Some(loc)),
            TypeKey::ArrayInput { element, .. } => (TyKind::Array(element), None),
        };
        let mut open = matches!(kind, TyKind::Bottom | TyKind::Open | TyKind::TypeVar(_));
        let mut may_store_promise = matches!(
            kind,
            TyKind::Promise(..) | TyKind::Named(_) | TyKind::Generic { .. }
        );
        let mut has_layout = layout.is_some() || kind.is_array_cell();
        let mut has_tracked_array =
            layout.is_some() || matches!(kind, TyKind::Cell {kind,..} if kind == CellKind::Array);
        let mut depth: u8 = 0;
        let mut has_type_parameter = matches!(kind, TyKind::TypeVar(_));
        for child in self.children(kind) {
            let meta = self.entries[child];
            has_type_parameter |= meta.has_type_parameter;
            if Self::stores_children(kind) {
                has_layout |= meta.has_layout;
                has_tracked_array |= meta.has_tracked_array;
            }
            if !matches!(kind, TyKind::Signature { .. }) {
                open |= meta.open && !matches!(kind, TyKind::Caught(_));
                may_store_promise |= meta.may_store_promise;
                depth = depth.max(meta.depth);
            }
        }
        if Self::is_composite(kind) || matches!(kind, TyKind::Variant(_)) {
            depth = depth.saturating_add(1);
        }
        let ty = self.entries.push(TypeInfo {
            kind,
            layout,
            open,
            has_type_parameter,
            has_layout,
            has_tracked_array,
            depth,
            may_store_promise,
        });
        if matches!(kind, TyKind::Union(_)) && !has_type_parameter {
            self.unions.push(ty);
        }
        self.kind_index.insert(key, ty);
        ty
    }

    pub(crate) fn ids(&self) -> impl Iterator<Item = Ty> + use<> {
        self.entries.ids()
    }

    pub(crate) fn kind(&self, ty: Ty) -> TyKind {
        self.entries[ty].kind
    }
    pub(super) fn items(
        &self,
        list: TypeListId,
    ) -> impl ExactSizeIterator<Item = TypeItem> + Clone + use<> {
        (0..self.members[list].len()).map(move |i| TypeItem(list, i))
    }
    pub(crate) fn tuple_slice(&self, ty: Ty) -> &[Ty] {
        match self.kind(ty) {
            TyKind::Tuple(span) => self.ty_slice(span),
            _ => &[],
        }
    }
    pub(crate) fn variant_cases(&self, id: CasesId) -> &[VariantCase] {
        &self.cases[id]
    }
    pub(crate) fn object_slice(&self, id: PropertiesId) -> &[ObjectProp] {
        &self.properties[id]
    }

    pub(crate) fn record_layout(&self, id: PropertiesId) -> Option<PropertiesId> {
        self.record_layouts.get(id).copied().flatten()
    }

    pub(crate) fn set_record_layout(&mut self, id: PropertiesId, layout: PropertiesId) {
        *self.record_layouts.slot(id) = Some(layout);
    }

    pub(crate) fn take_unions(&mut self) -> Vec<Ty> {
        std::mem::take(&mut self.unions)
    }

    pub(crate) fn named_field(
        &self,
        props: PropertiesId,
        position: usize,
        name: &str,
    ) -> Option<(usize, &ObjectProp)> {
        let id = match self.object_slice(props).get(position) {
            Some(field) if self.name_str(field.name) == name => field.name,
            _ => self.names.id(name)?,
        };
        self.matching_field(props, position, id)
    }

    pub(crate) fn matching_field(
        &self,
        props: PropertiesId,
        position: usize,
        name: NameId,
    ) -> Option<(usize, &ObjectProp)> {
        let fields = self.object_slice(props);
        let at = records::field_index(fields, position, name)?;
        Some((at, &fields[at]))
    }

    pub(crate) fn name_str(&self, id: NameId) -> &str {
        &self.names[id]
    }

    pub(crate) fn intern_name(&mut self, name: &str) -> NameId {
        self.names.intern(name)
    }

    fn intern_kind(&mut self, kind: TyKind) -> Ty {
        self.intern(TypeKey::Kind(kind))
    }

    pub(crate) fn tracked_array(&self, ty: Ty) -> Option<LocId> {
        self.entries[ty]
            .layout
            .filter(|_| matches!(self.kind(ty), TyKind::Array(_)))
    }

    pub(crate) fn tuple_layout(&self, ty: Ty) -> Option<LocId> {
        self.entries[ty]
            .layout
            .filter(|_| matches!(self.kind(ty), TyKind::Tuple(_)))
    }

    pub(super) fn tuple_shape(&mut self, ty: Ty) -> Option<Ty> {
        self.tuple_layout(ty)?;
        Some(self.intern_kind(self.kind(ty)))
    }

    pub(super) fn has_layout(&self, ty: Ty) -> bool {
        self.entries[ty].has_layout
    }

    pub(crate) fn has_tracked_array(&self, ty: Ty) -> bool {
        self.entries[ty].has_tracked_array
    }

    pub(super) fn tracked_array_ty(&mut self, element: Ty, loc: LocId) -> Ty {
        self.intern(TypeKey::Layout(TyKind::Array(element), loc))
    }

    pub(super) fn array_storage_loc(&self, ty: Ty) -> Option<LocId> {
        match self.kind(ty) {
            TyKind::Cell { loc, kind } if kind.is_array() => Some(loc),
            _ => self.tracked_array(ty),
        }
    }

    pub(crate) fn list_layout(&self, ty: Ty) -> Option<LocId> {
        self.array_storage_loc(ty).or_else(|| self.tuple_layout(ty))
    }

    pub(super) fn array_at(&mut self, ty: Ty, loc: LocId) -> Ty {
        match self.kind(ty) {
            kind @ TyKind::Tuple(_) => self.intern(TypeKey::Layout(kind, loc)),
            TyKind::Array(element) if self.tracked_array(ty).is_some() => {
                self.tracked_array_ty(element, loc)
            }
            _ => self.cell(loc, CellKind::Array),
        }
    }

    pub(super) fn array_at_state(&mut self, ty: Ty, state: Ty, loc: LocId) -> Ty {
        if self.tracked_array(ty).is_some() {
            self.tracked_array_ty(state, loc)
        } else {
            self.array_at(ty, loc)
        }
    }

    pub(super) fn representation(&mut self, ty: Ty) -> Ty {
        self.rewrite(ty, &mut |types, item| {
            if types.tuple_layout(item).is_some() {
                Some(types.intern_kind(types.kind(item)))
            } else if types.tracked_array(item).is_some()
                && let TyKind::Array(inner) = types.kind(item)
            {
                let inner = types.representation(inner);
                Some(types.array(inner))
            } else {
                None
            }
        })
    }

    pub(crate) fn named(&mut self, ctx: &Context, name: &str) -> Ty {
        self.intern_kind(TyKind::Named(shapes::TypeName::new(ctx, name.into())))
    }
    pub(crate) fn caught_value(&mut self, reason: Ty) -> Ty {
        self.intern_kind(TyKind::Caught(reason))
    }

    pub(crate) fn caught_reason(&self, ty: Ty) -> Option<Ty> {
        match self.kind(ty) {
            TyKind::Caught(reason) => Some(reason),
            _ => None,
        }
    }

    pub(crate) fn regex(&mut self, shape: perry_mir::RegexShape) -> Ty {
        self.intern_kind(TyKind::Regex(shape))
    }
    pub(crate) fn array(&mut self, element: Ty) -> Ty {
        self.intern_kind(TyKind::Array(element))
    }
    pub(super) fn array_storage_key(&mut self, element: Ty, declared: bool) -> Ty {
        self.intern(TypeKey::ArrayInput { element, declared })
    }

    pub(crate) fn cell(&mut self, loc: LocId, kind: CellKind) -> Ty {
        self.intern_kind(TyKind::Cell { loc, kind })
    }
    pub(crate) fn promise(&mut self, inner: Ty) -> Ty {
        self.promise_rejecting(inner, Ty::BOXED_REASON)
    }
    pub(in crate::engine) fn promise_rejecting(&mut self, inner: Ty, reason: Ty) -> Ty {
        if inner == Ty::BOTTOM {
            return Ty::BOTTOM;
        }
        let reason = if reason == Ty::DYNAMIC {
            Ty::BOXED_REASON
        } else {
            reason
        };
        self.intern_kind(TyKind::Promise(inner, reason))
    }
    pub(crate) fn func(&mut self, identity: FuncIdentity) -> Ty {
        self.intern_kind(TyKind::Func(identity))
    }
    pub(crate) fn class_constructor(&mut self, id: crate::source::ClassId) -> Ty {
        self.intern_kind(TyKind::ClassConstructor(id))
    }

    pub(crate) fn class_inst(&mut self, inst: ClassInstId) -> Ty {
        self.intern_kind(TyKind::ClassInst(inst))
    }

    pub(crate) fn type_list(&mut self, items: &[Ty]) -> TypeListId {
        self.members.intern(items)
    }

    pub(crate) fn tuple(&mut self, items: &[Ty]) -> Ty {
        let span = self.type_list(items);
        self.intern_kind(TyKind::Tuple(span))
    }
    pub(crate) fn generic(&mut self, base: shapes::TypeName, args: &[Ty]) -> Ty {
        let args = self.type_list(args);
        self.generic_with_args(base, args)
    }

    pub(super) fn generic_with_args(&mut self, base: shapes::TypeName, args: TypeListId) -> Ty {
        self.intern_kind(TyKind::Generic { base, args })
    }
    pub(crate) fn property(&mut self, name: &str, ty: Ty, optional: bool) -> ObjectProp {
        ObjectProp {
            name: self.intern_name(name),
            ty,
            optional,
            readonly: false,
        }
    }

    pub(crate) fn closed_record(&self, ty: Ty) -> Option<PropertiesId> {
        match self.kind(ty) {
            TyKind::Object { props, index: None } => Some(props),
            _ => None,
        }
    }

    pub(crate) fn intern_properties(&mut self, props: &[ObjectProp]) -> PropertiesId {
        self.properties.intern(props)
    }

    pub(crate) fn record_type(&mut self, props: PropertiesId) -> Ty {
        self.intern_kind(TyKind::Object { props, index: None })
    }

    pub(crate) fn object(&mut self, props: &[ObjectProp], index: Option<Ty>) -> Ty {
        let props = self.intern_properties(props);
        self.intern_kind(TyKind::Object { props, index })
    }

    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        unions::flatten(self, &mut flat, members);
        unions::finish(self, flat)
    }

    pub(crate) fn union_span(&mut self, span: TypeListId) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        unions::flatten(self, &mut flat, self.ty_slice(span));
        unions::finish(self, flat)
    }

    fn join_distinct(&mut self, a: Ty, b: Ty) -> Ty {
        if matches!(self.kind(a), TyKind::Union(_)) || matches!(self.kind(b), TyKind::Union(_)) {
            // Absence does not change how two versions of one record pair.
            let (left, la) = self.strip_nullish(a);
            let (right, ra) = self.strip_nullish(b);
            if self.closed_record(left).is_some() && self.closed_record(right).is_some() {
                let joined = self.join(left, right);
                return self.with_absences(joined, la.join(ra));
            }
            let mut members = std::mem::take(&mut self.scratch);
            members.clear();
            members.extend_from_slice(self.alternatives(&a));
            let mut index = 0;
            while let Some(&other) = self.alternatives(&b).get(index) {
                index += 1;
                let next = match members
                    .iter()
                    .position(|&ty| self.same_shape(ty, other, false))
                {
                    Some(i) => self.join(members.remove(i), other),
                    None => other,
                };
                insert_type(&mut members, next);
            }
            unions::finish(self, members)
        } else if let (Some(left), Some(right)) = (self.caught_reason(a), self.caught_reason(b)) {
            let reason = self.join_reasons(left, right);
            self.caught_value(reason)
        } else if let (TyKind::Promise(value, left), TyKind::Promise(other, right)) =
            (self.kind(a), self.kind(b))
            // A rejected-only promise has no fulfillment layout to convert.
            && (value == Ty::NEVER || other == Ty::NEVER || self.same_shape(a, b, false))
        {
            let value = self.join(value, other);
            let reason = self.join_reasons(left, right);
            self.promise_rejecting(value, reason)
        } else if let (TyKind::Array(left), TyKind::Array(right)) = (self.kind(a), self.kind(b))
            && self.tracked_array(a).is_none()
            && self.tracked_array(b).is_none()
            && left != right
            && self.same_shape(left, right, false)
        {
            let element = self.join(left, right);
            self.array(element)
        } else if let (TyKind::Generic { base, args: left }, TyKind::Generic { args: right, .. }) =
            (self.kind(a), self.kind(b))
            && self.same_shape(a, b, false)
        {
            let mut args = self.ty_slice(left).to_vec();
            for (arg, other) in args.iter_mut().zip(self.ty_slice(right).to_vec()) {
                *arg = self.join(*arg, other);
            }
            self.generic(base, &args)
        } else if let Some(mut pairs) = self.paired_tuples(self.kind(a), self.kind(b)) {
            let layout = match (self.tuple_layout(a), self.tuple_layout(b)) {
                (Some(l), Some(r)) if l != r => return self.union(&[a, b]),
                (l, r) => l.or(r),
            };
            let mut items = Vec::with_capacity(self.tuple_slice(a).len());
            while let Some((l, r)) = pairs.next_match(self) {
                items.push(self.join(l, r));
            }
            let tuple = self.tuple(&items);
            layout.map_or(tuple, |loc| self.array_at(tuple, loc))
        } else if let (Some(left), Some(right)) = (self.listed(a), self.listed(b))
            && self.entries[a].layout.is_none()
            && self.entries[b].layout.is_none()
            && matches!(
                (self.kind(a), self.kind(b)),
                (TyKind::Tuple(_), _) | (_, TyKind::Tuple(_))
            )
        {
            // A tuple that meets another list widens to the array of their elements, as
            // TypeScript types the literal outside a tuple context.
            let element = self.join(left, right);
            self.array(element)
        } else {
            self.union(&[a, b])
        }
    }

    /// The element type of an array, or the union of the elements of a tuple.
    pub(crate) fn listed(&mut self, ty: Ty) -> Option<Ty> {
        match self.kind(ty) {
            TyKind::Array(element) => Some(element),
            TyKind::Tuple(span) => Some(self.union_span(span)),
            _ => None,
        }
    }

    /// Rejection and catch summaries share storage. A record field can also widen to a
    /// dynamic value or a set of callable identities; mutable array elements keep that distinction.
    pub(super) fn same_shape(&self, a: Ty, b: Ty, widen_fields: bool) -> bool {
        if a == b
            || widen_fields
                && (a == Ty::DYNAMIC
                    || b == Ty::DYNAMIC
                    || self.is_function_set(a) && self.is_function_set(b))
        {
            return true;
        }
        if widen_fields
            && (self
                .alternatives(&a)
                .iter()
                .chain(self.alternatives(&b))
                .any(|t| t.absence().is_some()))
        {
            let present = |t: &&Ty| t.absence().is_none();
            let mut left = self.alternatives(&a).iter().filter(present).copied();
            let mut right = self.alternatives(&b).iter().filter(present).copied();
            match (left.next(), right.next()) {
                (None, _) | (_, None) => return true,
                (Some(l), Some(r))
                    if left.clone().next().is_none() && right.clone().next().is_none() =>
                {
                    return self.same_shape(l, r, true);
                }
                (Some(l), Some(r)) if l == r && left.eq(right) => return true,
                _ => {}
            }
        }
        match (self.kind(a), self.kind(b)) {
            (TyKind::Caught(_), TyKind::Caught(_)) => return true,
            (TyKind::Union(l), TyKind::Union(r)) => {
                return [(l, r), (r, l)].into_iter().all(|(from, to)| {
                    self.ty_slice(from).iter().all(|&value| {
                        self.ty_slice(to)
                            .iter()
                            .any(|&other| self.same_shape(value, other, false))
                    })
                });
            }
            (
                TyKind::Generic { base, args: l },
                TyKind::Generic {
                    base: other,
                    args: r,
                },
            ) => {
                let storage = (self.absence_storage.iter())
                    .find(|(name, _)| *name == base)
                    .map_or(AbsenceStorage::Fixed, |&(_, storage)| storage);
                let present = |ty| {
                    self.alternatives(ty)
                        .iter()
                        .filter(|t| t.absence().is_none())
                };
                let (l, r) = (self.ty_slice(l), self.ty_slice(r));
                return base == other
                    && l.len() == r.len()
                    && l.iter().zip(r).all(|(l, r)| {
                        present(l).eq(present(r))
                            && storage.shares(self.contents(*l).absent, self.contents(*r).absent)
                    });
            }
            (TyKind::Promise(l, _), TyKind::Promise(r, _)) => {
                let can_widen = self.is_nullish_only(l)
                    || self.is_nullish_only(r)
                    || self.closed_record(l).is_some() && self.closed_record(r).is_some();
                return self.same_shape(l, r, can_widen);
            }
            (TyKind::Array(l), TyKind::Array(r)) => {
                if self.tracked_array(a).is_some() || self.tracked_array(b).is_some() {
                    let (l, r) = (self.widened(l), self.widened(r));
                    return widen_fields && (l == r || self.same_shape(l, r, true));
                }
                return l != r && self.same_shape(l, r, false);
            }
            (TyKind::Tuple(l), TyKind::Tuple(r)) => {
                return self.ty_slice(l).len() == self.ty_slice(r).len()
                    && (widen_fields || self.tuple_layout(a) == self.tuple_layout(b));
            }
            _ if widen_fields
                && self.array_storage_loc(a).is_some()
                && self.array_storage_loc(b).is_some() =>
            {
                return true;
            }
            _ => {}
        }
        let mode = if widen_fields {
            Pairing::Widen
        } else {
            Pairing::Exact
        };
        records::paired_records(self, a, b, mode).is_some()
    }
}

pub(in crate::engine) fn numeric_name(name: &str) -> bool {
    name.parse::<f64>().is_ok()
}

impl TypeTable {
    /// Whether the annotation `ty` fixes the layout of what it binds. Values decide the layout
    /// under an open annotation, such as `any`, `object` or `{}`, and one that admits a function.
    pub(crate) fn fixes_layout(&self, ty: Ty) -> bool {
        !self.is_open(ty) && !self.annotates_function(ty)
    }

    pub(in crate::engine) fn literal_context(&self, ty: Ty) -> Option<Ty> {
        self.fixes_layout(ty).then_some(ty)
    }

    pub(crate) fn may_reference(&self, ty: Ty) -> bool {
        self.contents(ty).reference
    }

    pub(crate) fn join(&mut self, a: Ty, b: Ty) -> Ty {
        algebra::merge(self, a, b, Mode::Plain).0
    }

    pub(crate) fn covers_alternatives(&self, wide: Ty, narrow: Ty) -> bool {
        algebra::covers(self, wide, narrow)
    }

    pub(crate) fn contents(&self, ty: Ty) -> fields::Contents {
        let mut flags = fields::Contents {
            reference: false,
            function: false,
            absent: None,
        };
        let members = self.alternatives(&ty);
        for &member in members {
            let kind = self.kind(member);
            flags.reference |= kind.scalar().is_none()
                && !matches!(
                    kind,
                    TyKind::Void | TyKind::Null | TyKind::Never | TyKind::Symbol
                );
            flags.function |= kind.function().is_some();
            flags.absent = flags.absent.join(member.absence());
        }
        flags
    }

    pub(crate) fn intern_symbol(&mut self, ctx: &Context, name: shapes::TypeName) -> NameId {
        self.intern_name(name.get(ctx))
    }

    pub(crate) fn bytes(&self, name: NameId) -> &[u8] {
        self.name_str(name).as_bytes()
    }
    pub(crate) fn numeric(&self, name: NameId) -> bool {
        numeric_name(self.name_str(name))
    }

    pub(crate) fn ty_slice(&self, span: TypeListId) -> &[Ty] {
        &self.members[span]
    }

    pub(crate) fn record_fields(&self, ty: Ty) -> Option<&[ObjectProp]> {
        Some(self.object_slice(self.closed_record(ty)?))
    }

    pub(crate) fn pairable(&self, left: Ty, right: Ty, widen_fields: bool) -> bool {
        if self.same_shape(left, right, widen_fields) {
            return true;
        }
        // A projection can grow from one instantiation to a set of them.
        // Pair the enclosing records when one field already covers both.
        let covers = |wide, narrow| {
            self.covers_alternatives(wide, narrow)
                && (!self.may_reference(wide)
                    || self
                        .common(wide, |kind| match kind {
                            TyKind::Generic { base, .. } => Some(base),
                            _ => None,
                        })
                        .is_some())
        };
        widen_fields && (covers(left, right) || covers(right, left))
    }

    pub(crate) fn rebuild_record(&mut self, ty: Ty, fields: &[ObjectProp]) -> Ty {
        let props = self.intern_properties(fields);
        self.rebuild(ty, self.kind(ty), TyKind::Object { props, index: None })
    }

    fn is_composite(kind: TyKind) -> bool {
        matches!(
            kind,
            TyKind::Array(_)
                | TyKind::Object { .. }
                | TyKind::Tuple(_)
                | TyKind::Generic { .. }
                | TyKind::Promise(..)
                | TyKind::Caught(_)
        )
    }

    pub(crate) fn join_bounded(&mut self, old: Ty, value: Ty) -> (Ty, bool) {
        algebra::merge(self, old, value, Mode::Bounded)
    }

    /// Keep each thrown representation distinct: the catch receives the actual payload.
    pub(crate) fn join_reasons(&mut self, old: Ty, value: Ty) -> Ty {
        let boxed = |ty| {
            if ty == Ty::DYNAMIC {
                Ty::BOXED_REASON
            } else {
                ty
            }
        };
        algebra::merge(self, boxed(old), boxed(value), Mode::Reasons).0
    }

    pub(crate) fn integer_domain(
        &self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
        ty: Ty,
    ) -> Option<perry_contract::types::Integer> {
        let TyKind::Named(name) = self.kind(ty) else {
            return None;
        };
        decls.integer_spec(ctx, name)
    }

    fn normalize_atom(&self, ctx: &Context, decls: &shapes::Declarations<'_>, ty: Ty) -> Ty {
        if ty == Ty::INT32
            || self
                .integer_domain(ctx, decls, ty)
                .is_some_and(|domain| domain.bits() < 64)
        {
            Ty::NUMBER
        } else {
            self.widened(ty)
        }
    }

    pub(crate) fn normalize_for_storage(
        &mut self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
        ty: Ty,
    ) -> Ty {
        let TyKind::Union(span) = self.kind(ty) else {
            return self.normalize_atom(ctx, decls, ty);
        };
        let mut flat = std::mem::take(&mut self.scratch);
        flat.clear();
        for &m in self.ty_slice(span) {
            insert_type(&mut flat, self.normalize_atom(ctx, decls, m));
        }
        let res = unions::intern(self, &flat);
        self.scratch = flat;
        res
    }

    pub(crate) fn is_nullish_only(&self, ty: Ty) -> bool {
        self.alternatives(&ty)
            .iter()
            .all(|ty| ty.absence().is_some())
    }

    pub(crate) fn may_be_undefined(&self, ty: Ty) -> bool {
        self.may_be_absent(ty, Absence::Undefined)
    }

    pub(in crate::engine) fn may_be_absent(&self, ty: Ty, states: Absence) -> bool {
        self.alternatives(&ty).iter().any(|&member| {
            matches!(
                self.kind(member),
                TyKind::Dynamic
                    | TyKind::Open
                    | TyKind::Bottom
                    | TyKind::Caught(_)
                    | TyKind::BoxedReason
                    | TyKind::TypeVar(_)
                    | TyKind::WitCarrier(_)
            ) || member.absence_in(states).is_some()
        })
    }

    pub(crate) fn strip_nullish(&mut self, ty: Ty) -> (Ty, Option<Absence>) {
        self.partition_absences(ty, Absence::Both)
    }

    pub(crate) fn with_absences(&mut self, ty: Ty, states: impl Into<Option<Absence>>) -> Ty {
        fields::with_absences(self, ty, states.into())
    }

    pub(crate) fn exclude_absences(&mut self, ty: Ty, excluded: Absence) -> Ty {
        self.partition_absences(ty, excluded).0
    }

    fn partition_absences(&mut self, ty: Ty, excluded: Absence) -> (Ty, Option<Absence>) {
        let TyKind::Union(span) = self.kind(ty) else {
            return match ty.absence_in(excluded) {
                Some(state) => (Ty::NEVER, Some(state)),
                None => (ty, None),
            };
        };
        let mut removed = None;
        let mut kept = std::mem::take(&mut self.scratch);
        kept.clear();
        kept.extend(
            self.ty_slice(span)
                .iter()
                .copied()
                .filter(Ty::excluding(excluded, &mut removed)),
        );
        let result = if removed.is_some() {
            unions::intern(self, &kept)
        } else {
            ty
        };
        self.scratch = kept;
        (result, removed)
    }

    pub(crate) fn children(&self, kind: TyKind) -> impl Iterator<Item = Ty> {
        let (items, properties, last) = kind.components(self);
        let cases = match kind {
            TyKind::Variant(id) => self.variant_cases(id),
            _ => &[],
        };
        items
            .iter()
            .copied()
            .chain(properties.iter().map(|p| p.ty))
            .chain(cases.iter().filter_map(|(_, ty)| *ty))
            .chain(last)
    }

    pub(super) fn any_child(&self, ty: Ty, f: &mut impl FnMut(Ty) -> bool) -> bool {
        let kind = self.kind(ty);
        Self::stores_children(kind) && self.children(kind).any(f)
    }

    fn stores_children(kind: TyKind) -> bool {
        !matches!(
            kind,
            TyKind::Signature { .. } | TyKind::Variant(_) | TyKind::Caught(_)
        )
    }

    pub(super) fn may_store_promise(&self, ty: Ty) -> bool {
        self.entries[ty].may_store_promise
    }

    pub(crate) fn is_open(&self, ty: Ty) -> bool {
        self.entries[ty].open
    }

    fn any_with_cells(
        &self,
        ty: Ty,
        resolve: &mut impl FnMut(LocId) -> (LocId, Ty),
        visiting: &mut Vec<LocId>,
        seen: &mut BitSet,
        on_cell: &impl Fn(LocId, CellKind, Ty) -> Option<bool>,
        on_leaf: &impl Fn(TyKind) -> bool,
    ) -> bool {
        let kind = self.kind(ty);
        if on_leaf(kind) {
            return true;
        }
        let cell = match kind {
            TyKind::Cell { loc, kind: ck } => Some((loc, ck)),
            _ => self.tracked_array(ty).map(|loc| (loc, CellKind::Array)),
        };
        if let Some((loc, ck)) = cell {
            let (loc, elem) = resolve(loc);
            if let Some(res) = on_cell(loc, ck, elem) {
                return res;
            }
            if visiting.contains(&loc) {
                return on_leaf(TyKind::Open);
            }
            visiting.push(loc);
            let hit = self.any_with_cells(elem, resolve, visiting, seen, on_cell, on_leaf);
            visiting.pop();
            return hit;
        }
        if visiting.is_empty() && !seen.insert(ty.index()) {
            return false;
        }
        self.any_child(ty, &mut |c| {
            self.any_with_cells(c, resolve, visiting, seen, on_cell, on_leaf)
        })
    }

    pub(crate) fn is_json_encodable_union(&self, ty: Ty, locations: &IdxVec<LocId, Ty>) -> bool {
        let TyKind::Union(span) = self.kind(ty) else {
            return false;
        };
        self.ty_slice(span)
            .iter()
            .filter(|&&m| m.absence().is_none())
            .nth(1)
            .is_some()
            && !self.any_with_cells(
                ty,
                &mut |loc| (loc, locations[loc]),
                &mut Vec::new(),
                &mut BitSet::default(),
                &|_, kind, _| kind.is_promise().then_some(true),
                &|kind| {
                    use crate::engine::types::TyKind::*;
                    match kind {
                        Object { props, index } => {
                            self.object_slice(props).is_empty() && index.is_none()
                        }
                        Null | Void | Boolean | Number | Int32 | String | Dynamic | Literal(_) => {
                            false
                        }
                        Array(_) | Cell { .. } | Tuple(_) | Union(_) => false,
                        _ => true,
                    }
                },
            )
    }

    pub(crate) fn is_open_with(
        &self,
        ty: Ty,
        mut resolve: impl FnMut(LocId) -> (LocId, Ty),
    ) -> bool {
        self.any_with_cells(
            ty,
            &mut resolve,
            &mut Vec::new(),
            &mut BitSet::default(),
            &|_, kind, elem| (kind.is_promise() && elem == Ty::BOTTOM).then_some(false),
            &|k| matches!(k, TyKind::Bottom | TyKind::Open | TyKind::TypeVar(_)),
        )
    }

    pub(crate) fn is_promise_ty(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::Union(span) => self.ty_slice(span).iter().any(|&m| self.is_promise_ty(m)),
            kind => kind.is_promise(),
        }
    }

    pub(crate) fn contains_cell(
        &self,
        ty: Ty,
        target: LocId,
        mut resolve: impl FnMut(LocId) -> (LocId, Ty),
    ) -> bool {
        self.any_with_cells(
            ty,
            &mut resolve,
            &mut Vec::new(),
            &mut BitSet::default(),
            &|loc, _, _| (loc == target).then_some(true),
            &|_| false,
        )
    }

    pub(crate) fn intern_hir(&mut self, ctx: &Context, ty: &HirType, explicit: bool) -> Ty {
        match ty {
            HirType::Unknown if explicit => Ty::DYNAMIC,
            HirType::Any | HirType::Unknown => Ty::OPEN,
            HirType::Never => Ty::NEVER,
            HirType::Void => Ty::VOID,
            HirType::Null => Ty::NULL,
            HirType::Boolean => Ty::BOOLEAN,
            HirType::Number => Ty::NUMBER,
            HirType::Int32 => Ty::INT32,
            HirType::BigInt => Ty::BIGINT,
            HirType::String => Ty::STRING,
            HirType::Symbol => Ty::SYMBOL,
            HirType::TypeVar(name) => {
                self.intern_kind(TyKind::TypeVar(shapes::TypeName::new(ctx, name.clone())))
            }
            HirType::StringLiteral(value) => self.literal(ctx, value),
            HirType::Named(name) => {
                let id = shapes::TypeName::new(ctx, name.clone());
                self.wit_shapes
                    .get(&wit::WitKey::Local(id))
                    .copied()
                    .unwrap_or_else(|| self.intern_kind(TyKind::Named(id)))
            }
            HirType::Function(signature) => {
                let params: Vec<_> = signature
                    .params
                    .iter()
                    .map(|(name, ty, optional)| {
                        let ty = self.intern_hir(ctx, ty, explicit);
                        self.property(name, ty, *optional)
                    })
                    .collect();
                let params = self.intern_properties(&params);
                let result = self.intern_hir(ctx, &signature.return_type, explicit);
                self.intern_kind(TyKind::Signature {
                    params,
                    result,
                    is_async: signature.is_async,
                    is_generator: signature.is_generator,
                })
            }
            HirType::Array(i) => {
                let t = self.intern_hir(ctx, i, explicit);
                self.array(t)
            }
            HirType::Promise(i) => {
                let t = self.intern_hir(ctx, i, explicit);
                self.promise(t)
            }
            HirType::Tuple(v) => {
                let items: Vec<Ty> = v
                    .iter()
                    .map(|i| self.intern_hir(ctx, i, explicit))
                    .collect();
                self.tuple(&items)
            }
            HirType::Union(v) => {
                let items: Vec<Ty> = v
                    .iter()
                    .map(|m| self.intern_hir(ctx, m, explicit))
                    .collect();
                self.union(&items)
            }
            HirType::Generic { base, type_args } => {
                let base_id = shapes::TypeName::new(ctx, base.clone());
                let args: Vec<Ty> = type_args
                    .iter()
                    .map(|a| self.intern_hir(ctx, a, explicit))
                    .collect();
                self.generic(base_id, &args)
            }
            HirType::Object(obj) => {
                let keys: Vec<&String> = match &obj.property_order {
                    Some(order) => order.iter().collect(),
                    None => {
                        let mut k: Vec<&String> = obj.properties.keys().collect();
                        k.sort_unstable();
                        k
                    }
                };
                let props: Vec<ObjectProp> = keys
                    .into_iter()
                    .filter_map(|name| {
                        let info = obj.properties.get(name)?;
                        Some(ObjectProp {
                            name: self.intern_name(name),
                            ty: self.intern_hir(ctx, &info.ty, explicit),
                            optional: info.optional,
                            readonly: info.readonly,
                        })
                    })
                    .collect();
                let index = obj
                    .index_signature
                    .as_deref()
                    .map(|i| self.intern_hir(ctx, i, explicit));
                self.object(&props, index)
            }
        }
    }

    pub(crate) fn substitute(&mut self, ty: Ty, bindings: &[(shapes::TypeName, Ty)]) -> Ty {
        if bindings.is_empty() {
            return ty;
        }
        self.substitute_with(ty, |_, name| {
            bindings.iter().find(|(p, _)| *p == name).map(|&(_, ty)| ty)
        })
    }
    pub(super) fn substitute_with(
        &mut self,
        ty: Ty,
        binding: impl Fn(&Self, shapes::TypeName) -> Option<Ty>,
    ) -> Ty {
        self.rewrite(ty, &mut |types, ty| match types.kind(ty) {
            TyKind::TypeVar(name) | TyKind::Named(name) => binding(types, name),
            _ => None,
        })
    }

    pub(super) fn rewrite(
        &mut self,
        ty: Ty,
        replace: &mut impl FnMut(&mut TypeTable, Ty) -> Option<Ty>,
    ) -> Ty {
        // A tuple can have a list layout as well as layouts in its slots.
        let tuple = self.tuple_layout(ty).is_some();
        if !tuple && let Some(bound) = replace(self, ty) {
            return bound;
        }
        let result = self.map_children(ty, |table, child| table.rewrite(child, replace));
        if tuple {
            replace(self, result).unwrap_or(result)
        } else {
            result
        }
    }

    fn any_descendant(
        &self,
        ty: Ty,
        visited: &mut BitSet,
        predicate: &impl Fn(Ty) -> bool,
    ) -> bool {
        visited.insert(ty.index())
            && (predicate(ty)
                || self.any_child(ty, &mut |child| {
                    self.any_descendant(child, visited, predicate)
                }))
    }

    pub(crate) fn contains_ty(&self, haystack: Ty, needle: Ty) -> bool {
        self.any_descendant(haystack, &mut BitSet::default(), &|ty| ty == needle)
    }
}

pub(crate) fn func_tag(ident: FuncIdentity) -> String {
    match ident.capture_owner {
        CaptureOwner::None => format!("fn_{}", ident.template.index()),
        CaptureOwner::Instance(owner) => format!("fn_{}_{}", ident.template.index(), owner.index()),
        CaptureOwner::Template(owner, None) => {
            format!("fn_{}_t{}", ident.template.index(), owner.index())
        }
        CaptureOwner::Template(owner, Some(receiver)) => {
            let (kind, id) = match receiver {
                Receiver::Class(id) => ("c", id.index()),
                Receiver::Object(ty) => ("o", ty.index()),
            };
            format!(
                "fn_{}_t{}_{kind}{id}",
                ident.template.index(),
                owner.index()
            )
        }
    }
}

#[test]
fn scalar_bounds_preserve_bits_and_context() {
    let ctx = Context::new();
    let world = crate::wit::WorldTypes::default();
    let declarations =
        shapes::Declarations::new(&ctx, &[], &[], &[], &[], &world, &Default::default()).unwrap();
    let mut types = TypeTable::new();
    let yes = types.boolean_literal(true);
    let no = types.boolean_literal(false);
    assert_eq!(
        types.normalize_for_storage(&ctx, &declarations, yes),
        Ty::BOOLEAN,
        "unwidened boolean literal"
    );
    assert_eq!(
        types.join(yes, no),
        Ty::BOOLEAN,
        "lost the false alternative"
    );
    assert_eq!(types.union(&[no, yes, no]), Ty::BOOLEAN);
    assert!(!types.accepts(Ty::BOOLEAN, yes));
    assert!(types.accepts_result(&ctx, &declarations, Ty::BOOLEAN, yes, |_| None));
    assert!(!types.covers_alternatives(yes, no));
    let one = types.number_literal(1.0);
    for (n, bound) in [
        (2., Ty::INT32),
        (0., Ty::INT32),
        (-0., Ty::NUMBER),
        (0.5, Ty::NUMBER),
        (f64::from(i32::MIN), Ty::INT32),
        (f64::from(i32::MIN) - 1., Ty::NUMBER),
        (f64::from(i32::MAX), Ty::INT32),
        (f64::from(i32::MAX) + 1., Ty::NUMBER),
        (f64::NAN, Ty::NUMBER),
        (f64::INFINITY, Ty::NUMBER),
    ] {
        let value = types.number_literal(n);
        assert_eq!(types.join(value, value), value);
        assert_eq!(types.join(one, value), bound, "{n:?}");
        assert_eq!(types.join_bounded(value, one), (bound, false));
        assert_eq!(types.union(&[value, one, Ty::NEVER, value]), bound);
        assert_eq!(types.join(Ty::INT32, value), bound);
        let fits = bound == Ty::INT32;
        assert_eq!(types.covers_alternatives(Ty::INT32, value), fits);
        assert!(!types.accepts(bound, value));
        let mut accepts = |ty| types.accepts_result(&ctx, &declarations, ty, value, |_| None);
        assert_eq!(accepts(Ty::INT32), fits);
        assert!(accepts(Ty::NUMBER));
    }
    assert!(types.covers_alternatives(Ty::NUMBER, Ty::INT32));
    let nested = types.union(&[one, Ty::NULL]);
    let nullable = types.union(&[Ty::INT32, Ty::NULL]);
    assert_eq!(types.join(nested, Ty::INT32), nullable);
    assert_eq!(types.join(nested, Ty::DYNAMIC), Ty::DYNAMIC);
    assert_eq!(types.join(Ty::DYNAMIC, Ty::OPEN), Ty::OPEN);
    let child = types.tuple(&[Ty::NULL, Ty::NULL]);
    let parent = types.tuple(&[child, child]);
    assert_eq!(types.join_bounded(child, parent), (Ty::OPEN, true));
    assert_ne!(types.join_bounded(parent, child).0, Ty::OPEN);
}
