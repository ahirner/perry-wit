//! Interned solver types, canonical unions, and monotone joins.
mod functions;
mod idx;
mod literals;
mod rewrite;
pub(super) use rewrite::{ChildPairs, Slot, TypeContext, try_map_slots};
mod wit;
use super::BitSet;
pub(crate) use crate::source::ClassId;
use crate::{Absence, shapes};
pub(crate) use idx::*;
use perry_hir::types::Type as HirType;
use pliron::context::Context;
use std::collections::HashMap;
pub(crate) use wit::WitView;

const MAX_TYPE_DEPTH: u8 = 16;

#[derive(Clone, Copy)]
struct TypeInfo {
    kind: TyKind,
    open: bool,
    has_type_parameter: bool,
    may_store_promise: bool,
    layout: Option<LocId>,
    depth: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TypeKey {
    Kind(TyKind),
    Layout(TyKind, LocId),
    // The element of a growable cell is inferred from writes. A typed
    // input with the same current element checks writes against its seed.
    InferredArray(Ty),
    IteratorView(shapes::TypeName, Ty),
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

fn insert_type(types: &mut Vec<Ty>, ty: Ty) {
    if let Err(index) = types.binary_search(&ty) {
        types.insert(index, ty);
    }
}

impl TypeTable {
    pub(crate) fn new() -> Self {
        let mut table = Self {
            kind_index: HashMap::with_capacity(64),
            ..Self::default()
        };
        for kind in [
            TyKind::Bottom,
            TyKind::Open,
            TyKind::Dynamic,
            TyKind::Never,
            TyKind::Void,
            TyKind::Null,
            TyKind::Boolean,
            TyKind::Number,
            TyKind::Int32,
            TyKind::BigInt,
            TyKind::String,
            TyKind::Symbol,
            TyKind::Timer,
            TyKind::BoxedReason,
            TyKind::Array(Ty::DYNAMIC),
        ] {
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
            TypeKey::IteratorView(name, _) => (TyKind::Named(name), None),
            TypeKey::InferredArray(element) => (TyKind::Array(element), None),
        };
        let mut open = matches!(kind, TyKind::Bottom | TyKind::Open | TyKind::TypeVar(_));
        let mut may_store_promise = matches!(
            kind,
            TyKind::Promise(..) | TyKind::Named(_) | TyKind::Generic { .. }
        );
        let mut depth: u8 = 0;
        let mut has_type_parameter = matches!(kind, TyKind::TypeVar(_));
        for child in self.children(kind) {
            let meta = self.entries[child];
            has_type_parameter |= meta.has_type_parameter;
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
    pub(crate) fn ty_slice(&self, span: TypeListId) -> &[Ty] {
        &self.members[span]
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
    pub(in crate::engine) fn matching_field(
        &self,
        props: PropertiesId,
        position: usize,
        matches: impl Fn(NameId) -> bool,
    ) -> Option<&ObjectProp> {
        let index = self.matching_field_index(props, position, matches)?;
        self.object_slice(props).get(index)
    }

    pub(in crate::engine) fn matching_field_index(
        &self,
        props: PropertiesId,
        position: usize,
        matches: impl Fn(NameId) -> bool,
    ) -> Option<usize> {
        let fields = self.object_slice(props);
        if fields
            .get(position)
            .is_some_and(|field| matches(field.name))
        {
            Some(position)
        } else {
            fields.iter().position(|field| matches(field.name))
        }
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

    pub(super) fn view_properties(&self, ty: Ty) -> Option<LocId> {
        self.entries[ty]
            .layout
            .filter(|_| matches!(self.kind(ty), TyKind::Named(_)))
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
        self.list_layout(ty).is_some()
            || self.view_properties(ty).is_some()
            || self.any_child(ty, &mut |child| self.has_layout(child))
    }

    pub(crate) fn has_tracked_array(&self, ty: Ty) -> bool {
        self.array_location(ty).is_some() && self.view_properties(ty).is_none()
            || self.any_child(ty, &mut |child| self.has_tracked_array(child))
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

    pub(super) fn list_layout(&self, ty: Ty) -> Option<LocId> {
        self.array_storage_loc(ty).or_else(|| self.tuple_layout(ty))
    }

    pub(super) fn array_location(&self, ty: Ty) -> Option<LocId> {
        match self.kind(ty) {
            TyKind::Cell {
                loc,
                kind: CellKind::Array,
            } => Some(loc),
            _ => self.entries[ty].layout,
        }
    }

    pub(super) fn array_at(&mut self, ty: Ty, loc: LocId) -> Ty {
        match self.kind(ty) {
            kind @ (TyKind::Named(_) | TyKind::Tuple(_)) => self.intern(TypeKey::Layout(kind, loc)),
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
            if types.view_properties(item).is_some() || types.tuple_layout(item).is_some() {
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
    pub(super) fn inferred_array_key(&mut self, element: Ty) -> Ty {
        self.intern(TypeKey::InferredArray(element))
    }

    pub(super) fn iterator_view_key(&mut self, name: shapes::TypeName, properties: Ty) -> Ty {
        self.intern(TypeKey::IteratorView(name, properties))
    }
    pub(crate) fn cell(&mut self, loc: LocId, kind: CellKind) -> Ty {
        self.intern_kind(TyKind::Cell { loc, kind })
    }
    pub(crate) fn promise(&mut self, inner: Ty) -> Ty {
        self.promise_rejecting(inner, Ty::BOXED_REASON)
    }
    pub(in crate::engine) fn promise_rejecting(&mut self, inner: Ty, reason: Ty) -> Ty {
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

    fn finish_union(&mut self, mut flat: Vec<Ty>) -> Ty {
        let result = if flat.contains(&Ty::OPEN) {
            Ty::OPEN
        } else if flat.contains(&Ty::DYNAMIC)
            || flat.iter().any(|&item| self.kind(item).is_promise())
                && (flat.iter().any(|&item| {
                    item != Ty::VOID && item != Ty::NULL && !self.kind(item).is_promise()
                }) || flat
                    .iter()
                    .filter(|&&item| matches!(self.kind(item), TyKind::Promise(..)))
                    .nth(1)
                    .is_some())
        {
            Ty::DYNAMIC
        } else {
            for wide in [Ty::NUMBER, Ty::BOOLEAN] {
                if flat
                    .iter()
                    .filter(|&&ty| self.widened(ty) == wide)
                    .nth(1)
                    .is_some()
                {
                    flat.retain(|&t| self.widened(t) != wide);
                    insert_type(&mut flat, wide);
                }
            }
            let mut regex: Option<perry_mir::RegexShape> = None;
            flat.retain(|&ty| {
                if let TyKind::Regex(shape) = self.kind(ty) {
                    regex = Some(regex.map_or(shape, |prior| prior.join(shape)));
                    false
                } else {
                    true
                }
            });
            if let Some(shape) = regex {
                insert_type(&mut flat, self.regex(shape));
            }
            self.intern_sorted_union(&flat)
        };
        self.scratch = flat;
        result
    }

    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        self.flatten(&mut flat, members);
        self.finish_union(flat)
    }

    pub(crate) fn union_span(&mut self, span: TypeListId) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        self.flatten(&mut flat, self.ty_slice(span));
        self.finish_union(flat)
    }

    fn flatten(&self, out: &mut Vec<Ty>, members: &[Ty]) {
        out.clear();
        for ty in members {
            for &member in self.alternatives(ty) {
                if !matches!(member, Ty::BOTTOM | Ty::NEVER) {
                    insert_type(out, member);
                }
            }
        }
    }

    fn intern_sorted_union(&mut self, sorted: &[Ty]) -> Ty {
        match sorted {
            [] => Ty::NEVER,
            [single] => *single,
            slice => {
                let span = self.members.intern(slice);
                self.intern_kind(TyKind::Union(span))
            }
        }
    }

    pub(crate) fn join(&mut self, a: Ty, b: Ty) -> Ty {
        if a == b || b == Ty::BOTTOM {
            a
        } else if a == Ty::BOTTOM {
            b
        } else if b == Ty::NEVER {
            a
        } else if a == Ty::NEVER {
            b
        } else if a == Ty::OPEN || b == Ty::OPEN {
            Ty::OPEN
        } else if a == Ty::DYNAMIC || b == Ty::DYNAMIC {
            Ty::DYNAMIC
        } else if matches!(self.kind(a), TyKind::Union(_))
            || matches!(self.kind(b), TyKind::Union(_))
        {
            // Absence does not change how two versions of one record pair.
            let (left, la) = self.strip_nullish(a);
            let (right, ra) = self.strip_nullish(b);
            if self.closed_record(left).is_some() && self.closed_record(right).is_some() {
                let joined = self.join(left, right);
                return self.with_absences(joined, Absence::join_optional(la, ra));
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
            self.finish_union(members)
        } else if self.kind(a) == self.kind(b)
            && (self.view_properties(a).is_some() || self.view_properties(b).is_some())
        {
            self.intern_kind(self.kind(a))
        } else if let (Some(left), Some(right)) = (self.caught_reason(a), self.caught_reason(b)) {
            let reason = self.join_reasons(left, right);
            self.caught_value(reason)
        } else if let (TyKind::Promise(value, left), TyKind::Promise(other, right)) =
            (self.kind(a), self.kind(b))
            && self.same_shape(value, other, false)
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
        } else if let Some(pairs) = self.paired_records(a, b, true) {
            pairs.map_left(self, a, None, |types, left, right, _| {
                types.join(left, right)
            })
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

    pub(super) fn field_storage(&mut self, initial: Ty, stored: Ty) -> Ty {
        if stored == Ty::BOTTOM || initial == stored {
            initial
        } else if self.may_reference(initial) {
            // Nested references have their own layout constraints. A deletion
            // changes the presence of the containing slot.
            let (_, absence) = self.strip_nullish(stored);
            self.with_absences(initial, absence)
        } else if self.accepts(initial, stored) {
            initial
        } else if self.may_reference(stored) {
            Ty::DYNAMIC
        } else {
            self.join(initial, stored)
        }
    }

    pub(super) fn may_reference(&self, ty: Ty) -> bool {
        self.alternatives(&ty).iter().any(|&item| {
            let kind = self.kind(item);
            kind.scalar().is_none()
                && !matches!(
                    kind,
                    TyKind::Void | TyKind::Null | TyKind::Never | TyKind::Symbol
                )
        })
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
                .any(|t| matches!(*t, Ty::NULL | Ty::VOID)))
        {
            let present = |ty: Ty| !matches!(ty, Ty::NULL | Ty::VOID);
            let mut left = self
                .alternatives(&a)
                .iter()
                .copied()
                .filter(|&t| present(t));
            let mut right = self
                .alternatives(&b)
                .iter()
                .copied()
                .filter(|&t| present(t));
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
            (TyKind::Promise(l, _), TyKind::Promise(r, _)) => return self.same_shape(l, r, false),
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
        self.paired_records(a, b, widen_fields).is_some()
    }

    fn paired_records(&self, a: Ty, b: Ty, widen_fields: bool) -> Option<ChildPairs> {
        let (left, right) = (self.closed_record(a)?, self.closed_record(b)?);
        if self.object_slice(left).len() != self.object_slice(right).len() {
            return None;
        }
        let mut fields = ChildPairs::fields(left, right);
        while let Some((l, right)) = fields.next_left(self) {
            let r = right?;
            if l.optional != r.optional || l.readonly != r.readonly {
                return None;
            }
            if self.same_shape(l.ty, r.ty, widen_fields) {
                continue;
            }
            if !widen_fields
                || self.may_reference(l.ty)
                || self.may_reference(r.ty)
                || !(self.alternatives(&l.ty).contains(&r.ty)
                    || self.alternatives(&r.ty).contains(&l.ty))
            {
                return None;
            }
        }
        ChildPairs::new(self.kind(a), self.kind(b))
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
        self.bounded(old, value, Self::join)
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
        self.bounded(boxed(old), boxed(value), |types, old, value| {
            types.union(&[old, value])
        })
        .0
    }

    fn bounded(&mut self, old: Ty, value: Ty, combine: fn(&mut Self, Ty, Ty) -> Ty) -> (Ty, bool) {
        if old == value || value == Ty::BOTTOM || (value == Ty::NEVER && old != Ty::BOTTOM) {
            return (old, false);
        }
        let self_nested = self.alternatives(&old).iter().any(|&member| {
            Self::is_composite(self.kind(member)) && self.contains_nested_ty(value, member)
        });
        if self_nested {
            return (Ty::OPEN, true);
        }
        let joined = combine(self, old, value);
        if joined != value && self.entries[joined].depth > MAX_TYPE_DEPTH {
            (Ty::OPEN, false)
        } else {
            (joined, false)
        }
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
        match self.kind(ty) {
            TyKind::BooleanLiteral(_) => Ty::BOOLEAN,
            TyKind::Int32 | TyKind::NumberLiteral(_) => Ty::NUMBER,
            TyKind::Literal(_) => Ty::STRING,
            _ if self
                .integer_domain(ctx, decls, ty)
                .is_some_and(|domain| domain.bits() < 64) =>
            {
                Ty::NUMBER
            }
            _ => ty,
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
        let res = self.intern_sorted_union(&flat);
        self.scratch = flat;
        res
    }

    pub(crate) fn only_absences(&self, ty: Ty) -> Option<Absence> {
        match self.kind(ty) {
            TyKind::Void => Some(Absence::Undefined),
            TyKind::Null => Some(Absence::Null),
            TyKind::Union(span)
                if self
                    .ty_slice(span)
                    .iter()
                    .all(|&m| matches!(m, Ty::NULL | Ty::VOID)) =>
            {
                Some(Absence::Both)
            }
            _ => None,
        }
    }

    pub(crate) fn is_nullish_only(&self, ty: Ty) -> bool {
        self.only_absences(ty).is_some()
    }

    pub(crate) fn may_be_undefined(&self, ty: Ty) -> bool {
        matches!(ty, Ty::DYNAMIC | Ty::OPEN | Ty::BOTTOM)
            || self.alternatives(&ty).contains(&Ty::VOID)
    }

    pub(crate) fn strip_nullish(&mut self, ty: Ty) -> (Ty, Option<Absence>) {
        match self.kind(ty) {
            TyKind::Null => (Ty::VOID, Some(Absence::Null)),
            TyKind::Void => (Ty::VOID, Some(Absence::Undefined)),
            TyKind::Union(span) => {
                let members = self.ty_slice(span);
                let null = members.contains(&Ty::NULL).then_some(Absence::Null);
                let undefined = members.contains(&Ty::VOID).then_some(Absence::Undefined);
                let inner = match self.exclude_absences(ty, Absence::Both) {
                    Ty::NEVER => Ty::VOID,
                    inner => inner,
                };
                (inner, Absence::join_optional(null, undefined))
            }
            _ => (ty, None),
        }
    }

    pub(crate) fn with_absences(&mut self, ty: Ty, states: impl Into<Option<Absence>>) -> Ty {
        match states.into() {
            None => ty,
            _ if ty == Ty::BOTTOM => ty,
            Some(Absence::Undefined) => self.union(&[ty, Ty::VOID]),
            Some(Absence::Null) => self.union(&[ty, Ty::NULL]),
            Some(Absence::Both) => self.union(&[ty, Ty::VOID, Ty::NULL]),
        }
    }

    pub(crate) fn exclude_absences(&mut self, ty: Ty, excluded: Absence) -> Ty {
        let TyKind::Union(span) = self.kind(ty) else {
            return match ty {
                Ty::NULL if excluded.admits_null() => Ty::NEVER,
                Ty::VOID if excluded.admits_undefined() => Ty::NEVER,
                _ => ty,
            };
        };
        let mut kept = std::mem::take(&mut self.scratch);
        kept.clear();
        for &m in self.ty_slice(span) {
            if !((m == Ty::NULL && excluded.admits_null())
                || (m == Ty::VOID && excluded.admits_undefined()))
            {
                kept.push(m);
            }
        }
        let res = self.intern_sorted_union(&kept);
        self.scratch = kept;
        res
    }

    pub(crate) fn children(&self, kind: TyKind) -> impl Iterator<Item = Ty> {
        let (items, properties, last) = match kind {
            TyKind::Array(inner) | TyKind::Caught(inner) | TyKind::Promise(inner, _) => {
                (&[][..], &[][..], Some(inner))
            }
            TyKind::Tuple(s) | TyKind::Union(s) | TyKind::Generic { args: s, .. } => {
                (self.ty_slice(s), &[][..], None)
            }
            TyKind::Signature { params, result, .. } => {
                (&[][..], self.object_slice(params), Some(result))
            }
            TyKind::Object { props, index } => (&[][..], self.object_slice(props), index),
            _ => (&[][..], &[][..], None),
        };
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
        !matches!(
            kind,
            TyKind::Signature { .. } | TyKind::Variant(_) | TyKind::Caught(_)
        ) && self.children(kind).any(f)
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

    pub(crate) fn is_json_encodable_union(
        &self,
        ty: Ty,
        locations: &IdxVec<LocId, Ty>,
        dict_reads: &BitSet,
    ) -> bool {
        let TyKind::Union(span) = self.kind(ty) else {
            return false;
        };
        self.ty_slice(span)
            .iter()
            .filter(|&&m| !matches!(m, Ty::NULL | Ty::VOID))
            .nth(1)
            .is_some()
            && !self.any_with_cells(
                ty,
                &mut |loc| (loc, locations[loc]),
                &mut Vec::new(),
                &mut BitSet::default(),
                &|loc, kind, elem| match kind {
                    CellKind::Promise => Some(true),
                    CellKind::Dict => (!self
                        .is_valid_dict_value(elem, dict_reads.contains(loc.index())))
                    .then_some(true),
                    _ => None,
                },
                &|kind| {
                    use TyKind::*;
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
        dict_reads: &BitSet,
    ) -> bool {
        self.any_with_cells(
            ty,
            &mut resolve,
            &mut Vec::new(),
            &mut BitSet::default(),
            &|loc, ck, elem| match ck {
                CellKind::Dict => {
                    Some(!self.is_valid_dict_value(elem, dict_reads.contains(loc.index())))
                }
                CellKind::Promise => (elem == Ty::BOTTOM).then_some(false),
                _ => None,
            },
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

    pub(crate) fn is_valid_dict_value(&self, elem: Ty, dict_read: bool) -> bool {
        let primitive = matches!(
            elem,
            Ty::NUMBER | Ty::INT32 | Ty::STRING | Ty::BOOLEAN | Ty::BIGINT
        );
        elem != Ty::BOTTOM
            && !self.is_open(elem)
            && elem != Ty::DYNAMIC
            && !matches!(self.kind(elem), TyKind::Union(_))
            && (!dict_read || primitive)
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

    fn contains_nested_ty(&self, haystack: Ty, needle: Ty) -> bool {
        let mut visited = BitSet::default();
        self.alternatives(&haystack).iter().any(|&member| {
            Self::is_composite(self.kind(member))
                && self.any_child(member, &mut |child| {
                    self.any_descendant(child, &mut visited, &|ty| ty == needle)
                })
        })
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
