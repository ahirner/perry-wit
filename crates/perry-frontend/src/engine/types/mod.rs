//! Interned solver types, canonical unions, and monotone joins.
mod functions;
mod idx;
mod literals;
mod rewrite;
pub(super) use rewrite::TypeContext;
mod wit;
use super::BitSet;
pub(crate) use crate::source::ClassId;
use crate::{Absence, shapes};
pub(crate) use idx::*;
use perry_hir::types::Type as HirType;
use pliron::{builtin::types::IntegerType, context::Context, r#type::TypedHandle};
use std::collections::HashMap;
pub(crate) use wit::WitView;

const MAX_TYPE_DEPTH: u8 = 16;

#[derive(Clone, Copy, Default)]
struct TyMeta {
    open: bool,
    has_type_parameter: bool,
    may_store_promise: bool,
    view_properties: Option<LocId>,
    array_storage: Option<LocId>,
    depth: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TypeKey {
    Kind(TyKind),
    View(shapes::TypeName, LocId),
    ViewParameter(shapes::TypeName, Ty, usize),
    TrackedArray(Ty, LocId),
    /// The ordinal distinguishes aliases in a specialization key. Only the element and declared
    /// status determine the layout and widening behavior.
    ArrayParameter {
        element: Ty,
        ordinal: usize,
        declared: bool,
    },
}

#[derive(Default)]
pub(crate) struct TypeTable {
    kinds: IdxVec<Ty, TyKind>,
    meta: IdxVec<Ty, TyMeta>,
    kind_index: HashMap<TypeKey, Ty>,
    members: indexmap::IndexSet<Box<[Ty]>>,
    properties: indexmap::IndexSet<Box<[ObjectProp]>>,
    record_layouts: IdxVec<PropertiesId, Option<PropertiesId>>,
    unions: Vec<Ty>,
    cases: indexmap::IndexSet<Box<[VariantCase]>>,
    names: indexmap::IndexSet<Box<str>>,
    scratch: Vec<Ty>,
    pub(crate) applications: HashMap<shapes::generics::InstanceKey, shapes::generics::Application>,
    wit_shapes: HashMap<(wit_parser::Type, WitView), Ty>,
}

impl TypeTable {
    pub(crate) fn new() -> Self {
        let mut table = Self {
            kind_index: HashMap::with_capacity(64),
            names: indexmap::IndexSet::with_capacity(32),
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
        ] {
            table.intern_kind(kind);
        }
        table
    }

    fn push_kind(&mut self, kind: TyKind) -> Ty {
        let mut open = matches!(kind, TyKind::Bottom | TyKind::Open | TyKind::TypeVar(_));
        let mut may_store_promise = matches!(
            kind,
            TyKind::Promise(..) | TyKind::Named(_) | TyKind::Generic { .. }
        );
        let mut depth: u8 = 0;
        let mut has_type_parameter = matches!(kind, TyKind::TypeVar(_));
        for child in self.children(kind) {
            let meta = self.meta[child];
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
        let ty = self.kinds.push(kind);
        if matches!(kind, TyKind::Union(_)) && !has_type_parameter {
            self.unions.push(ty);
        }
        let meta_ty = self.meta.push(TyMeta {
            open,
            has_type_parameter,
            depth,
            may_store_promise,
            view_properties: None,
            array_storage: None,
        });
        debug_assert_eq!(ty, meta_ty);
        ty
    }

    pub(crate) fn ids(&self) -> impl Iterator<Item = Ty> + use<> {
        self.kinds.ids()
    }

    pub(crate) fn kind(&self, ty: Ty) -> TyKind {
        self.kinds[ty]
    }
    pub(crate) fn ty_slice(&self, span: TypeListId) -> &[Ty] {
        span.get(&self.members)
    }
    pub(crate) fn tuple_slice(&self, ty: Ty) -> &[Ty] {
        match self.kind(ty) {
            TyKind::Tuple(span) => self.ty_slice(span),
            _ => &[],
        }
    }
    pub(crate) fn variant_cases(&self, id: CasesId) -> &[VariantCase] {
        id.get(&self.cases)
    }
    pub(crate) fn object_slice(&self, id: PropertiesId) -> &[ObjectProp] {
        id.get(&self.properties)
    }

    pub(crate) fn union_layout(&self, id: PropertiesId) -> Option<PropertiesId> {
        self.record_layouts.get(id).copied().flatten()
    }

    pub(crate) fn set_union_layout(&mut self, id: PropertiesId, layout: PropertiesId) {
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
        self.matching_field_index(props, position, matches)
            .map(|index| &self.object_slice(props)[index])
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
        id.get(&self.names)
    }

    pub(crate) fn intern_name(&mut self, name: &str) -> NameId {
        NameId::intern(&mut self.names, name)
    }

    fn intern_kind(&mut self, kind: TyKind) -> Ty {
        self.intern(TypeKey::Kind(kind))
    }

    fn intern(&mut self, key: TypeKey) -> Ty {
        if let Some(&ty) = self.kind_index.get(&key) {
            return ty;
        }
        let ty = self.push_kind(match key {
            TypeKey::Kind(kind) => kind,
            TypeKey::View(name, _) | TypeKey::ViewParameter(name, ..) => TyKind::Named(name),
            TypeKey::TrackedArray(element, _) | TypeKey::ArrayParameter { element, .. } => {
                TyKind::Array(element)
            }
        });
        match key {
            TypeKey::View(_, properties) => self.meta[ty].view_properties = Some(properties),
            TypeKey::TrackedArray(_, storage) => self.meta[ty].array_storage = Some(storage),
            _ => {}
        }
        self.kind_index.insert(key, ty);
        ty
    }
    pub(super) fn view_properties(&self, ty: Ty) -> Option<LocId> {
        self.meta[ty].view_properties
    }

    pub(crate) fn tracked_array(&self, ty: Ty) -> Option<LocId> {
        self.meta[ty].array_storage
    }

    pub(crate) fn has_tracked_array(&self, ty: Ty) -> bool {
        self.tracked_array(ty).is_some()
            || self.any_child(ty, &mut |child| self.has_tracked_array(child))
    }

    pub(super) fn tracked_array_ty(&mut self, element: Ty, loc: LocId) -> Ty {
        self.intern(TypeKey::TrackedArray(element, loc))
    }

    pub(super) fn array_storage_loc(&self, ty: Ty) -> Option<LocId> {
        match self.kind(ty) {
            TyKind::Cell { loc, kind } if kind.is_array() => Some(loc),
            _ => self.tracked_array(ty),
        }
    }

    pub(super) fn array_location(&self, ty: Ty) -> Option<LocId> {
        match self.kind(ty) {
            TyKind::Cell {
                loc,
                kind: CellKind::Array,
            } => Some(loc),
            _ => self.tracked_array(ty).or_else(|| self.view_properties(ty)),
        }
    }

    pub(super) fn array_at(&mut self, ty: Ty, loc: LocId) -> Ty {
        match self.kind(ty) {
            TyKind::Named(name) => self.intern(TypeKey::View(name, loc)),
            TyKind::Array(element) if self.tracked_array(ty).is_some() => {
                self.tracked_array_ty(element, loc)
            }
            _ => self.cell(loc, CellKind::Array),
        }
    }

    pub(super) fn array_at_state(&mut self, ty: Ty, state: Ty, loc: LocId) -> Ty {
        match self.kind(ty) {
            TyKind::Named(name) => self.intern(TypeKey::View(name, loc)),
            TyKind::Array(_) if self.tracked_array(ty).is_some() => {
                self.tracked_array_ty(state, loc)
            }
            _ => self.cell(loc, CellKind::Array),
        }
    }

    pub(super) fn representation(&mut self, ty: Ty) -> Ty {
        self.rewrite(ty, &mut |types, item| {
            if types.view_properties(item).is_some() {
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
    pub(super) fn array_parameter(
        &mut self,
        ty: Ty,
        state: Ty,
        ordinal: usize,
        declared: bool,
    ) -> Ty {
        match self.kind(ty) {
            TyKind::Named(name) => self.intern(TypeKey::ViewParameter(name, state, ordinal)),
            _ => self.intern(TypeKey::ArrayParameter {
                element: state,
                ordinal,
                declared,
            }),
        }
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
        TypeListId::intern(&mut self.members, items)
    }

    pub(crate) fn tuple(&mut self, items: &[Ty]) -> Ty {
        let span = self.type_list(items);
        self.intern_kind(TyKind::Tuple(span))
    }
    pub(crate) fn generic(&mut self, base: shapes::TypeName, args: &[Ty]) -> Ty {
        let args = self.type_list(args);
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
        PropertiesId::intern(&mut self.properties, props)
    }

    pub(crate) fn object(&mut self, props: &[ObjectProp], index: Option<Ty>) -> Ty {
        let props = self.intern_properties(props);
        self.intern_kind(TyKind::Object { props, index })
    }

    fn finish_union(&mut self, flat: &mut Vec<Ty>) -> Ty {
        if flat.contains(&Ty::OPEN) {
            Ty::OPEN
        } else if flat.contains(&Ty::DYNAMIC) {
            Ty::DYNAMIC
        } else {
            for wide in [Ty::NUMBER, Ty::BOOLEAN] {
                let mut members = flat.iter().copied().filter(|&t| self.widened(t) == wide);
                if let Some(first) = members.next()
                    && members.any(|t| t != first)
                {
                    flat.retain(|&t| self.widened(t) != wide);
                    flat.push(wide);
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
                flat.push(self.regex(shape));
            }
            flat.sort_unstable();
            flat.dedup();
            self.intern_sorted_union(flat)
        }
    }

    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        flat.clear();
        for &m in members {
            self.push_union_member(&mut flat, m);
        }
        let res = self.finish_union(&mut flat);
        self.scratch = flat;
        res
    }

    pub(crate) fn union_span(&mut self, span: TypeListId) -> Ty {
        let mut flat = std::mem::take(&mut self.scratch);
        flat.clear();
        for &ty in self.ty_slice(span) {
            self.push_union_member(&mut flat, ty);
        }
        let res = self.finish_union(&mut flat);
        self.scratch = flat;
        res
    }

    fn push_union_member(&self, out: &mut Vec<Ty>, ty: Ty) {
        if ty == Ty::BOTTOM || ty == Ty::NEVER {
            return;
        }
        if let TyKind::Union(span) = self.kind(ty) {
            out.extend_from_slice(self.ty_slice(span));
        } else {
            out.push(ty);
        }
    }

    fn intern_sorted_union(&mut self, sorted: &[Ty]) -> Ty {
        match sorted {
            [] => Ty::NEVER,
            [single] => *single,
            slice => {
                let span = TypeListId::intern(&mut self.members, slice);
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
            let mut members = std::mem::take(&mut self.scratch);
            members.clear();
            members.extend_from_slice(self.alternatives(&a));
            for index in 0..self.alternatives(&b).len() {
                let other = self.alternatives(&b)[index];
                if let Some(member) = members
                    .iter_mut()
                    .find(|ty| self.same_shape(**ty, other, false))
                {
                    *member = self.join(*member, other);
                } else {
                    members.push(other);
                }
            }
            let joined = self.finish_union(&mut members);
            self.scratch = members;
            joined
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
        } else if let (Some(left), Some(right)) = (self.closed_record(a), self.closed_record(b))
            && self.same_shape(a, b, true)
        {
            let mut props = self.object_slice(left).to_vec();
            for (index, field) in props.iter_mut().enumerate() {
                let other = self.object_slice(right)[index].ty;
                let (left_ty, left_abs) = self.strip_nullish(field.ty);
                let (right_ty, right_abs) = self.strip_nullish(other);
                field.ty = if (left_abs.is_some() || right_abs.is_some())
                    && self.closed_record(left_ty).is_some()
                    && self.closed_record(right_ty).is_some()
                {
                    let joined = self.join(left_ty, right_ty);
                    self.with_absences(joined, Absence::join_optional(left_abs, right_abs))
                } else {
                    self.join(field.ty, other)
                };
            }
            self.object(&props, None)
        } else if let (TyKind::Tuple(left), TyKind::Tuple(right)) = (self.kind(a), self.kind(b))
            && self.joinable_tuples(left, right)
        {
            let len = self.ty_slice(left).len();
            let mut joined = Vec::with_capacity(len);
            for index in 0..len {
                let l = self.ty_slice(left)[index];
                let r = self.ty_slice(right)[index];
                joined.push(self.join(l, r));
            }
            self.tuple(&joined)
        } else if let (Some(left), Some(right)) = (self.listed(a), self.listed(b))
            && self.tracked_array(a).is_none()
            && self.tracked_array(b).is_none()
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

    fn contains_array_storage(&self, ty: Ty) -> bool {
        self.array_storage_loc(ty).is_some()
            || self.any_child(ty, &mut |child| self.contains_array_storage(child))
    }

    /// Two distinct tuples join slot-by-slot when they come from explicit non-binary tuple types
    /// or when a 2-tuple carries array storage across compatible non-nullish-mismatched slots.
    /// Plain 2-element literals outside a tuple context fall through to `listed` so array
    /// mutation (`push`) stays valid.
    fn joinable_tuples(&self, left: TypeListId, right: TypeListId) -> bool {
        let left = self.ty_slice(left);
        let right = self.ty_slice(right);
        if left.len() != right.len() {
            return false;
        }
        if left.len() != 2 {
            return true;
        }
        let mut shares_storage = false;
        for (&l, &r) in left.iter().zip(right) {
            let (wl, wr) = (self.widened(l), self.widened(r));
            if self.is_nullish_only(wl) != self.is_nullish_only(wr)
                || !self.same_shape(wl, wr, true)
            {
                return false;
            }
            shares_storage |= self.contains_array_storage(l) || self.contains_array_storage(r);
        }
        shares_storage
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
                return self.joinable_tuples(l, r);
            }
            _ if widen_fields
                && self.array_storage_loc(a).is_some()
                && self.array_storage_loc(b).is_some() =>
            {
                return true;
            }
            _ => {}
        }
        let (Some(left), Some(right)) = (self.closed_record(a), self.closed_record(b)) else {
            return false;
        };
        let (left, right) = (self.object_slice(left), self.object_slice(right));
        left.len() == right.len()
            && left.iter().zip(right).all(|(l, r)| {
                l.name == r.name
                    && l.optional == r.optional
                    && l.readonly == r.readonly
                    && self.same_shape(l.ty, r.ty, widen_fields)
            })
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
        if joined != value && self.meta[joined].depth > MAX_TYPE_DEPTH {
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
    ) -> Option<TypedHandle<IntegerType>> {
        match self.kind(ty) {
            TyKind::Integer(domain) => Some(domain),
            TyKind::Named(name) => {
                Some(perry_mir::integer_type(ctx, decls.integer_spec(ctx, name)?))
            }
            _ => None,
        }
    }

    fn normalize_atom(&self, ctx: &Context, decls: &shapes::Declarations<'_>, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::BooleanLiteral(_) => Ty::BOOLEAN,
            TyKind::Int32 | TyKind::NumberLiteral(_) => Ty::NUMBER,
            TyKind::Literal(_) => Ty::STRING,
            _ if self
                .integer_domain(ctx, decls, ty)
                .is_some_and(|domain| domain.deref(ctx).width() < 64) =>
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
            flat.push(self.normalize_atom(ctx, decls, m));
        }
        flat.sort_unstable();
        flat.dedup();
        let res = self.intern_sorted_union(&flat);
        self.scratch = flat;
        res
    }

    pub(crate) fn is_nullish_only(&self, ty: Ty) -> bool {
        matches!(ty, Ty::VOID | Ty::NULL)
            || matches!(
                self.kind(ty),
                TyKind::Union(span)
                    if self.ty_slice(span).iter().all(|&m| matches!(m, Ty::VOID | Ty::NULL))
            )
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
        let Some(states) = states.into() else {
            return ty;
        };
        let (inner, existing) = self.strip_nullish(ty);
        if matches!(inner, Ty::OPEN | Ty::DYNAMIC | Ty::VOID | Ty::BOTTOM) {
            return inner;
        }
        let states = existing.map_or(states, |e| e.join(states));
        let mut members = vec![inner];
        members.extend(states.admits_null().then_some(Ty::NULL));
        members.extend(states.admits_undefined().then_some(Ty::VOID));
        self.union(&members)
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
        self.meta[ty].may_store_promise
    }

    pub(crate) fn is_open(&self, ty: Ty) -> bool {
        self.meta[ty].open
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
            TyKind::Promise(..)
            | TyKind::Cell {
                kind: CellKind::Promise,
                ..
            } => true,
            TyKind::Union(span) => self.ty_slice(span).iter().any(|&m| self.is_promise_ty(m)),
            _ => false,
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
            HirType::Named(name) => self.named(ctx, name),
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
        if let Some(bound) = replace(self, ty) {
            return bound;
        }
        let Ok(result) = self.try_map_children(ty, |table, child| {
            Ok::<_, std::convert::Infallible>(table.rewrite(child, replace))
        });
        result
    }

    pub(crate) fn unify(
        &self,
        pattern: Ty,
        actual: Ty,
        type_params: &impl Fn(shapes::TypeName) -> Option<usize>,
        bindings: &mut [Ty],
    ) {
        if actual == Ty::OPEN {
            return;
        }
        let pair = (self.kind(pattern), self.kind(actual));
        match pair {
            (TyKind::TypeVar(name) | TyKind::Named(name), _)
                if let Some(slot) = type_params(name).and_then(|i| bindings.get_mut(i))
                    && *slot == Ty::OPEN =>
            {
                *slot = actual;
            }
            (pattern, TyKind::Dynamic) => {
                for child in self.children(pattern) {
                    self.unify(child, Ty::DYNAMIC, type_params, bindings);
                }
            }
            (TyKind::Union(members), _) => {
                // TypeScript infers the one type parameter of a union pattern from the
                // alternatives its other members leave, as `T` from `number` in `T | undefined`.
                let members = self.ty_slice(members);
                let mut params = members.iter().copied().filter(|&member| {
                    matches!(self.kind(member), TyKind::TypeVar(name) | TyKind::Named(name)
                        if type_params(name).is_some())
                });
                let (Some(param), None) = (params.next(), params.next()) else {
                    return;
                };
                let alternatives = self.alternatives(&actual);
                let covered = |alternative: &Ty| members.contains(alternative);
                let mut rest = alternatives.iter().copied().filter(|a| !covered(a));
                match (rest.next(), rest.next()) {
                    (Some(single), None) => self.unify(param, single, type_params, bindings),
                    (Some(_), Some(_)) if !alternatives.iter().any(covered) => {
                        self.unify(param, actual, type_params, bindings);
                    }
                    _ => {}
                }
            }
            (TyKind::Generic { base: left, .. }, TyKind::Generic { base: right, .. })
                if left != right => {}
            (TyKind::Array(_), TyKind::Array(_))
            | (TyKind::Promise(..), TyKind::Promise(..))
            | (TyKind::Tuple(_), TyKind::Tuple(_))
            | (TyKind::Generic { .. }, TyKind::Generic { .. }) => {
                for (pattern, actual) in self.children(pair.0).zip(self.children(pair.1)) {
                    self.unify(pattern, actual, type_params, bindings);
                }
            }
            (
                TyKind::Object {
                    props: pp,
                    index: pi,
                },
                TyKind::Object {
                    props: ap,
                    index: ai,
                },
            ) => {
                for (i, prop) in self.object_slice(pp).iter().enumerate() {
                    if let Some(field) = self.matching_field(ap, i, |name| name == prop.name) {
                        self.unify(prop.ty, field.ty, type_params, bindings);
                    }
                }
                if let (Some(pt), Some(at)) = (pi, ai) {
                    self.unify(pt, at, type_params, bindings);
                }
            }
            _ => {}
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
