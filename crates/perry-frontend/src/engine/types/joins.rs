use super::{Ty, TyKind, TypeListId, TypeTable, algebra::immediate};

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(ty, out)))]
pub(super) fn boxed_reason(ty: Ty) -> Ty {
    if ty == Ty::DYNAMIC {
        Ty::BOXED_REASON
    } else {
        ty
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures joins(a, b, out), final(self).extends(old(self))))]
    pub(crate) fn join(&mut self, a: Ty, b: Ty) -> Ty {
        match immediate(self, self.canonical(a), self.canonical(b)) {
            Some(joined) => joined,
            None => self.union(&[a, b]),
        }
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(reason, out), within(value, out), final(self).extends(old(self))))]
    pub(crate) fn join_reasons(&mut self, reason: Ty, value: Ty) -> Ty {
        self.join(boxed_reason(reason), boxed_reason(value))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures if inner == Ty::BOTTOM { out == inner } else { form::<TyKind>(out) matches TyKind::Promise(v, r) && within(inner, v) && within(v, inner) && within(reason, r) }))]
    pub(in crate::engine) fn promise_rejecting(&mut self, inner: Ty, reason: Ty) -> Ty {
        if inner == Ty::BOTTOM {
            return Ty::BOTTOM;
        }
        self.intern_kind(TyKind::Promise(inner, boxed_reason(reason)))
    }

    /// The type of a slot that also receives `value`. A slot that becomes dynamic boxes what it
    /// held.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures joins(slot, value, out), stores(final(self).objects.outgrown@, slot, out), stores(final(self).objects.outgrown@, value, out), final(self).extends(old(self))))]
    pub(in crate::engine) fn grow(&mut self, slot: Ty, value: Ty) -> Ty {
        let outer = self.enter_write(true);
        let next = self.join(slot, value);
        self.enter_write(outer);
        if next == Ty::DYNAMIC {
            self.outgrow(slot);
            self.outgrow(value);
        }
        next
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures boxed(final(self).objects.outgrown@, ty), final(self).extends(old(self))))]
    fn outgrow(&mut self, ty: Ty) {
        if self.form(ty).refers() && !matches!(ty, Ty::DYNAMIC | Ty::BOTTOM) {
            self.objects.outgrown.push(ty);
        }
    }

    /// The layout of an object that has both layouts. Each slot holds the values of both.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires of_one_object(left, right), ensures out.sound(), widens(final(self).objects.outgrown@, left, out), widens(final(self).objects.outgrown@, right, out), final(self).extends(old(self))))]
    pub(super) fn join_layouts(&mut self, left: TyKind, right: TyKind) -> TyKind {
        match (left, right) {
            (TyKind::Bottom, layout) | (layout, TyKind::Bottom) => layout,
            (TyKind::Array(a), TyKind::Array(b)) => TyKind::Array(self.grow(a, b)),
            (TyKind::Tuple(a), TyKind::Tuple(b))
                if self.ty_slice(a).len() == self.ty_slice(b).len() =>
            {
                TyKind::Tuple(self.join_each(a, b))
            }
            (TyKind::Array(items), TyKind::Tuple(slots))
            | (TyKind::Tuple(slots), TyKind::Array(items)) => {
                TyKind::Array(self.join_items(slots, items))
            }
            (TyKind::Tuple(a), TyKind::Tuple(b)) => {
                let items = self.join_items(a, Ty::NEVER);
                TyKind::Array(self.join_items(b, items))
            }
            (
                TyKind::Object { props, index },
                TyKind::Object {
                    props: other,
                    index: entry,
                },
            ) => TyKind::Object {
                props: self.join_fields(props, other),
                index: match (index, entry) {
                    (Some(a), Some(b)) => Some(self.grow(a, b)),
                    (Some(entry), None) | (None, Some(entry)) => Some(entry),
                    (None, None) => None,
                },
            },
            (TyKind::Collection { class, slots }, TyKind::Collection { slots: others, .. }) => {
                let slots = self.join_each(slots, others);
                TyKind::Collection { class, slots }
            }
            (TyKind::Instance { class, fields }, TyKind::Instance { fields: others, .. }) => {
                let fields = self.join_fields(fields, others);
                TyKind::Instance { class, fields }
            }
            (TyKind::Promise(value, reason), TyKind::Promise(other, cause)) => {
                TyKind::Promise(self.grow(value, other), self.join_reasons(reason, cause))
            }
            _ => unreachable!(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures all_stored(final(self).objects.outgrown@, crate::adapters::items(slots), crate::adapters::items(slots).len() as int, out), stores(final(self).objects.outgrown@, items, out), final(self).extends(old(self))))]
    fn join_items(&mut self, slots: TypeListId, items: Ty) -> Ty {
        let mut joined = items;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant all_stored(self.objects.outgrown@, crate::adapters::items(slots), i as int, joined), stores(self.objects.outgrown@, items, joined), self.extends(old(self))))]
        for i in 0..self.ty_slice(slots).len() {
            joined = self.grow(joined, self.ty_slice(slots)[i]);
        }
        joined
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires items(left).len() == items(right).len(), ensures items(out).len() == items(left).len(), pairwise(final(self).objects.outgrown@, items(left), items(out), items(out).len() as int), pairwise(final(self).objects.outgrown@, items(right), items(out), items(out).len() as int), final(self).extends(old(self))))]
    fn join_each(&mut self, left: TypeListId, right: TypeListId) -> TypeListId {
        let mut slots = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant slots.len() == i, pairwise(self.objects.outgrown@, items(left), slots@, i as int), pairwise(self.objects.outgrown@, items(right), slots@, i as int), self.extends(old(self))))]
        for i in 0..self.ty_slice(left).len() {
            let (slot, other) = (self.ty_slice(left)[i], self.ty_slice(right)[i]);
            slots.push(self.grow(slot, other));
        }
        self.type_list(&slots)
    }
}
