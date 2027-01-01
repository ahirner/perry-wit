use super::{Layout, Ty, TyKind, TypeListId, TypeTable};

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(ty, out)))]
pub(super) fn boxed_reason(ty: Ty) -> Ty {
    if ty == Ty::DYNAMIC {
        Ty::BOXED_REASON
    } else {
        ty
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures joins(a, b, out)))]
    pub(crate) fn join(&mut self, a: Ty, b: Ty) -> Ty {
        match self.immediate_join(a, b) {
            Some(joined) => joined,
            None => self.union(&[a, b]),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(reason, out), within(value, out)))]
    pub(crate) fn join_reasons(&mut self, reason: Ty, value: Ty) -> Ty {
        self.join(boxed_reason(reason), boxed_reason(value))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures if inner == Ty::BOTTOM { out == inner } else { kind_of(out) matches TyKind::Layout(Layout::Promise(v, r)) && within(inner, v) && within(reason, r) }))]
    pub(in crate::engine) fn promise_rejecting(&mut self, inner: Ty, reason: Ty) -> Ty {
        if inner == Ty::BOTTOM {
            return Ty::BOTTOM;
        }
        self.intern_kind(TyKind::Layout(Layout::Promise(inner, boxed_reason(reason))))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out == (fixed == Some(ty) || crate::form::every(self.now(ty), |k: TyKind| k.widenable())),
        out ==> fixed == Some(ty) || kind_of(ty).widenable()))]
    fn fits_storage(&self, ty: Ty, fixed: Option<Ty>) -> bool {
        fixed == Some(ty) || self.alternatives(ty).iter().all(
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == kind_of(self.now(*arm)).widenable()))]
            |arm: &Ty| -> bool {
                let kind = self.form(*arm);
                !matches!(kind, TyKind::Dynamic) && !kind.wide_integer()
            },
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures joins(slot, value, out), stores(slot, out), stores(value, out)))]
    pub(in crate::engine) fn grow(&mut self, slot: Ty, value: Ty) -> Ty {
        let outer = self.enter_write(true);
        let joined = self.join(slot, value);
        let fits = joined != Ty::DYNAMIC
            && self.fits_storage(slot, Some(joined))
            && self.fits_storage(value, Some(joined));
        self.enter_write(outer);
        if fits {
            return joined;
        }
        self.outgrow(slot);
        self.outgrow(value);
        Ty::DYNAMIC
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures boxed(ty)))]
    fn outgrow(&mut self, ty: Ty) {
        if self.form(ty).refers() && !matches!(ty, Ty::DYNAMIC | Ty::BOTTOM) {
            self.objects.outgrown.push(ty);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires of_one_object(left, right), ensures TyKind::Layout(out).sound(), widens(left, out), widens(right, out)))]
    pub(super) fn join_layouts(&mut self, left: Layout, right: Layout) -> Layout {
        match (left, right) {
            (Layout::Array(a), Layout::Array(b)) => Layout::Array(self.grow(a, b)),
            (Layout::Tuple(a), Layout::Tuple(b))
                if self.ty_slice(a).len() == self.ty_slice(b).len() =>
            {
                Layout::Tuple(self.join_each(a, b))
            }
            (Layout::Array(items), Layout::Tuple(slots) | Layout::Sequence(slots, _))
            | (Layout::Tuple(slots) | Layout::Sequence(slots, _), Layout::Array(items)) => {
                Layout::Array(self.join_items(slots, items))
            }
            (
                Layout::Tuple(a) | Layout::Sequence(a, _),
                Layout::Tuple(b) | Layout::Sequence(b, _),
            ) => {
                let items = self.join_items(a, Ty::NEVER);
                Layout::Array(self.join_items(b, items))
            }
            (Layout::Record(fields), Layout::Record(others)) => {
                Layout::Record(self.join_fields(fields, others))
            }
            (Layout::Dictionary(a), Layout::Dictionary(b)) => Layout::Dictionary(self.grow(a, b)),
            (Layout::Record(fields), Layout::Dictionary(item))
            | (Layout::Dictionary(item), Layout::Record(fields)) => {
                Layout::Dictionary(self.join_members(fields, item))
            }
            (Layout::Collection { class, slots }, Layout::Collection { slots: others, .. }) => {
                let slots = self.join_each(slots, others);
                Layout::Collection { class, slots }
            }
            (Layout::Instance { class, fields }, Layout::Instance { fields: others, .. }) => {
                let fields = self.join_fields(fields, others);
                Layout::Instance { class, fields }
            }
            (Layout::Promise(value, reason), Layout::Promise(other, cause)) => {
                Layout::Promise(self.grow(value, other), self.join_reasons(reason, cause))
            }
            _ => unreachable!(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures stores_all(items(slots), out), stores(element, out), crate::unions::array_element(items(slots), out)))]
    fn join_items(&mut self, slots: TypeListId, element: Ty) -> Ty {
        let item = self.slot_union(slots);
        // Fixed slots hold raw 64-bit integers. Array elements hold BigInt references.
        if self.fits_storage(item, None) {
            return self.grow(element, item);
        }
        self.outgrow(element);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant stores_all(items(slots).take(i as int), Ty::DYNAMIC)))]
        for i in 0..self.ty_slice(slots).len() {
            self.outgrow(self.ty_slice(slots)[i]);
        }
        Ty::DYNAMIC
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires items(left).len() == items(right).len(), ensures each(items(left), items(out)), each(items(right), items(out))))]
    fn join_each(&mut self, left: TypeListId, right: TypeListId) -> TypeListId {
        let mut slots = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant each(items(left).take(i as int), slots@), each(items(right).take(i as int), slots@)))]
        for i in 0..self.ty_slice(left).len() {
            let (slot, other) = (self.ty_slice(left)[i], self.ty_slice(right)[i]);
            slots.push(self.grow(slot, other));
        }
        self.type_list(&slots)
    }
}
