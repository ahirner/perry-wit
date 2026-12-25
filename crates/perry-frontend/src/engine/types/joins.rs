use super::{
    Ty, TyKind, TypeListId, TypeTable, algebra::immediate, fields::with_absences, records, unions,
};
use perry_mir::join::Monotone;

pub(in crate::engine) const MAX_TYPE_DEPTH: u8 = 16;
const MAX_OBJECT_ARMS: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Plain,
    Bounded,
    /// Two layouts of one object pair whatever they hold.
    Layout,
    Reasons,
}

#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(a, out), within(b, out), mode is Plain ==> joins(a, b, out)))]
fn merge(types: &mut TypeTable, a: Ty, b: Ty, mode: Mode) -> Ty {
    if let Some(joined) = immediate(types, a, b) {
        return joined;
    }
    let one = matches!(mode, Mode::Layout);
    let joined = if matches!(mode, Mode::Reasons) {
        types.union(&[a, b])
    } else if let Some(record) = records::join_records(types, a, b, one) {
        record
    } else {
        types.join_distinct(a, b, one)
    };
    if matches!(mode, Mode::Plain) {
        return joined;
    }
    let prior = types.depth(a);
    let depth = types.depth(joined);
    let nested = !one
        && prior > 0
        && depth > prior
        && types.alternatives(&joined).binary_search(&a).is_err()
        && types.contains_ty(joined, a);
    let wide =
        types.alternatives(&joined).len() > MAX_OBJECT_ARMS && types.contents(joined).reference;
    if nested || wide || joined != b && depth > MAX_TYPE_DEPTH {
        Ty::DYNAMIC
    } else {
        joined
    }
}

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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures joins(a, b, out)))]
    pub(crate) fn join(&mut self, a: Ty, b: Ty) -> Ty {
        merge(self, a, b, Mode::Plain)
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(old, out), within(value, out)))]
    pub(crate) fn join_bounded(&mut self, old: Ty, value: Ty) -> Ty {
        merge(self, old, value, Mode::Bounded)
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(old, out), within(value, out)))]
    pub(crate) fn join_layout(&mut self, old: Ty, value: Ty) -> Ty {
        merge(self, old, value, Mode::Layout)
    }

    /// Keep each thrown representation distinct: the catch receives the actual payload.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(old, out), within(value, out)))]
    pub(crate) fn join_reasons(&mut self, old: Ty, value: Ty) -> Ty {
        merge(self, boxed_reason(old), boxed_reason(value), Mode::Reasons)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures if inner == Ty::BOTTOM { out == inner } else { form::<TyKind>(out) matches TyKind::Promise(v, r) && v == inner && within(reason, r) }))]
    pub(in crate::engine) fn promise_rejecting(&mut self, inner: Ty, reason: Ty) -> Ty {
        if inner == Ty::BOTTOM {
            return Ty::BOTTOM;
        }
        self.intern_kind(TyKind::Promise(inner, boxed_reason(reason)))
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires settles(a, b, None), ensures joins(a, b, out)))]
    fn join_distinct(&mut self, a: Ty, b: Ty, one: bool) -> Ty {
        match (self.kind(a), self.kind(b)) {
            (TyKind::Union(_), _) | (_, TyKind::Union(_)) => self.join_members(a, b),
            (TyKind::Caught(left), TyKind::Caught(right)) => {
                let reason = self.join_reasons(left, right);
                self.intern_kind(TyKind::Caught(reason))
            }
            // A rejected-only promise has no fulfillment layout to convert.
            (TyKind::Promise(value, left), TyKind::Promise(other, right))
                if value == Ty::NEVER || other == Ty::NEVER || self.same_shape(a, b) =>
            {
                let value = self.join(value, other);
                let reason = self.join_reasons(left, right);
                self.promise_rejecting(value, reason)
            }
            (TyKind::Array(left), TyKind::Array(right))
                if self.layout(a).is_none()
                    && self.layout(b).is_none()
                    && left != right
                    && self.same_shape(left, right) =>
            {
                let element = self.join(left, right);
                self.intern_kind(TyKind::Array(element))
            }
            (
                TyKind::Generic { base, args: left },
                TyKind::Generic {
                    base: other,
                    args: right,
                },
            ) if base == other
                && self.ty_slice(left).len() == self.ty_slice(right).len()
                && self.layout(a) == self.layout(b)
                && (one || self.layout(a).is_some() || self.same_shape(a, b)) =>
            {
                let args = self.join_each(left, right);
                let args = self.type_list(&args);
                self.rebuild(a, self.kind(a), TyKind::Generic { base, args })
            }
            (TyKind::Tuple(left), TyKind::Tuple(right))
                if self.ty_slice(left).len() == self.ty_slice(right).len()
                    && self.layout(a) == self.layout(b) =>
            {
                let items = self.join_each(left, right);
                let items = self.type_list(&items);
                self.rebuild(a, self.kind(a), TyKind::Tuple(items))
            }
            // A tuple that meets another list widens to the array of their elements, as
            // TypeScript types the literal outside a tuple context.
            (left, right)
                if left.lists()
                    && right.lists()
                    && !(left.is_array() && right.is_array())
                    && self.layout(a).is_none()
                    && self.layout(b).is_none() =>
            {
                let left = self.element(a);
                let right = self.element(b);
                let element = self.join(left, right);
                self.intern_kind(TyKind::Array(element))
            }
            _ => self.union(&[a, b]),
        }
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires items(left).len() == items(right).len(), ensures out@.len() == items(left).len(), forall |i: int| 0 <= i < out@.len() ==> joins(items(left)[i], items(right)[i], #[trigger] out@[i])))]
    fn join_each(&mut self, left: TypeListId, right: TypeListId) -> Vec<Ty> {
        let mut joined = Vec::with_capacity(self.ty_slice(left).len());
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant joined.len() <= items(left).len(), forall |i: int| 0 <= i < joined@.len() ==> joins(items(left)[i], items(right)[i], #[trigger] joined@[i])))]
        while joined.len() < self.ty_slice(left).len() {
            let (l, r) = (
                self.ty_slice(left)[joined.len()],
                self.ty_slice(right)[joined.len()],
            );
            let next = self.join(l, r);
            joined.push(next);
        }
        joined
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires settles(a, b, None), ensures joins(a, b, out)))]
    fn join_members(&mut self, a: Ty, b: Ty) -> Ty {
        // Absence does not change how two versions of one record pair.
        let (left, la) = self.strip_nullish(a);
        let (right, ra) = self.strip_nullish(b);
        if self.closed_record(left).is_some() && self.closed_record(right).is_some() {
            let joined = self.join(left, right);
            return with_absences(self, joined, la.join(ra));
        }
        let mut kept = std::mem::take(&mut self.scratch);
        kept.clear();
        unions::extend(self, &mut kept, a);
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant index <= alternatives(b).len(), canonical(kept@), carried(alternatives(a), kept@), forall |i: int, v: Content| 0 <= i < index && #[trigger] fits(alternatives(b)[i], v) ==> any(kept@, v), known(a) && known(b) ==> named(kept@)))]
        while index < self.alternatives(&b).len() {
            let other = self.alternatives(&b)[index];
            index += 1;
            let paired = kept.iter().position(|&ty| self.same_shape(ty, other));
            let next = match paired {
                Some(i) => self.join(kept.remove(i), other),
                None => other,
            };
            unions::extend(self, &mut kept, next);
        }
        unions::finish(self, kept)
    }
}
