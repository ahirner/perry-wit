use super::*;

impl TypeTable {
    pub(crate) fn boxed_member(&self, ty: Ty, reflective: impl Fn(ClassInstId) -> bool) -> bool {
        match self.kind(ty) {
            TyKind::Layout(Layout::Instance { class, .. }) => reflective(class),
            TyKind::Symbol
            | TyKind::Dynamic
            | TyKind::Layout(Layout::Function(Callee::Constructor(_) | Callee::Declared { .. })) => {
                true
            }
            kind => kind.dynamic_view().is_some(),
        }
    }

    pub(crate) fn union_family(
        &self,
        members: &[Ty],
        reflective: impl Fn(ClassInstId) -> bool,
    ) -> UnionFamily {
        if members.iter().any(|&member| {
            self.caught_reason(member).is_some() || self.boxed_member(member, &reflective)
        }) {
            UnionFamily::Boxed
        } else {
            self.shared_storage(members)
        }
    }

    pub(in crate::engine) fn json_storage(&mut self, span: TypeListId) -> Ty {
        let arms = self.ty_slice(span);
        if arms.iter().all(|&arm| self.kind(arm).lists()) {
            let mut items = arms.to_vec();
            for arm in &mut items {
                *arm = match self.kind(*arm) {
                    TyKind::Layout(Layout::Tuple(span) | Layout::Sequence(span, _)) => {
                        self.slot_union(span, true)
                    }
                    _ => self.element(*arm),
                };
                if !self.scalar_or_absent(*arm) {
                    return self.array(Ty::DYNAMIC);
                }
            }
            let item = self.union(&items);
            return self.array(item);
        }
        let objects = arms.iter().filter(|&&arm| !self.scalar_or_absent(arm));
        if arms.len() > 1 && objects.count() == 1 && !arms.iter().any(|&a| self.wide_integer(a)) {
            let members = arms.to_vec();
            return self.union(&members);
        }
        Ty::DYNAMIC
    }
}
