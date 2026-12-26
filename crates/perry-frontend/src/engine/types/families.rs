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
        let boxed = members.iter().any(|&member| {
            self.caught_reason(member).is_some()
                || members.len() > 1 && self.kind(member).iterator_view().is_some()
                || self.boxed_member(member, &reflective)
        });
        if boxed {
            UnionFamily::Boxed
        } else {
            self.shared_storage(members)
        }
    }
}
