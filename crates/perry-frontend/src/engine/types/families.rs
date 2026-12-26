//! How a slot stores the choice between its alternatives.
use super::*;
use perry_mir::BuiltinHome as Home;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnionFamily {
    Aggregate,
    Scalar,
    Boxed,
}

impl TypeTable {
    pub(crate) fn boxed_member(&self, ty: Ty, reflective: impl Fn(ClassInstId) -> bool) -> bool {
        match self.kind(ty) {
            TyKind::Layout(Layout::Instance { class, .. }) => reflective(class),
            TyKind::Symbol
            | TyKind::Dynamic
            | TyKind::Layout(Layout::Function(Callee::Constructor(_) | Callee::Declared { .. })) => {
                true
            }
            kind => kind.is_dynamic_view(),
        }
    }

    pub(crate) fn union_family(
        &self,
        members: &[Ty],
        reflective: impl Fn(ClassInstId) -> bool,
    ) -> UnionFamily {
        #[derive(PartialEq)]
        enum Storage {
            Record,
            Array,
            Tuple(Ty),
            Dictionary,
            Builtin(Home),
        }
        let mut storage = None;
        let mut scalar = false;
        for &member in members {
            let kind = self.kind(member);
            if self.caught_reason(member).is_some()
                || members.len() > 1 && kind.iterator_view().is_some()
                || self.boxed_member(member, &reflective)
            {
                return UnionFamily::Boxed;
            }
            let next = match kind {
                TyKind::Layout(Layout::Array(_)) => Storage::Array,
                TyKind::Layout(Layout::Tuple(_)) => Storage::Tuple(member),
                TyKind::Layout(Layout::Object { index: Some(_), .. }) => Storage::Dictionary,
                TyKind::Layout(Layout::Object { .. }) => Storage::Record,
                _ if let Some(home) = kind.home()
                    && perry_mir::ValueKind::of_home(home).is_some() =>
                {
                    Storage::Builtin(home)
                }
                _ if kind.scalar().is_some()
                    || matches!(kind, TyKind::Integer(domain) if domain.bits() <= 32) =>
                {
                    scalar = true;
                    continue;
                }
                _ => continue,
            };
            if storage.as_ref().is_some_and(|old| *old != next) {
                return UnionFamily::Boxed;
            }
            storage = Some(next);
        }
        match storage {
            _ if !scalar => UnionFamily::Aggregate,
            None | Some(Storage::Record | Storage::Builtin(Home::Uint8ArrayPrototype)) => {
                UnionFamily::Scalar
            }
            Some(_) => UnionFamily::Boxed,
        }
    }
}
