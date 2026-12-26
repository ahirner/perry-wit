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
    pub(crate) fn boxed_member(
        &self,
        ctx: &Context,
        ty: Ty,
        reflective: impl Fn(ClassInstId) -> bool,
    ) -> bool {
        match self.kind(ty) {
            TyKind::Instance { class, .. } => reflective(class),
            TyKind::Generic { .. } => crate::engine::builtins::dynamic_view(ctx, self, ty),
            TyKind::Symbol
            | TyKind::Dynamic
            | TyKind::Function(Callee::Constructor(_))
            | TyKind::Function(Callee::Declared { .. }) => true,
            _ => false,
        }
    }

    pub(crate) fn union_family(
        &self,
        ctx: &Context,
        members: &[Ty],
        reflective: impl Fn(ClassInstId) -> bool,
    ) -> UnionFamily {
        #[derive(PartialEq)]
        enum Storage {
            Value,
            Array,
            Tuple(Ty),
            Dictionary,
            Builtin(Home),
        }
        let mut storage = None;
        let mut result = UnionFamily::Aggregate;
        for &member in members {
            let kind = self.kind(member);
            if self.caught_reason(member).is_some()
                || members.len() > 1 && kind.iterator_view(ctx).is_some()
                || self.boxed_member(ctx, member, &reflective)
            {
                return UnionFamily::Boxed;
            }
            let next = match kind {
                TyKind::Array(_) => Storage::Array,
                TyKind::Tuple(_) => Storage::Tuple(member),
                TyKind::Object { index: Some(_), .. } => Storage::Dictionary,
                TyKind::Object { .. } => Storage::Value,
                _ if let Some(home) = kind.home(ctx)
                    && perry_mir::ValueKind::of_home(home).is_some() =>
                {
                    Storage::Builtin(home)
                }
                _ if kind.scalar().is_some()
                    || matches!(kind, TyKind::Integer(domain) if domain.bits() <= 32) =>
                {
                    result = UnionFamily::Scalar;
                    Storage::Value
                }
                _ => continue,
            };
            if storage.as_ref().is_some_and(|old| *old != next) {
                return UnionFamily::Boxed;
            }
            storage = Some(next);
        }
        result
    }
}
