//! Function identities, erased dispatch members, and callback type contracts.
use super::*;

impl TypeTable {
    pub(crate) fn functions<T, R: FromIterator<T>>(
        &self,
        ty: Ty,
        project: impl Fn(FuncIdentity) -> Option<T>,
    ) -> Option<(R, Option<Absence>)> {
        let mut absent = None;
        let mut present = self
            .alternatives(&ty)
            .iter()
            .copied()
            .filter(Ty::excluding(Absence::Both, &mut absent))
            .peekable();
        present.peek()?;
        let choices = present
            .map(|member| project(self.kind(member).function()?))
            .collect::<Option<_>>()?;
        Some((choices, absent))
    }

    pub(in crate::engine) fn common<T: Copy + Eq>(
        &self,
        ty: Ty,
        project: impl Fn(TyKind) -> Option<T>,
    ) -> Option<T> {
        known(
            &mut self
                .alternatives(&ty)
                .iter()
                .map(|&t| project(self.kind(t))),
        )
    }

    /// Whether `ty` is a set of function identities, possibly absent.
    pub(crate) fn is_function_set(&self, ty: Ty) -> bool {
        self.functions::<_, ()>(ty, |_| Some(())).is_some()
    }
}
