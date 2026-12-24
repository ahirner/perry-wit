use super::{Ty, TypeTable};

impl TypeTable {
    /// Whether `test` accepts one of the types that a value of type `ty` can have.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires forall |t: Ty| #[trigger] test.requires((t,)), ensures if out { exists |t: Ty| self.members(ty).contains(t) && #[trigger] test.ensures((t,), true) } else { forall |t: Ty| #[trigger] self.members(ty).contains(t) ==> test.ensures((t,), false) }))]
    pub(in crate::engine) fn admits(&self, ty: Ty, test: impl Fn(Ty) -> bool) -> bool {
        test(ty)
    }
}
