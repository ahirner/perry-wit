/// What runs when the host calls an export.
#[derive(Clone, Copy)]
pub(crate) struct EntryPoint<T> {
    pub(crate) export: T,
    pub(crate) initializer: Option<T>,
    /// Runs the callbacks of `FinalizationRegistry`.
    pub(crate) cleanup: Option<T>,
}

impl<T: Copy> EntryPoint<T> {
    /// Whether `test` accepts one of the functions that run.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires forall |t: T| #[trigger] test.requires((t,)), ensures if out { exists |f: T| self.runs(f) && #[trigger] test.ensures((f,), true) } else { forall |f: T| #[trigger] self.runs(f) ==> test.ensures((f,), false) }))]
    pub(crate) fn any(&self, test: impl Fn(T) -> bool) -> bool {
        test(self.export)
            || matches!(self.initializer, Some(function) if test(function))
            || matches!(self.cleanup, Some(function) if test(function))
    }
}
