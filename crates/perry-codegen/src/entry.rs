/// What runs when the host calls an export.
#[derive(Clone, Copy)]
pub(crate) struct EntryPoint<T> {
    pub(crate) export: T,
    pub(crate) initializer: Option<T>,
    /// Runs the callbacks of `FinalizationRegistry`.
    pub(crate) cleanup: Option<T>,
}

/// What the host gets instead of a result once `process.exit` ran.
pub(crate) enum Exit<S> {
    Trap,
    /// The status of the exit replaces this one.
    Status(S),
}

impl<T: Copy> EntryPoint<T> {
    /// Whether `test` accepts one of the functions that run.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires forall |t: T| #[trigger] test.requires((t,)), ensures if out { exists |f: T| self.runs(f) && #[trigger] test.ensures((f,), true) } else { forall |f: T| #[trigger] self.runs(f) ==> test.ensures((f,), false) }))]
    pub(crate) fn any(&self, test: impl Fn(T) -> bool) -> bool {
        test(self.export)
            || matches!(self.initializer, Some(function) if test(function))
            || matches!(self.cleanup, Some(function) if test(function))
    }

    /// What the wrapper has to check before it returns to the host.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires forall |t: T| #[trigger] exits.requires((t,)), ensures match out { Some(exit) => exit == (match status { Some(status) => Exit::Status(status), None => Exit::Trap }) && exists |f: T| self.runs(f) && #[trigger] exits.ensures((f,), true), None => forall |f: T| #[trigger] self.runs(f) ==> exits.ensures((f,), false) }))]
    pub(crate) fn exit<S>(&self, status: Option<S>, exits: impl Fn(T) -> bool) -> Option<Exit<S>> {
        if !self.any(exits) {
            return None;
        }
        Some(match status {
            Some(status) => Exit::Status(status),
            None => Exit::Trap,
        })
    }
}
