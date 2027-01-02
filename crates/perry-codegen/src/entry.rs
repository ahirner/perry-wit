use pliron::value::Value;

/// What runs when the host calls an export.
#[derive(Clone, Copy)]
pub(crate) struct EntryPoint<T> {
    pub(crate) export: T,
    pub(crate) initializer: Option<T>,
    /// Runs the callbacks of `FinalizationRegistry`.
    pub(crate) cleanup: Option<T>,
}

/// What the host gets instead of a result once `process.exit` ran.
pub(crate) enum Exit {
    Trap,
    /// The status of the exit replaces this one.
    Status(Value),
}

impl<T: Copy> EntryPoint<T> {
    /// Whether `test` accepts one of the functions that run.
    pub(crate) fn any(&self, test: impl Fn(T) -> bool) -> bool {
        test(self.export)
            || matches!(self.initializer, Some(function) if test(function))
            || matches!(self.cleanup, Some(function) if test(function))
    }

    /// What the wrapper has to check before it returns to the host.
    pub(crate) fn exit(&self, status: Option<Value>, exits: impl Fn(T) -> bool) -> Option<Exit> {
        if !self.any(exits) {
            return None;
        }
        Some(match status {
            Some(status) => Exit::Status(status),
            None => Exit::Trap,
        })
    }
}
