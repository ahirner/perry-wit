/// Where closures capture the bindings of a `for` loop.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Captured {
    Never,
    BodyOnly,
    Anywhere,
}

/// What one iteration of a `for` loop does, in order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    /// Declares the head variables anew for the steps that follow.
    Copy,
    /// Runs in every iteration but the first.
    Update,
    Test,
    Body,
    /// Hands the values of the new variables to the next iteration.
    Keep,
}

#[cfg_attr(verus_keep_ghost, verus_spec(steps => ensures conforms(steps@, captured, _statement_update)))]
pub(crate) fn iteration(captured: Captured, _statement_update: bool) -> &'static [Step] {
    use Step::*;
    match captured {
        Captured::Never => &[Update, Test, Body],
        Captured::BodyOnly => &[Update, Test, Copy, Body, Keep],
        Captured::Anywhere => &[Copy, Update, Test, Body, Keep],
    }
}
