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

#[cfg_attr(verus_keep_ghost, verus_spec(steps => ensures conforms(steps@, captured, statement_update)))]
pub(crate) fn iteration(captured: Captured, statement_update: bool) -> &'static [Step] {
    use Step::*;
    match (captured, statement_update) {
        (Captured::Never, false) => &[Update, Test, Body],
        (Captured::BodyOnly, false) => &[Update, Test, Copy, Body, Keep],
        _ => &[Copy, Update, Test, Body, Keep],
    }
}
