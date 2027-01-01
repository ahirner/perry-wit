/// What the functions in a `for` loop do with the variables of its head.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Captured {
    Never,
    /// Functions in the body read them. Only the update writes them.
    ReadInBody,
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

#[cfg_attr(verus_keep_ghost, verus_spec(steps => ensures conforms(steps@, captured)))]
pub(crate) fn iteration(captured: Captured) -> &'static [Step] {
    use Step::*;
    match captured {
        Captured::Never => &[Update, Test, Body],
        Captured::ReadInBody => &[Update, Test, Copy, Body],
        Captured::Anywhere => &[Copy, Update, Test, Body, Keep],
    }
}
