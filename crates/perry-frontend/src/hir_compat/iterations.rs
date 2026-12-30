/// What one iteration of a `for` loop does, in order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    /// Declares the head variables anew, with the values that the last iteration kept.
    Copy,
    /// Runs in every iteration but the first.
    Update,
    Test,
    Body,
    Keep,
}

#[cfg_attr(verus_keep_ghost, verus_spec(steps => ensures forall |start: int, leaves: Leaves, rounds: nat| #[trigger] observes(runs(steps@, start, leaves, rounds), runs(standard(), start, leaves, rounds), captured)))]
pub(crate) fn iteration(captured: bool, suspends: bool) -> &'static [Step] {
    use Step::*;
    if captured && !suspends {
        &[Copy, Update, Test, Body, Keep]
    } else {
        &[Update, Test, Body]
    }
}
