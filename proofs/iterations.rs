verus! {
use Step::*;
pub(super) use rounds::{Leaves, observes, runs, standard};
broadcast use rounds::same;
mod rounds {
    use super::*;
    /// A step sees the variables in a location and leaves a value there.
    pub(crate) struct Run { at: nat, value: int, kept: int, seen: Seq<(Step, nat, int)> }
    pub(crate) type Leaves = spec_fn(Step, int) -> int;
    pub(crate) closed spec fn runs(steps: Seq<Step>, start: int, leaves: Leaves, rounds: nat) -> Run decreases rounds {
        if rounds == 0 { Run { at: 0, value: start, kept: start, seen: seq![] } } else {
            steps.fold_left(runs(steps, start, leaves, (rounds - 1) as nat), |run: Run, step: Step| match step {
                Copy => Run { at: run.at + 1, value: run.kept, ..run },
                Keep => Run { kept: run.value, ..run },
                _ => if rounds == 1 && step is Update { run } else { Run { value: leaves(step, run.value), seen: run.seen.push((step, run.at, run.value)), ..run } },
            })
        }
    }
    /// CreatePerIterationEnvironment precedes the first test and each update (ECMAScript 14.7.4.3).
    pub(crate) open spec fn standard() -> Seq<Step> { seq![Keep, Copy, Update, Test, Body] }
    /// Only a function that outlives its iteration tells the locations apart.
    pub(crate) closed spec fn observes(ours: Run, theirs: Run, captured: bool) -> bool {
        &&& ours.value == theirs.value && ours.seen.len() == theirs.seen.len() && (captured ==> ours.at == theirs.at && ours.kept == ours.value)
        &&& forall |i: int| 0 <= i < ours.seen.len() ==> { let (a, b) = (#[trigger] ours.seen[i], theirs.seen[i]); a.0 == b.0 && a.2 == b.2 && (captured ==> a.1 == b.1) }
    }
    pub(super) broadcast proof fn same(steps: Seq<Step>, start: int, leaves: Leaves, rounds: nat, captured: bool)
        requires steps == (if captured { seq![Copy, Update, Test, Body, Keep] } else { seq![Update, Test, Body] }),
        ensures #[trigger] observes(runs(steps, start, leaves, rounds), runs(standard(), start, leaves, rounds), captured),
        decreases rounds,
    {
        reveal_with_fuel(Seq::fold_left, 6);
        if rounds > 0 { same(steps, start, leaves, (rounds - 1) as nat, captured); }
    }
}
}
