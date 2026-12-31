verus! {
use Step::*;
/// The value that the next iteration finds, that of the variables declared anew, and what each step saw and whether it saw the latter.
ghost struct Round { next: int, own: Option<int>, seen: Seq<(Step, int, bool)> }
type Leaves = spec_fn(Step, int) -> int;
spec fn act(run: Round, steps: Seq<Step>, i: int, first: bool, leaves: Leaves) -> Round {
    let value = match run.own { Some(own) => own, None => run.next };
    if i >= steps.len() || first && steps[i] is Update { run } else { match steps[i] {
        Copy => Round { own: Some(run.next), ..run },
        Keep => Round { next: value, ..run },
        step => { let (left, seen) = (leaves(step, value), run.seen.push((step, value, run.own is Some))); if run.own is Some { Round { own: Some(left), seen, ..run } } else { Round { next: left, seen, ..run } } }
    } }
}
spec fn round(steps: Seq<Step>, first: bool, start: int, leaves: Leaves) -> Round {
    let act = |run: Round, i: int| act(run, steps, i, first, leaves);
    act(act(act(act(act(Round { next: start, own: None, seen: seq![] }, 0), 1), 2), 3), 4)
}
/// An iteration does what CreatePerIterationEnvironment prescribes (ECMAScript 14.7.4.4), with a new location only for the steps whose functions can tell.
pub(super) closed spec fn conforms(steps: Seq<Step>, captured: Captured, statement_update: bool) -> bool {
    steps.len() <= 5 && forall |first: bool, start: int, leaves: Leaves| {
        let (ours, theirs) = (#[trigger] round(steps, first, start, leaves), round(seq![Copy, Update, Test, Body, Keep], first, start, leaves));
        &&& ours.next == theirs.next && (ours.own is Some ==> ours.own == theirs.own) && ours.seen.len() == theirs.seen.len()
        &&& forall |i: int| 0 <= i < ours.seen.len() ==> {
            let (step, value, own) = #[trigger] ours.seen[i];
            &&& (step, value) == (theirs.seen[i].0, theirs.seen[i].1)
            &&& captured is Anywhere || captured is BodyOnly && step is Body ==> own
            &&& statement_update && step is Update ==> own
            &&& !statement_update ==> own == (captured is Anywhere || captured is BodyOnly && step is Body)
        }
    }
}
}
