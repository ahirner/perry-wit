//! An index counts transfers to the header, never instructions or calls.
//! The last observation is the next transfer if the loop has not left yet.
use crate::data::{Hir, Leaf, Mir, Operator, Scope};
use crate::facts::{admits, applies, matches_answer};
use crate::semantics::*;
use crate::structure::Value;
use crate::validator::{assumes, covers, includes, refines};
use crate::{source, target};
use vstd::prelude::*;

verus! {

pub(super) open spec fn repeats(s: Store) -> bool {
    s.values[0] == Value::<Leaf>::End
}

pub(super) open spec fn advance(c: Context, s: Store) -> Context {
    let w = c.world;
    Context {
        inputs: c.inputs,
        world: World {
            control: target::resume(s.values[1]),
            base: w.base + s.history.len(),
            filled: w.filled,
            answer: |h: History| (w.answer)(s.history + h),
            exception: |h: History| (w.exception)(s.history + h),
        },
    }
}

// A cell allocated on a later visit to the same declaration cannot
// alias one in the history that led to that visit.
pub(super) proof fn distinct_cells(c: Context, s: Store, i: int, later: History, id: usize, a: Data, b: Data)
    requires 0 <= i < s.history.len(), s.history[i] == called(Operator::Cell(id), a)
    ensures perform(Operator::Cell(id), a, s.history.take(i), c.world).1
        != perform(Operator::Cell(id), b, later, advance(c, s).world).1
{
    assert(s.history.take(i).len() == i);
}

pub(super) open spec fn prepend(h: History, tail: Option<Store>) -> Option<Store> {
    match tail {
        Some(s) => Some(Store { history: h + s.history, ..s }),
        None => None,
    }
}

pub(super) open spec fn prefix(step: spec_fn(Context) -> Option<Store>, c: Context, fuel: nat) -> Option<Store>
    decreases fuel
{
    match step(c) {
        Some(s) if fuel > 0 && repeats(s) =>
            prepend(s.history, prefix(step, advance(c, s), (fuel - 1) as nat)),
        end => end,
    }
}

pub(super) open spec fn source_step(h: Hir) -> spec_fn(Context) -> Option<Store> {
    |c: Context| source::behavior(h, c)
}

pub(super) open spec fn target_step(h: Hir, m: Mir) -> spec_fn(Context) -> Option<Store> {
    |c: Context| target::behavior(m, h.captures.len() as int, h.params.len() as int, c)
}

pub(super) open spec fn diverges(step: spec_fn(Context) -> Option<Store>, c: Context) -> bool {
    forall|n: nat| #[trigger] prefix(step, c, n) matches Some(s) && repeats(s)
}

proof fn restored(m: Mir, scope: Scope, c: Context, s: Store)
    requires includes(scope, m, c), repeats(s), target::valid_exit(m.facts.carried@, s)
    ensures includes(scope, m, advance(c, s))
{
    let next = advance(c, s);
    if scope is Typed {
        assert forall|i: int, h: History| 0 <= i < m.facts.answers.len() && h.len() > 0
            && applies(m.facts.answers[i], h.last()) implies
                matches_answer(#[trigger] m.facts.answers[i], #[trigger] (next.world.answer)(h)) by {
            assert((s.history + h).last() == h.last());
            assert(matches_answer(m.facts.answers[i], (c.world.answer)(s.history + h)));
        }
        assert(admits(&m.facts, next));
    }
}

pub(super) open spec fn recorded(list: Seq<Operator>, s: Store) -> bool {
    forall|i: int| 0 <= i < s.history.len() ==> covers(list, (#[trigger] s.history[i]).operator)
}

proof fn lockstep(h: Hir, m: Mir, scope: Scope, c: Context, list: Seq<Operator>, n: nat)
    requires refines(h, m, scope), assumes(h, m, scope, list), includes(scope, m, c)
    ensures
        prefix(source_step(h), c, n) matches Some(s) && recorded(list, s),
        prefix(source_step(h), c, n) == prefix(target_step(h, m), c, n),
    decreases n
{
    hide(source::behavior);
    hide(target::behavior);
    let s = source::behavior(h, c)->0;
    assert(recorded(list, s));
    if n > 0 && repeats(s) {
        restored(m, scope, c, s);
        let next = advance(c, s);
        lockstep(h, m, scope, next, list, (n - 1) as nat);
        let tail = prefix(source_step(h), next, (n - 1) as nat)->0;
        let result = prefix(source_step(h), c, n)->0;
        assert(result.history == s.history + tail.history);
        assert forall|i: int| 0 <= i < result.history.len() implies
            covers(list, (#[trigger] result.history[i]).operator) by {
            if i < s.history.len() { assert(result.history[i] == s.history[i]); }
            else { assert(result.history[i] == tail.history[i - s.history.len()]); }
        }
    }
}

pub(super) open spec fn agreement(h: Hir, m: Mir, scope: Scope, list: Seq<Operator>) -> bool {
    forall|c: Context| #[trigger] includes(scope, m, c) ==> {
        &&& diverges(source_step(h), c) == diverges(target_step(h, m), c)
        &&& forall|n: nat| {
            let result = #[trigger] prefix(source_step(h), c, n);
            &&& result == prefix(target_step(h, m), c, n)
            &&& result matches Some(s) && recorded(list, s)
        }
    }
}

pub(super) proof fn simulate(h: Hir, m: Mir, scope: Scope, list: Seq<Operator>)
    requires refines(h, m, scope), assumes(h, m, scope, list)
    ensures agreement(h, m, scope, list)
{
    assert forall|c: Context, n: nat| #[trigger] includes(scope, m, c) implies {
        let result = #[trigger] prefix(source_step(h), c, n);
        &&& result == prefix(target_step(h, m), c, n)
        &&& result matches Some(s) && recorded(list, s)
    } by {
        lockstep(h, m, scope, c, list, n);
    }
    assert forall|c: Context| #[trigger] includes(scope, m, c) implies
        diverges(source_step(h), c) == diverges(target_step(h, m), c) by {
        assert forall|n: nat| #[trigger] prefix(source_step(h), c, n) == prefix(target_step(h, m), c, n) by {
            lockstep(h, m, scope, c, list, n);
        }
        if diverges(source_step(h), c) {
            assert forall|n: nat| #[trigger] prefix(target_step(h, m), c, n) matches Some(s) && repeats(s) by {
                lockstep(h, m, scope, c, list, n);
            }
        }
    }
}

}
