use crate::cuts::{Cut, Plan, fills};
use crate::data::{Answer, Facts, Hir, Mir, Operator, Scope};
use crate::facts::{Premises, admits, consistent};
use crate::machine::{At, Machine, bound, rests, run, turn};
use crate::semantics::*;
use crate::source::{self, Completion, Way, round};
use crate::state::State;
use crate::structure::Value;
use crate::target::{self, Target, landed, opens};
use crate::terms::*;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants, State::lasts, State::keeps};

pub enum Verdict {
    Unsupported,
    OutOfBudget,
    Different,
    Proven(Scope),
    // The proof assumes that these operations mean the same in source and target.
    ProvenExcept(Scope, Vec<Operator>),
}

pub open spec fn includes(scope: Scope, m: Mir, c: Context) -> bool {
    match scope { Scope::Every => closed(c), Scope::Typed => admits(m.facts.premises(), c) }
}

// Both programs left with the same result, or both run a loop again. They performed the same
// operations in the same order.
pub open spec fn agree(done: Completion<Store>, at: At) -> bool {
    match (done, at) {
        (Completion::Left(a), At::Left(b)) => a == b,
        (Completion::Again(_, a), At::Jump(_, b)) => a.history == b.history,
        _ => false,
    }
}

// The programs agree after every number of rounds. Either both leave in the same round, or
// neither ever leaves. Nothing tells which.
pub open spec fn refines(h: Hir, m: Mir, scope: Scope) -> bool {
    &&& h.symbol == m.symbol && bound(m, h.params.len() as int)
    &&& forall|c: Context, n: nat| includes(scope, m, c) ==>
        agree(#[trigger] source::turn(h, c, n), turn(m, h.captures.len() as int, c, n).at)
}

// An unknown callee can turn out to be known code.
pub open spec fn covers(list: Seq<Operator>, operator: Operator) -> bool {
    list.contains(operator) || operator is Call && list.contains(Operator::Apply)
}

pub open spec fn trail(done: Completion<Store>) -> History {
    match done {
        Completion::Next(s) | Completion::Left(s) | Completion::Broke(_, s) | Completion::Again(_, s) => s.history,
        Completion::Stuck => Seq::empty(),
    }
}

// Whether the list covers what happened since.
pub open spec fn relies(list: Seq<Operator>, before: History, h: History) -> bool {
    forall|k: int| 0 <= k < h.len() ==> covers(list, (#[trigger] h[k]).operator) || k < before.len() && h[k] == before[k]
}

// Every operation that an execution performs is in the list.
pub open spec fn assumes(h: Hir, m: Mir, scope: Scope, list: Seq<Operator>) -> bool {
    forall|c: Context, n: nat| includes(scope, m, c) ==> relies(list, c.before, trail(#[trigger] source::turn(h, c, n)))
}

spec fn lists(list: Seq<Operator>, nodes: Seq<Node>) -> bool {
    forall|i: int| 0 <= i < nodes.len() ==>
        ((#[trigger] nodes[i]) matches Node::Perform(operator, _, _) ==> list.contains(operator))
}

proof fn recorded(g: Terms, list: Seq<Operator>, i: Term, c: Context)
    requires g.valid(), i < g.count(), lists(list, g.nodes@)
    ensures relies(list, c.before, g.at(i, c).calls())
    decreases i
{
    hide(decided);
    g.unfolds(i);
    match g.nodes@[i as int] {
        Node::Choose(_, a, b) => {
            recorded(g, list, a, c);
            recorded(g, list, b, c);
        },
        Node::Perform(operator, _, h) => {
            recorded(g, list, h, c);
            assert(list.contains(operator));
        },
        _ => {},
    }
}

spec fn includes_all(list: Seq<Operator>, more: Seq<Operator>) -> bool {
    forall|operator: Operator| #[trigger] list.contains(operator) ==> more.contains(operator)
}

fn push(list: &mut Vec<Operator>, operator: Operator)
    ensures includes_all(old(list)@, final(list)@), final(list)@.contains(operator)
{
    let ghost before = list@;
    list.push(operator);
    assert(list@[before.len() as int] == operator);
    assert forall|other: Operator| before.contains(other) implies #[trigger] list@.contains(other) by {
        let k = before.index_of(other);
        assert(list@[k] == other);
    }
}

fn operators(g: &Terms, list: &mut Vec<Operator>)
    ensures lists(final(list)@, g.nodes@), includes_all(old(list)@, final(list)@)
{
    for i in 0..g.nodes.len()
        invariant lists(list@, g.nodes@.take(i as int)), includes_all(old(list)@, list@)
    {
        // A read without an effect still has the meaning that both programs give it.
        if let Node::Perform(operator, _, _)
            | Node::Result(operator @ (Operator::Get(_) | Operator::Ready | Operator::Read), _, _) = g.nodes[i] {
            push(list, operator);
        }
        assert forall|k: int| 0 <= k < i + 1 implies ((#[trigger] g.nodes@.take(i + 1)[k])
            matches Node::Perform(operator, _, _) ==> list@.contains(operator)) by {
            if k < i { assert(g.nodes@.take(i as int)[k] == g.nodes@[k]); }
        }
    }
    assert(g.nodes@.take(g.nodes.len() as int) =~= g.nodes@);
}

// Whether the function left with the same result, or the same loop runs again with values that
// satisfy one of the cuts.
spec fn settled(cuts: Seq<Cut>, answers: &Vec<Answer>, world: World, done: Completion<Store>, m: Machine) -> bool {
    match done {
        Completion::Left(s) => m.at == At::Left(s),
        Completion::Again(label, s) => exists|k: int, next: Context| 0 <= k < cuts.len() && cuts[k].label == label
            && #[trigger] cuts[k].lands(m.cells, m, next) && next.world == world
            && admits(cuts[k].premises(answers), next) && s == fills(cuts[k].store@, next),
        _ => false,
    }
}

spec fn steps(h: Hir, m: Mir, from: Option<&Cut>, cuts: Seq<Cut>, facts: Premises, list: Seq<Operator>) -> bool {
    forall|start: Machine, c: Context| admits(facts, c) && #[trigger] opens(m, from, h.captures.len() as int, start, c) ==> {
        &&& settled(cuts, facts.answers, c.world, round(h, from, c), run(m.body@, start, c.world))
        &&& relies(list, c.before, trail(round(h, from, c)))
    }
}

proof fn steps_more(h: Hir, m: Mir, from: Option<&Cut>, cuts: Seq<Cut>, facts: Premises, list: Seq<Operator>, more: Seq<Operator>)
    requires steps(h, m, from, cuts, facts, list), includes_all(list, more)
    ensures steps(h, m, from, cuts, facts, more)
{
    assert forall|start: Machine, c: Context| admits(facts, c) && #[trigger] opens(m, from, h.captures.len() as int, start, c) implies
        relies(more, c.before, trail(round(h, from, c))) by {
        let calls = trail(round(h, from, c));
        assert forall|k: int| 0 <= k < calls.len() implies
            covers(more, (#[trigger] calls[k]).operator) || k < c.before.len() && calls[k] == c.before[k] by {}
    }
}

fn cut_of(cuts: &Vec<Cut>, label: usize) -> (out: Option<usize>)
    ensures out matches Some(k) ==> k < cuts.len() && cuts[k as int].label == label
{
    for k in 0..cuts.len() {
        if cuts[k].label == label { return Some(k); }
    }
    None
}

// The same loop runs again in the target, and a cut describes what both hold.
fn repeats(g: &mut Terms, cuts: &Vec<Cut>, label: usize, s: &State, target: &mut Target) -> (out: Result<bool, Stop>)
    requires old(g).valid(), old(target).known(*old(g)), s.known(*old(g))
    ensures
        final(g).extends(*old(g)),
        out matches Ok(same) && same ==> final(target).known(*final(g)) && forall|m: Machine, c: Context|
            admits(old(g).facts, c) && #[trigger] old(target).tracks(*old(g), m, c) ==> final(target).tracks(*final(g), m, c)
                && (s.reached(*old(g), c) ==>
                    settled(cuts@, old(g).facts.answers, c.world, Completion::Again(label, s.at(*old(g), c)), m)),
{
    let k = cut_of(cuts, label).ok_or(Stop::Unsupported)?;
    let live = target.land(g, &cuts[k], Some(s))?;
    assert forall|m: Machine, c: Context| live is Some && admits(old(g).facts, c)
        && #[trigger] old(target).tracks(*old(g), m, c) && s.reached(*old(g), c) implies
        settled(cuts@, old(g).facts.answers, c.world, Completion::Again(label, s.at(*old(g), c)), m) by {
        assert(landed(cuts[k as int], Some(s), *old(g), m, c));
    }
    Ok(live.is_some())
}

fn compare(h: &Hir, m: &Mir, from: Option<&Cut>, cuts: &Vec<Cut>, g: &mut Terms) -> (out: Result<bool, Stop>)
    requires old(g).valid()
    ensures
        final(g).valid(),
        out matches Ok(same) && same ==> forall|list: Seq<Operator>| #[trigger] lists(list, final(g).nodes@) ==>
            steps(*h, *m, from, cuts@, old(g).facts, list),
{
    hide(settled);
    let (left, paths) = source::execute(h, from, g)?;
    let ghost first = *g;
    let mut target = target::execute(m, from, h.captures.len(), g)?;
    let ghost second = *g;
    proof { source::still_tells(paths@, second, first); }
    if !target.leaves(g, &left)? { return Ok(false); }
    let mut covered = left.live;
    let ghost captures = h.captures.len() as int;
    assert forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opens(*m, from, captures, start, c)
        && left.reached(*g, c) implies
            settled(cuts@, old(g).facts.answers, c.world, round(*h, from, c), run(m.body@, start, c.world)) by {
        assert(left.reached(first, c));
        reveal(settled);
    }
    for i in 0..paths.len()
        invariant
            old(g).valid(), g.extends(second), second.extends(first), first.extends(*old(g)), target.known(*g), covered < g.count(), left.known(first),
            source::mapped(paths@, second), captures == h.captures.len(),
            forall|c: Context| #[trigger] admits(old(g).facts, c) ==> source::tells(paths@, second, c, true, round(*h, from, c)),
            forall|c: Context| admits(old(g).facts, c) && #[trigger] g.holds(covered, c) ==> left.reached(first, c)
                || exists|j: int| 0 <= j < i && (#[trigger] paths[j]).state.reached(second, c),
            forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opens(*m, from, captures, start, c) ==>
                target.tracks(*g, run(m.body@, start, c.world), c)
                && (g.holds(covered, c) ==>
                    settled(cuts@, old(g).facts.answers, c.world, round(*h, from, c), run(m.body@, start, c.world))),
    {
        let path = &paths[i];
        if path.state.live == FALSE { continue; }
        let Way::Again(label) = path.way else { return Err(Stop::Unsupported); };
        let ghost (table, before) = (*g, covered);
        if !repeats(g, cuts, label, &path.state, &mut target)? { return Ok(false); }
        let ghost middle = *g;
        covered = g.choose(covered, TRUE, path.state.live)?;
        proof { target.persists(*g, middle); }
        assert forall|c: Context| admits(old(g).facts, c) && #[trigger] g.holds(covered, c) implies left.reached(first, c)
            || exists|j: int| 0 <= j < i + 1 && (#[trigger] paths[j]).state.reached(second, c) by {
            if !table.holds(before, c) { assert(paths[i as int].state.reached(second, c)); }
        }
        assert forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opens(*m, from, captures, start, c)
            && g.holds(covered, c) implies
                settled(cuts@, old(g).facts.answers, c.world, round(*h, from, c), run(m.body@, start, c.world)) by {
            if !table.holds(before, c) {
                assert(paths[i as int].state.reached(second, c));
                assert(round(*h, from, c) == paths[i as int].completion(second, c));
                assert(path.state.at(table, c) == path.state.at(second, c));
            }
        }
    }
    if covered != TRUE { return Err(Stop::Unsupported); }
    assert forall|list: Seq<Operator>| #[trigger] lists(list, g.nodes@) implies
        steps(*h, *m, from, cuts@, old(g).facts, list) by {
        assert forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opens(*m, from, captures, start, c) implies
            relies(list, c.before, trail(round(*h, from, c))) by {
            assert(g.holds(covered, c));
            if left.reached(first, c) { recorded(*g, list, left.history, c); } else {
                let j = choose|j: int| 0 <= j < paths.len() && (#[trigger] paths[j]).state.reached(second, c);
                assert(round(*h, from, c) == paths[j].completion(second, c));
                recorded(*g, list, paths[j].state.history, c);
            }
        }
    }
    Ok(true)
}

// The entry and every cut start a round that settles, so every round does.
proof fn rounds(h: Hir, m: Mir, cuts: Seq<Cut>, facts: Premises, list: Seq<Operator>, c: Context, n: nat)
    requires
        admits(facts, c), steps(h, m, None, cuts, facts, list),
        forall|k: int| #![trigger cuts[k]] 0 <= k < cuts.len() ==> steps(h, m, Some(&cuts[k]), cuts, cuts[k].premises(facts.answers), list),
    ensures
        ({
            let (done, state) = (source::turn(h, c, n), turn(m, h.captures.len() as int, c, n));
            &&& settled(cuts, facts.answers, c.world, done, state) && state.cells == cells(m.private@)
            &&& agree(done, state.at) && relies(list, c.before, trail(done))
        }),
    decreases n
{
    let captures = h.captures.len() as int;
    if n == 0 {
        let start = crate::machine::begin(m.args@, m.private@, captures, c);
        assert(opens(m, None, captures, start, c));
        rests(m.body@, start, c.world);
    } else {
        rounds(h, m, cuts, facts, list, c, (n - 1) as nat);
        let (done, state) = (source::turn(h, c, (n - 1) as nat), turn(m, captures, c, (n - 1) as nat));
        rests(m.body@, state.again(), c.world);
        if let Completion::Again(label, s) = done {
            let (k, next) = choose|k: int, next: Context| 0 <= k < cuts.len() && cuts[k].label == label
                && #[trigger] cuts[k].lands(state.cells, state, next) && next.world == c.world
                && admits(cuts[k].premises(facts.answers), next) && s == fills(cuts[k].store@, next);
            assert(steps(h, m, Some(&cuts[k]), cuts, cuts[k].premises(facts.answers), list));
            assert(opens(m, Some(&cuts[k]), captures, state, next));
            assert(source::turn(h, c, n) == round(h, Some(&cuts[k]), next));
            let calls = trail(source::turn(h, c, n));
            assert forall|i: int| 0 <= i < calls.len() implies
                covers(list, (#[trigger] calls[i]).operator) || i < c.before.len() && calls[i] == c.before[i] by {
                if !covers(list, calls[i].operator) { assert(calls[i] == s.history[i]); }
            }
        }
    }
}

pub open spec fn proven(h: Hir, m: Mir, scope: Scope, list: Seq<Operator>) -> bool {
    &&& refines(h, m, scope) && assumes(h, m, scope, list)
    &&& exists|c: Context| includes(scope, m, c)
}

pub open spec fn holds(h: Hir, m: Mir, verdict: Verdict) -> bool {
    match verdict {
        Verdict::Proven(scope) => proven(h, m, scope, Seq::empty()),
        Verdict::ProvenExcept(scope, list) => proven(h, m, scope, list@),
        _ => true,
    }
}

// A comparison also converts its operands, but only the target spells that out.
fn converts(g: &Terms) -> bool {
    let mut i = 0;
    while i < g.nodes.len()
        decreases g.nodes.len() - i
    {
        if matches!(g.nodes[i], Node::Perform(Operator::ToNumber, _, _)) { return true; }
        i += 1;
    }
    false
}

fn check(h: &Hir, m: &Mir, from: Option<&Cut>, cuts: &Vec<Cut>, facts: Premises, budget: usize, list: &mut Vec<Operator>)
    -> (out: Result<bool, Stop>)
    ensures
        includes_all(old(list)@, final(list)@),
        out matches Ok(same) && same ==> steps(*h, *m, from, cuts@, facts, final(list)@),
{
    let mut g = Terms::new(facts, budget);
    let same = compare(h, m, from, cuts, &mut g)?;
    if !same && converts(&g) { return Err(Stop::Unsupported); }
    operators(&g, list);
    Ok(same)
}

fn compare_rounds(h: &Hir, m: &Mir, cuts: &Vec<Cut>, facts: Premises, budget: usize) -> (out: Result<Option<Vec<Operator>>, Stop>)
    ensures
        out matches Ok(Some(list)) ==> steps(*h, *m, None, cuts@, facts, list@) && forall|k: int| #![trigger cuts[k]] 0 <= k < cuts.len() ==>
            steps(*h, *m, Some(&cuts[k]), cuts@, cuts[k].premises(facts.answers), list@),
{
    let mut list = Vec::new();
    if !check(h, m, None, cuts, facts, budget, &mut list)? { return Ok(None); }
    for i in 0..cuts.len()
        invariant
            steps(*h, *m, None, cuts@, facts, list@),
            forall|k: int| #![trigger cuts[k]] 0 <= k < i ==>
                steps(*h, *m, Some(&cuts[k]), cuts@, cuts[k].premises(facts.answers), list@),
    {
        let ghost before = list@;
        if !check(h, m, Some(&cuts[i]), cuts, cuts[i].premises(facts.answers), budget, &mut list)? { return Ok(None); }
        proof {
            steps_more(*h, *m, None, cuts@, facts, before, list@);
            assert forall|k: int| #![trigger cuts[k]] 0 <= k < i + 1 implies
                steps(*h, *m, Some(&cuts[k]), cuts@, cuts[k].premises(facts.answers), list@) by {
                if k < i { steps_more(*h, *m, Some(&cuts[k]), cuts@, cuts[k].premises(facts.answers), before, list@); }
            }
        }
    }
    Ok(Some(list))
}

fn attempt(h: &Hir, m: &Mir, scope: Scope, cuts: &Vec<Cut>, facts: Premises, budget: usize) -> (verdict: Verdict)
    requires
        forall|c: Context| #[trigger] admits(facts, c) == includes(scope, *m, c),
        exists|c: Context| includes(scope, *m, c),
    ensures holds(*h, *m, verdict)
{
    if h.symbol != m.symbol { return Verdict::Different; }
    if !target::binds(m, h.params.len()) { return Verdict::Unsupported; }
    match compare_rounds(h, m, cuts, facts, budget) {
        Err(Stop::Unsupported | Stop::Shared(_)) => Verdict::Unsupported,
        Err(Stop::Budget) => Verdict::OutOfBudget,
        Ok(None) => Verdict::Different,
        Ok(Some(list)) => {
            assert forall|c: Context, n: nat| includes(scope, *m, c) implies
                agree(#[trigger] source::turn(*h, c, n), turn(*m, h.captures.len() as int, c, n).at)
                    && relies(list@, c.before, trail(source::turn(*h, c, n))) by {
                rounds(*h, *m, cuts@, facts, list@, c, n);
            }
            if list.len() == 0 {
                assert(list@ =~= Seq::empty());
                Verdict::Proven(scope)
            } else { Verdict::ProvenExcept(scope, list) }
        },
    }
}

// A proof relies on the types of the target only if there is none without them.
pub fn validate(h: &Hir, m: &Mir, plan: &Plan, budget: usize) -> (verdict: Verdict)
    ensures holds(*h, *m, verdict)
{
    let none = Facts { inputs: Vec::new(), answers: Vec::new() };
    proof {
        let world = World { exception: |_: History| None, answer: |h: History| Value::End, filled: |leaf: crate::data::Leaf| false };
        let inputs: spec_fn(int) -> Data = |i: int| Value::End;
        assert(includes(Scope::Every, *m, Context { inputs, before: Seq::empty(), world }));
    }
    let verdict = attempt(h, m, Scope::Every, &plan.every, none.premises(), budget);
    if matches!(verdict, Verdict::Proven(_) | Verdict::ProvenExcept(_, _)) { return verdict; }
    if !consistent(m.facts.premises()) { return Verdict::Unsupported; }
    assert(exists|c: Context| includes(Scope::Typed, *m, c)) by {
        let c = choose|c: Context| admits(m.facts.premises(), c);
        assert(includes(Scope::Typed, *m, c));
    }
    attempt(h, m, Scope::Typed, &plan.typed, m.facts.premises(), budget)
}

}
