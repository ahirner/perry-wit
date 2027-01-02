use crate::data::{Facts, Hir, Mir, Operator, Scope};
use crate::semantics::{Context, Data, History, Store, World, called, closed, decided};
use crate::structure::Value;
use crate::source;
use crate::state::State;
use crate::target;
use crate::facts::{admits, consistent};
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

pub(super) open spec fn includes(scope: Scope, m: Mir, c: Context) -> bool {
    match scope { Scope::Every => closed(c), Scope::Typed => admits(&m.facts, c) }
}

// One finite segment ends either at the header with its invariant restored,
// or at the same return or throw. Iteration composes these certificates.
pub(super) open spec fn refines(h: Hir, m: Mir, scope: Scope) -> bool {
    &&& h.symbol == m.symbol
    &&& forall|c: Context| includes(scope, m, c) ==> {
        &&& #[trigger] source::behavior(h, c) is Some
        &&& target::valid_exit(m.facts.carried@, source::behavior(h, c)->0)
        &&& target::behavior(m, h.captures.len() as int, h.params.len() as int, c) == source::behavior(h, c)
    }
}

// An unknown callee can turn out to be known code.
pub open spec fn covers(list: Seq<Operator>, operator: Operator) -> bool {
    list.contains(operator) || operator is Call && list.contains(Operator::Apply)
}

// Every operation that an execution performs is in the list.
pub(super) open spec fn assumes(h: Hir, m: Mir, scope: Scope, list: Seq<Operator>) -> bool {
    forall|c: Context, k: int| includes(scope, m, c) && (source::behavior(h, c) matches Some(s)
        && 0 <= k < s.history.len()) ==>
            covers(list, (#[trigger] source::behavior(h, c)->0.history[k]).operator)
}

spec fn lists(list: Seq<Operator>, nodes: Seq<Node>) -> bool {
    forall|i: int| 0 <= i < nodes.len() ==>
        ((#[trigger] nodes[i]) matches Node::Perform(operator, _, _) ==> list.contains(operator))
}

proof fn recorded(g: Terms, list: Seq<Operator>, i: Term, c: Context)
    requires g.valid(), i < g.count(), lists(list, g.nodes@)
    ensures forall|k: int| 0 <= k < g.at(i, c).calls().len() ==> covers(list, (#[trigger] g.at(i, c).calls()[k]).operator)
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

fn operators(g: &Terms) -> (list: Vec<Operator>)
    ensures lists(list@, g.nodes@)
{
    let mut list: Vec<Operator> = Vec::new();
    for i in 0..g.nodes.len()
        invariant lists(list@, g.nodes@.take(i as int))
    {
        // A read without an effect still has the meaning that both programs give it.
        if let Node::Perform(operator, _, _)
            | Node::Result(operator @ (Operator::Get(_) | Operator::Ready | Operator::Read), _, _) = g.nodes[i] {
            let ghost before = list@;
            list.push(operator);
            assert(list@[before.len() as int] == operator);
            assert forall|other: Operator| before.contains(other) implies #[trigger] list@.contains(other) by {
                let k = before.index_of(other);
                assert(list@[k] == other);
            }
        }
        assert forall|k: int| 0 <= k < i + 1 implies ((#[trigger] g.nodes@.take(i + 1)[k])
            matches Node::Perform(operator, _, _) ==> list@.contains(operator)) by {
            if k < i { assert(g.nodes@.take(i as int)[k] == g.nodes@[k]); }
        }
    }
    assert(g.nodes@.take(g.nodes.len() as int) =~= g.nodes@);
    list
}

fn compare(h: &Hir, m: &Mir, scope: Scope, g: &mut Terms) -> (out: Result<bool, Stop>)
    requires
        old(g).valid(), old(g).facts.carried@ == m.facts.carried@,
        forall|c: Context| #[trigger] admits(old(g).facts, c) == includes(scope, *m, c),
    ensures
        final(g).valid(),
        out matches Ok(same) && same ==> refines(*h, *m, scope)
            && forall|list: Seq<Operator>| lists(list, final(g).nodes@) ==> #[trigger] assumes(*h, *m, scope, list),
{
    let source = source::execute(h, g)?;
    let ghost middle = *g;
    let target = target::execute(m, h.captures.len(), h.params.len(), g)?;
    if source.live != TRUE || target.live != TRUE { return Err(Stop::Unsupported); }
    let same = h.symbol == m.symbol && source.history == target.history && source.values[0] == target.values[0]
        && source.values[1] == target.values[1];
    if same {
        proof {
            assert(source.values@ =~= target.values@);
            assert forall|c: Context| includes(scope, *m, c) implies {
                &&& #[trigger] source::behavior(*h, c) == Some(source.at(*g, c))
                &&& target::valid_exit(m.facts.carried@, source.at(*g, c))
                &&& target::behavior(*m, h.captures.len() as int, h.params.len() as int, c) == Some(source.at(*g, c))
            } by {
                assert(source.reached(middle, c));
                assert(target.reached(*g, c));
                assert(source.at(*g, c) == target.at(*g, c));
            }
            assert forall|list: Seq<Operator>| lists(list, g.nodes@) implies #[trigger] assumes(*h, *m, scope, list) by {
                assert forall|c: Context, k: int| includes(scope, *m, c) && (source::behavior(*h, c) matches Some(s)
                    && 0 <= k < s.history.len()) implies
                        covers(list, (#[trigger] source::behavior(*h, c)->0.history[k]).operator) by {
                    recorded(*g, list, source.history, c);
                }
            }
        }
    }
    Ok(same)
}

pub(super) open spec fn proven(h: Hir, m: Mir, scope: Scope, list: Seq<Operator>) -> bool {
    &&& refines(h, m, scope) && assumes(h, m, scope, list)
    &&& crate::iteration::agreement(h, m, scope, list)
    &&& exists|c: Context| includes(scope, m, c)
}

pub(super) open spec fn holds(h: Hir, m: Mir, verdict: Verdict) -> bool {
    match verdict {
        Verdict::Proven(scope) => proven(h, m, scope, Seq::empty()),
        Verdict::ProvenExcept(scope, list) => proven(h, m, scope, list@),
        _ => true,
    }
}

fn attempt(h: &Hir, m: &Mir, scope: Scope, facts: &Facts, budget: usize) -> (verdict: Verdict)
    requires
        facts.carried@ == m.facts.carried@,
        forall|c: Context| #[trigger] admits(facts, c) == includes(scope, *m, c),
        exists|c: Context| includes(scope, *m, c),
    ensures holds(*h, *m, verdict)
{
    let mut g = Terms::new(facts, budget);
    match compare(h, m, scope, &mut g) {
        Err(Stop::Unsupported | Stop::Shared(_)) => Verdict::Unsupported,
        Err(Stop::Budget) => Verdict::OutOfBudget,
        Ok(false) => Verdict::Different,
        Ok(true) => {
            let list = operators(&g);
            proof { crate::iteration::simulate(*h, *m, scope, list@); }
            if list.len() == 0 {
                assert(list@ =~= Seq::empty());
                Verdict::Proven(scope)
            } else { Verdict::ProvenExcept(scope, list) }
        },
    }
}

// A nonempty header needs the typed invariant even on the first transfer.
pub(super) fn validate(h: &Hir, m: &Mir, budget: usize) -> (verdict: Verdict)
    ensures holds(*h, *m, verdict)
{
    let none = Facts { carried: Vec::new(), inputs: Vec::new(), answers: Vec::new() };
    proof {
        let world = World {
            control: crate::facts::initial(Seq::empty()),
            base: 0,
            exception: |_: History| None,
            answer: |_: History| Value::End,
            filled: |_: crate::data::Leaf| false,
        };
        let inputs: spec_fn(int) -> Data = |i: int| Value::End;
        assert(includes(Scope::Every, *m, Context { inputs, world }));
    }
    if m.facts.carried.is_empty() {
        assert(none.carried@ =~= m.facts.carried@);
        let verdict = attempt(h, m, Scope::Every, &none, budget);
        if !matches!(verdict, Verdict::Different | Verdict::OutOfBudget) { return verdict; }
    }
    if !consistent(&m.facts) { return Verdict::Unsupported; }
    assert(exists|c: Context| includes(Scope::Typed, *m, c)) by {
        let c = choose|c: Context| admits(&m.facts, c);
        assert(includes(Scope::Typed, *m, c));
    }
    attempt(h, m, Scope::Typed, &m.facts, budget)
}

}
