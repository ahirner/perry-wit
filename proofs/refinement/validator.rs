use crate::data::{Hir, Mir, Operator, Verdict};
use crate::decision::generic;
use crate::normal::{Normal, Request, normalize, replay, requested};
use crate::source;
use crate::target::{self, Pc};
use crate::trace::{Inputs, World, evaluate, silent};
use vstd::prelude::*;

verus! {

pub open spec fn agrees(h: Hir, m: Mir, inputs: Inputs, world: World) -> bool {
    source::behavior(h, inputs, world) == target::behavior(m, inputs, world)
}

pub open spec fn refines(h: Hir, m: Mir) -> bool {
    &&& source::supported(h)
    &&& target::well_formed(m)
    &&& h.symbol == m.symbol
    &&& h.params.len() == m.inputs.len()
    &&& forall|inputs: Inputs, world: World| #[trigger] agrees(h, m, inputs, world)
}

// No execution performs an operation.
pub open spec fn quiet(h: Hir) -> bool {
    forall|inputs: Inputs, world: World| (#[trigger] source::behavior(h, inputs, world)).0.len() == 0
}

// Every operation that an execution performs is in the list.
pub open spec fn assumes(h: Hir, operators: Seq<Operator>) -> bool {
    forall|inputs: Inputs, world: World, k: int|
        0 <= k < source::behavior(h, inputs, world).0.len() ==>
            operators.contains(#[trigger] source::behavior(h, inputs, world).0[k].operator)
}

fn matched(a: &Vec<Request>, b: &Vec<Request>) -> (same: bool)
    ensures same == (a@ == b@)
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len() == b.len(), a@.take(i as int) == b@.take(i as int)
        decreases a.len() - i
    {
        if !a[i].same(&b[i]) {
            return false;
        }
        i += 1;
    }
    assert(a@.take(i as int) =~= a@ && b@.take(i as int) =~= b@);
    true
}

fn operators(requests: &Vec<Request>) -> (list: Vec<Operator>)
    ensures
        list.len() == requests.len(),
        forall|i: int| 0 <= i < list.len() ==> #[trigger] list[i] == requests[i].operator,
{
    let mut list = Vec::new();
    for i in 0..requests.len()
        invariant
            list.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] list[k] == requests[k].operator,
    {
        list.push(requests[i].operator);
    }
    list
}

pub fn validate(h: &Hir, m: &Mir) -> (verdict: Verdict)
    ensures
        verdict is Proven == (refines(*h, *m) && quiet(*h)),
        verdict matches Verdict::ProvenExcept(list) ==> refines(*h, *m) && assumes(*h, list@),
{
    let arity = h.params.len();
    if h.symbol != m.symbol || arity != m.inputs.len() { return Verdict::Rejected; }
    let Some(s) = source::interpret_hir(h) else { return Verdict::Rejected; };
    let Some(i) = s.output() else { return Verdict::Rejected; };
    let Some(t) = target::interpret_mir(m) else { return Verdict::Rejected; };
    let Pc::Returned(j) = t.pc else { return Verdict::Rejected; };
    if arity > usize::MAX - s.code.len() || arity > usize::MAX - t.code.len() || j >= t.code.len() {
        return Verdict::Rejected;
    }
    let Some(source) = normalize(&s.code, arity) else { return Verdict::Rejected; };
    let Some(target) = normalize(&t.code, arity) else { return Verdict::Rejected; };
    let (a, b) = (&source.forms[i], &target.forms[j]);
    proof {
        assert forall|inputs: Inputs, world: World| {
            let run = source.run(arity as int, inputs, world);
            #[trigger] source::behavior(*h, inputs, world) == (run.calls, run.env[i as int])
        } by { assert(evaluate(s.code@, inputs, world) == source.run(arity as int, inputs, world)); }
        assert forall|inputs: Inputs, world: World| {
            let run = target.run(arity as int, inputs, world);
            #[trigger] target::behavior(*m, inputs, world) == (run.calls, run.env[j as int])
        } by { assert(evaluate(t.code@, inputs, world) == target.run(arity as int, inputs, world)); }
        if refines(*h, *m) && quiet(*h) {
            let world: World = |calls| silent();
            if source.requests.len() > 0 {
                let inputs = source.observable(arity as int, world);
                assert(source::behavior(*h, inputs, world).0.len() == 0);
            }
            if target.requests.len() > 0 {
                let inputs = target.observable(arity as int, world);
                assert(agrees(*h, *m, inputs, world));
                assert(source::behavior(*h, inputs, world).0.len() == 0);
            }
            assert(source.requests@ =~= target.requests@);
            assert forall|inputs: Inputs| generic(inputs) implies
                #[trigger] a.eval(inputs) == b.eval(inputs) by {
                assert(agrees(*h, *m, inputs, world));
            }
            a.unique(*b, arity as int);
        }
    }
    if !a.same(b) || !matched(&source.requests, &target.requests) { return Verdict::Rejected; }
    proof {
        if source.requests.len() > 0 {
            let world: World = |calls| silent();
            let inputs = source.observable(arity as int, world);
        }
    }
    if source.requests.len() == 0 { return Verdict::Proven; }
    let list = operators(&source.requests);
    assert forall|inputs: Inputs, world: World, k: int|
        0 <= k < source::behavior(*h, inputs, world).0.len() implies
            list@.contains(#[trigger] source::behavior(*h, inputs, world).0[k].operator) by {
        requested(source.requests@, arity as int, inputs, world, k);
        let i = choose|i: int| 0 <= i < source.requests.len()
            && #[trigger] source.requests@[i].operator
                == source::behavior(*h, inputs, world).0[k].operator;
        assert(list@[i] == source.requests@[i].operator);
    }
    Verdict::ProvenExcept(list)
}

}
