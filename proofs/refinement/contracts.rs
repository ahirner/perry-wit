//! Check what is known of a term against the contract of the value that it stands for.
use crate::data::{Contract, Kind, Operator};
use crate::facts::{admits, applies, matches_answer, satisfies};
use crate::semantics::*;
use crate::structure::Value;
use crate::terms::*;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants};

pub fn sufficient(got: Option<Kind>, need: Option<Kind>) -> (ok: bool)
    ensures ok ==> forall|x: Data| #[trigger] fits(got, x) ==> fits(need, x)
{
    match (got, need) {
        (_, None) | (Some(Kind::Record(_)), Some(Kind::AnyRecord)) => true,
        (Some(Kind::Bare(f, _)), Some(Kind::Function(g))) => f == g,
        _ => got == need,
    }
}

pub fn slot_fits(g: &Terms, env: Term, i: usize, need: Option<Kind>) -> (ok: bool)
    requires g.valid(), env < g.count()
    ensures ok ==> forall|c: Context| admits(g.facts, c) ==>
        fits(need, (#[trigger] g.value(env, c)).lookup(i as nat))
    decreases env
{
    if let Ok(value) = g.part(env, i) {
        return sufficient(g.kind(value), need);
    }
    proof { g.unfolds(env); }
    let Node::Environment(f) = g.nodes[env] else { return false; };
    capture_fits(g, f, i, need)
}

fn capture_fits(g: &Terms, f: Term, i: usize, need: Option<Kind>) -> (ok: bool)
    requires g.valid(), f < g.count()
    ensures ok ==> forall|c: Context| admits(g.facts, c) ==>
        fits(need, environment(#[trigger] g.value(f, c)).lookup(i as nat))
    decreases f
{
    proof { g.unfolds(f); }
    if let Node::Result(Operator::Closure(_), env, _) = g.nodes[f] {
        if !slot_fits(g, env, i, need) { return false; }
        assert forall|c: Context| admits(g.facts, c) implies
            fits(need, environment(#[trigger] g.value(f, c)).lookup(i as nat)) by {
            reveal_with_fuel(Value::lookup, 3);
            assert(environment(g.value(f, c)) == g.value(env, c));
        }
        return true;
    }
    if let Node::Input(k) = g.nodes[f] {
        if k >= g.facts.inputs.len() { return false; }
        let kinds = &g.facts.inputs[k].captures;
        if i >= kinds.len() || !sufficient(kinds[i], need) { return false; }
        assert forall|c: Context| admits(g.facts, c) implies
            fits(need, environment(#[trigger] g.value(f, c)).lookup(i as nat)) by {
            assert(satisfies(g.facts.inputs[k as int], (c.inputs)(k as int)));
            assert(fits(kinds[i as int], environment((c.inputs)(k as int)).lookup(i as nat)));
        }
        return true;
    }
    if let Node::Choose(_, a, b) = g.nodes[f] {
        return capture_fits(g, a, i, need) && capture_fits(g, b, i, need);
    }
    let Node::Result(op, x, h) = g.nodes[f] else { return false; };
    if !matches!(op, Operator::Call(_) | Operator::Get(_) | Operator::Read) { return false; }
    for j in 0..g.facts.answers.len()
        invariant g.valid(), f < g.count(), x < f,
            g.nodes[f as int] == Node::Result(op, x, h), op is Call || op is Get || op is Read
    {
        let a = &g.facts.answers[j];
        if i < a.captures.len() && sufficient(a.captures[i], need) && g.applies(a, op, x) {
            proof {
                g.unfolds(f);
                assert forall|c: Context| admits(g.facts, c) implies
                    fits(need, environment(#[trigger] g.value(f, c)).lookup(i as nat)) by {
                    let calls = g.at(h, c).calls().push(called(op, g.value(x, c)));
                    assert(applies(*a, calls.last()));
                    assert(matches_answer(*a, (c.world.answer)(calls)));
                    assert(g.value(f, c) == (c.world.answer)(calls));
                    assert(fits(a.captures[i as int], environment(g.value(f, c)).lookup(i as nat)));
                }
            }
            return true;
        }
    }
    false
}

pub fn check_value(g: &Terms, contract: &Contract, value: Term) -> (ok: bool)
    requires g.valid(), value < g.count()
    ensures ok ==> forall|c: Context| admits(g.facts, c) ==> satisfies(*contract, #[trigger] g.value(value, c))
{
    if !sufficient(g.kind(value), contract.kind) { return false; }
    for i in 0..contract.captures.len()
        invariant g.valid(), value < g.count(),
            forall|c: Context, k: int| admits(g.facts, c) && 0 <= k < i ==>
                fits(#[trigger] contract.captures[k], environment(#[trigger] g.value(value, c)).lookup(k as nat))
    {
        if !capture_fits(g, value, i, contract.captures[i]) { return false; }
    }
    true
}

}
