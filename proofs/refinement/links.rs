//! Check contracts at the actual SSA use, before stepping the target machine.
use crate::data::{Contract, Facts, Kind, Mir, MirOp, Operator};
use crate::semantics::*;
use crate::structure::Value;
use crate::target::{Values, begin, run};
use crate::terms::*;
use crate::facts::{admits, applies, disjoint, matches_answer, satisfies};
use vstd::prelude::*;

verus! {

broadcast use {
    Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants,
};

pub(super) open spec fn argument(row: Data, captures: usize, i: int) -> Data {
    if i < captures { row.lookup(0).lookup(i as nat) }
    else { row.lookup((i - captures + 1) as nat) }
}

pub(super) open spec fn accepts(m: Mir, row: Data) -> bool {
    forall|i: int| 0 <= i < m.facts.inputs.len() ==>
        satisfies(#[trigger] m.facts.inputs[i], argument(row, m.captures, i))
}

pub(super) open spec fn output(m: Mir, x: Data) -> bool {
    satisfies(m.result, x)
}

pub(super) open spec fn supplies(caller: Facts, m: Mir, row: Data) -> bool {
    forall|i: int, x: Data| 0 <= i < caller.answers.len()
        && applies(#[trigger] caller.answers[i], called(Operator::Call(m.symbol), row))
        && #[trigger] output(m, x) ==> matches_answer(caller.answers[i], x)
}

// The host observes the actual returned value. Only a MIR caller can
// depend on an inferred result contract.
pub(super) open spec fn callee(module: Seq<Mir>, f: Mir) -> bool {
    exists|j: int, i: int| 0 <= j < module.len() && 0 <= i < module[j].body.len()
        && (#[trigger] module[j].body[i] matches MirOp::Invoke(_, _, _, id, _)
            && id == f.instance)
}

pub(super) fn called_in(module: &Vec<Mir>, f: &Mir) -> (yes: bool)
    ensures callee(module@, *f) ==> yes
{
    for j in 0..module.len()
        invariant forall|k: int, i: int| 0 <= k < j && 0 <= i < module[k].body.len() ==>
            (#[trigger] module[k].body[i] matches MirOp::Invoke(_, _, _, id, _)
                ==> id != f.instance)
    {
        let body = &module[j].body;
        for i in 0..body.len()
            invariant forall|k: int| 0 <= k < i ==>
                (#[trigger] body[k] matches MirOp::Invoke(_, _, _, id, _) ==> id != f.instance)
        {
            if let MirOp::Invoke(_, _, _, id, _) = &body[i] {
                if *id == f.instance { return true; }
            }
        }
    }
    false
}

pub(super) open spec fn site(module: Seq<Mir>, f: Mir, op: MirOp, values: Values) -> bool {
    match op {
        MirOp::Invoke(_, code, x, instance, _) => {
            &&& values.contains_key(x) && public(values[x])
            &&& exists|j: int| 0 <= j < module.len() && (#[trigger] module[j]).instance == instance
                && module[j].symbol == code && accepts(module[j], values[x]) && supplies(f.facts, module[j], values[x])
        },
        MirOp::Operate(_, Operator::Apply | Operator::Call(_), _) => false,
        MirOp::Return(x) => values.contains_key(x) && (callee(module, f) ==> output(f, values[x])),
        _ => true,
    }
}

pub(super) open spec fn prefix(module: Seq<Mir>, f: Mir, c: Context, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> {
        let state = run(f.body@.take(i), begin(f.args@, f.private@, f.captures as int, c), c.world);
        state.at is Running ==> site(module, f, #[trigger] f.body[i], state.values)
    }
}

pub(super) open spec fn safe(module: Seq<Mir>, f: Mir) -> bool {
    forall|c: Context| #[trigger] admits(&f.facts, c) ==> prefix(module, f, c, f.body.len() as int)
}

fn sufficient(got: Option<Kind>, need: Option<Kind>) -> (ok: bool)
    ensures ok ==> forall|x: Data| #[trigger] fits(got, x) ==> fits(need, x)
{
    need.is_none() || got == need || matches!((got, need),
        (Some(Kind::Record(_)), Some(Kind::AnyRecord)))
}

fn slot_fits(g: &Terms, env: Term, i: usize, need: Option<Kind>) -> (ok: bool)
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

pub(super) fn check_value(g: &Terms, contract: &Contract, value: Term) -> (ok: bool)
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

fn arguments(g: &Terms, m: &Mir, row: Term) -> (ok: bool)
    requires g.valid(), row < g.count()
    ensures ok ==> forall|c: Context| admits(g.facts, c) ==> accepts(*m, #[trigger] g.value(row, c))
{
    for i in 0..m.facts.inputs.len()
        invariant g.valid(), row < g.count(),
            forall|c: Context, k: int| admits(g.facts, c) && 0 <= k < i ==>
                satisfies(#[trigger] m.facts.inputs[k], argument(#[trigger] g.value(row, c), m.captures, k))
    {
        let fact = &m.facts.inputs[i];
        if fact.kind.is_none() && fact.captures.is_empty() { continue; }
        if i < m.captures {
            let Ok(env) = g.part(row, 0) else { return false; };
            if let Ok(value) = g.part(env, i) {
                if !check_value(g, fact, value) { return false; }
            } else if !fact.captures.is_empty() || !slot_fits(g, env, i, fact.kind) { return false; }
        } else {
            let Ok(value) = g.part(row, i - m.captures + 1) else { return false; };
            if !check_value(g, fact, value) { return false; }
        }
    }
    true
}

// Two specializations of the same declaration can have different answers.
// Ignore a conditional answer only if an actual operand excludes it.
fn excluded(g: &Terms, a: &crate::data::Answer, op: Operator, row: Term) -> (yes: bool)
    requires g.valid(), row < g.count(), op is Call
    ensures yes ==> forall|c: Context| admits(g.facts, c) ==>
        !applies(*a, called(op, #[trigger] g.value(row, c)))
{
    if a.operator != op { return true; }
    for i in 0..a.operands.len()
        invariant g.valid(), row < g.count(), op is Call
    {
        let operand = a.operands[i];
        let Ok(value) = g.part(row, operand.name) else { continue; };
        let Some(kind) = g.kind(value) else { continue; };
        if !matches!(kind, Kind::Undefined) && disjoint(kind, operand.kind) {
            assert forall|c: Context| admits(g.facts, c) implies
                !applies(*a, called(op, #[trigger] g.value(row, c))) by {
                reveal_with_fuel(Value::lookup, 2);
                let r = g.value(row, c);
                let name = operand.name as nat;
                assert(fits(Some(kind), r.lookup(name)));
                if let Value::Field(slot, _, args) = r {
                    if slot != name { keeps_present(*args, name); }
                }
                assert(called(op, r).operand.lookup(name) == r.lookup(name));
                assert(!fits(Some(a.operands[i as int].kind), called(op, r).operand.lookup(name)));
            }
            return true;
        }
    }
    false
}

fn answers(g: &Terms, m: &Mir, row: Term) -> (ok: bool)
    requires g.valid(), row < g.count()
    ensures ok ==> forall|c: Context| admits(g.facts, c) ==>
        supplies(*g.facts, *m, #[trigger] g.value(row, c))
{
    let caller = g.facts;
    let op = Operator::Call(m.symbol);
    for i in 0..caller.answers.len()
        invariant g.valid(), row < g.count(), op == Operator::Call(m.symbol), caller == g.facts,
            forall|c: Context, k: int, x: Data| admits(caller, c) && 0 <= k < i
            && applies(#[trigger] caller.answers[k], called(op, #[trigger] g.value(row, c)))
            && #[trigger] output(*m, x) ==> matches_answer(caller.answers[k], x)
    {
        let a = &caller.answers[i];
        if excluded(g, a, op, row) { continue; }
        if !sufficient(m.result.kind, Some(a.kind)) || m.result.captures.len() < a.captures.len() { return false; }
        for j in 0..a.captures.len()
            invariant m.result.captures.len() >= a.captures.len(),
                forall|k: int, v: Data| 0 <= k < j && #[trigger] fits(m.result.captures[k], v)
                    ==> fits(#[trigger] a.captures[k], v)
        {
            if !sufficient(m.result.captures[j], a.captures[j]) { return false; }
        }
        assert forall|x: Data| #[trigger] output(*m, x) implies matches_answer(*a, x) by {
            assert forall|k: int| 0 <= k < a.captures.len() implies
                fits(#[trigger] a.captures[k], environment(x).lookup(k as nat)) by {
                assert(fits(m.result.captures[k], environment(x).lookup(k as nat)));
            }
        }
    }
    true
}

pub(super) fn invoke(g: &Terms, module: &Vec<Mir>, code: usize, id: usize, row: Term) -> (ok: bool)
    requires g.valid(), row < g.count()
    ensures ok ==> forall|c: Context| admits(g.facts, c) ==>
        exists|j: int| 0 <= j < module.len() && (#[trigger] module[j]).instance == id
            && module[j].symbol == code && accepts(module[j], #[trigger] g.value(row, c))
            && supplies(*g.facts, module[j], g.value(row, c))
{
    for j in 0..module.len()
        invariant g.valid(), row < g.count()
    {
        let m = &module[j];
        if m.instance == id && m.symbol == code {
            return arguments(g, m, row) && answers(g, m, row);
        }
    }
    false
}

}
