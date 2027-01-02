//! Check the bindings and all specializations of each declaration together.
use crate::data::*;
use crate::target::links::{audit, safe};
use crate::facts::admits;
use crate::cuts::Plan;
use crate::validator::{Verdict, assumes, covers, includes, proven, refines, relies, trail, validate};
use crate::semantics::Context;
use crate::source;
use vstd::prelude::*;

verus! {

pub open spec fn named(targets: Seq<Mir>, symbol: usize, name: usize) -> bool {
    exists|j: int| 0 <= j < targets.len() && (#[trigger] targets[j]).symbol == symbol
        && targets[j].linkage is Export && targets[j].exports@.contains(name)
}

pub open spec fn exported(h: Hir, targets: Seq<Mir>) -> bool {
    forall|i: int| 0 <= i < h.exports.len() ==> named(targets, h.symbol, #[trigger] h.exports[i])
}

fn bound(targets: &Vec<Mir>, symbol: usize, name: usize) -> (ok: bool)
    ensures ok ==> named(targets@, symbol, name)
{
    for j in 0..targets.len() {
        let m = &targets[j];
        if m.symbol == symbol && matches!(m.linkage, Linkage::Export) && m.exports.contains(&name) {
            assert(targets[j as int].exports@.contains(name));
            return true;
        }
    }
    false
}

fn complete(h: &Hir, targets: &Vec<Mir>) -> (ok: bool)
    ensures ok ==> exported(*h, targets@)
{
    for i in 0..h.exports.len()
        invariant forall|k: int| 0 <= k < i ==> named(targets@, h.symbol, #[trigger] h.exports[k])
    {
        if !bound(targets, h.symbol, h.exports[i]) { return false; }
    }
    true
}

pub open spec fn proves(h: Hir, m: Mir, scope: Scope, operations: Seq<Operator>) -> bool {
    refines(h, m, scope) && assumes(h, m, scope, operations)
}

proof fn weaken(h: Hir, m: Mir, old: Scope, new: Scope, before: Seq<Operator>, after: Seq<Operator>)
    requires proves(h, m, old, before), old is Every || new is Typed, forall|op: Operator| #[trigger] before.contains(op) ==> after.contains(op)
    ensures proves(h, m, new, after)
{
    assert forall|c: Context, n: nat| includes(new, m, c) implies
        relies(after, c.before, trail(#[trigger] source::turn(h, c, n))) by {
        let calls = trail(source::turn(h, c, n));
        assert(relies(before, c.before, calls));
        assert forall|k: int| 0 <= k < calls.len() implies
            covers(after, (#[trigger] calls[k]).operator) || k < c.before.len() && calls[k] == c.before[k] by {}
    }
}

pub open spec fn checked(h: Hir, targets: Seq<Mir>, outcome: Judgment) -> bool {
    match outcome {
        Judgment::Proven(scope, operations) => {
            &&& exported(h, targets)
            &&& exists|i: int| 0 <= i < targets.len() && (#[trigger] targets[i]).symbol == h.symbol
            &&& forall|i: int| 0 <= i < targets.len() && (#[trigger] targets[i]).symbol == h.symbol ==>
                proves(h, targets[i], scope, operations@)
        },
        Judgment::NotCompiled => h.exports.len() == 0 &&
            forall|i: int| 0 <= i < targets.len() ==> (#[trigger] targets[i]).symbol != h.symbol,
        _ => true,
    }
}

fn judge(h: &Hir, targets: &Vec<Mir>, plans: &Vec<Plan>, budget: usize) -> (out: Judgment)
    requires plans.len() == targets.len()
    ensures checked(*h, targets@, out)
{
    if !complete(h, targets) { return Judgment::NotExported; }
    if matches!(h.body, Block::Unsupported) { return Judgment::UnsupportedSource; }
    let mut found = false;
    let mut failure = None;
    let mut scope = Scope::Every;
    let mut operations = Vec::new();
    for i in 0..targets.len()
        invariant
            plans.len() == targets.len(), exported(*h, targets@),
            found == (exists|k: int| 0 <= k < i && (#[trigger] targets[k]).symbol == h.symbol),
            failure matches Some(v) ==> v is UnsupportedTarget || v is OutOfBudget,
            failure is None ==> forall|k: int| 0 <= k < i && (#[trigger] targets[k]).symbol == h.symbol ==>
                proves(*h, targets[k], scope, operations@),
    {
        let m = &targets[i];
        if m.symbol != h.symbol { continue; }
        found = true;
        let (current, mut more) = match validate(h, m, &plans[i], budget) {
            Verdict::Different => return Judgment::Different(m.instance),
            Verdict::Unsupported => { failure = Some(Judgment::UnsupportedTarget); continue; },
            Verdict::OutOfBudget => { failure = Some(Judgment::OutOfBudget); continue; },
            Verdict::Proven(s) => (s, Vec::new()),
            Verdict::ProvenExcept(s, list) => (s, list),
        };
        let ghost (prior, before, extra) = (scope, operations@, more@);
        if matches!(current, Scope::Typed) { scope = Scope::Typed; }
        operations.append(&mut more);
        proof {
            assert(proven(*h, *m, current, extra));
            assert forall|op: Operator| #[trigger] before.contains(op) implies operations@.contains(op) by {
                let j = before.index_of(op);
                assert(operations@[j] == op);
            }
            assert forall|op: Operator| #[trigger] extra.contains(op) implies operations@.contains(op) by {
                let j = extra.index_of(op);
                assert(operations@[before.len() + j] == op);
            }
            assert forall|k: int| failure is None && 0 <= k < i + 1 && (#[trigger] targets[k]).symbol == h.symbol
                implies proves(*h, targets[k], scope, operations@) by {
                if k == i { weaken(*h, *m, current, scope, extra, operations@); }
                else { weaken(*h, targets[k], prior, scope, before, operations@); }
            }
        }
    }
    if let Some(reason) = failure { return reason; }
    if !found {
        assert(h.exports.len() == 0) by {
            if h.exports.len() > 0 {
                assert(named(targets@, h.symbol, h.exports[0]));
            }
        }
        return Judgment::NotCompiled;
    }
    Judgment::Proven(scope, operations)
}

pub open spec fn signature(h: Hir, m: Mir) -> bool {
    &&& h.symbol == m.symbol
    &&& h.captures.len() == m.captures
    &&& m.facts.inputs.len() == h.captures.len() + h.params.len()
    &&& forall|k: int| 0 <= k < m.exports.len() ==> h.exports@.contains(#[trigger] m.exports[k])
    &&& match m.linkage {
        Linkage::Export => m.captures == 0 && m.exports.len() > 0 && h.converted.len() == m.facts.inputs.len()
            && forall|k: int| 0 <= k < h.converted.len() ==>
                (#[trigger] h.converted[k]) == m.facts.inputs[k].kind && m.facts.inputs[k].captures.len() == 0,
        Linkage::Internal => m.exports.len() == 0,
    }
}

fn signature_matches(h: &Hir, m: &Mir) -> (ok: bool)
    ensures ok ==> signature(*h, *m)
{
    if h.symbol != m.symbol || h.captures.len() != m.captures || m.facts.inputs.len() < m.captures
        || m.facts.inputs.len() - m.captures != h.params.len() { return false; }
    for i in 0..m.exports.len()
        invariant forall|k: int| 0 <= k < i ==> h.exports@.contains(#[trigger] m.exports[k])
    {
        if !h.exports.contains(&m.exports[i]) { return false; }
    }
    if matches!(m.linkage, Linkage::Internal) { return m.exports.is_empty(); }
    if m.captures != 0 || m.exports.is_empty() || h.converted.len() != m.facts.inputs.len() { return false; }
    for i in 0..h.converted.len()
        invariant h.converted.len() == m.facts.inputs.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] h.converted[k]) == m.facts.inputs[k].kind && m.facts.inputs[k].captures.len() == 0
    {
        let contract = &m.facts.inputs[i];
        if h.converted[i] != contract.kind || !contract.captures.is_empty() { return false; }
        assert(h.converted[i as int] == m.facts.inputs[i as int].kind);
    }
    true
}

fn declared(sources: &Vec<Hir>, m: &Mir) -> (ok: bool)
    ensures ok ==> exists|j: int| 0 <= j < sources.len() && signature(#[trigger] sources[j], *m)
{
    for i in 0..sources.len() {
        if signature_matches(&sources[i], m) { return true; }
    }
    false
}

pub open spec fn distinct(a: Mir, b: Mir) -> bool {
    a.instance != b.instance &&
        forall|i: int| 0 <= i < a.exports.len() ==> !b.exports@.contains(#[trigger] a.exports[i])
}

fn separate(a: &Mir, b: &Mir) -> (ok: bool)
    ensures ok ==> distinct(*a, *b)
{
    if a.instance == b.instance { return false; }
    for i in 0..a.exports.len()
        invariant forall|k: int| 0 <= k < i ==> !b.exports@.contains(#[trigger] a.exports[k])
    {
        if b.exports.contains(&a.exports[i]) { return false; }
    }
    true
}

pub open spec fn linked(sources: Seq<Hir>, targets: Seq<Mir>) -> bool {
    &&& forall|i: int, j: int| 0 <= j < i < sources.len() ==>
        (#[trigger] sources[i]).symbol != (#[trigger] sources[j]).symbol
    &&& forall|i: int| 0 <= i < sources.len() ==> exported(#[trigger] sources[i], targets)
    &&& forall|i: int, j: int| 0 <= j < i < targets.len() ==>
        distinct(#[trigger] targets[i], #[trigger] targets[j])
    &&& forall|i: int| 0 <= i < targets.len() ==> {
        let m = #[trigger] targets[i];
        &&& safe(targets, m)
        &&& exists|c: Context| admits(m.facts.premises(), c)
        &&& exists|j: int| 0 <= j < sources.len() && signature(#[trigger] sources[j], m)
            && refines(sources[j], m, Scope::Typed)
    }
}

fn link(sources: &Vec<Hir>, targets: &Vec<Mir>, plans: &Vec<Plan>, outcomes: &Vec<Judgment>, budget: usize) -> (ok: bool)
    requires plans.len() == targets.len(), outcomes.len() == sources.len(),
        forall|i: int| 0 <= i < sources.len() ==> checked(sources[i], targets@, #[trigger] outcomes[i])
    ensures ok ==> linked(sources@, targets@)
{
    for j in 0..sources.len()
        invariant
            outcomes.len() == sources.len(),
            forall|k: int| 0 <= k < sources.len() ==> checked(sources[k], targets@, #[trigger] outcomes[k]),
            forall|a: int, b: int| 0 <= b < a < j ==>
                (#[trigger] sources[a]).symbol != (#[trigger] sources[b]).symbol,
            forall|k: int| 0 <= k < j ==> exported(#[trigger] sources[k], targets@)
                && (outcomes[k] is Proven || outcomes[k] is NotCompiled),
    {
        for i in 0..j
            invariant j < sources.len(), forall|k: int| 0 <= k < i ==> (#[trigger] sources[k]).symbol != sources[j as int].symbol
        {
            if sources[i].symbol == sources[j].symbol { return false; }
        }
        if !matches!(outcomes[j], Judgment::Proven(..) | Judgment::NotCompiled) { return false; }
        assert(checked(sources[j as int], targets@, outcomes[j as int]));
    }
    for i in 0..targets.len()
        invariant
            plans.len() == targets.len(), outcomes.len() == sources.len(),
            forall|k: int| 0 <= k < sources.len() ==> checked(sources[k], targets@, #[trigger] outcomes[k])
                && (outcomes[k] is Proven || outcomes[k] is NotCompiled),
            forall|a: int, b: int| 0 <= b < a < i ==>
                distinct(#[trigger] targets[a], #[trigger] targets[b]),
            forall|k: int| 0 <= k < i ==> {
                let m = #[trigger] targets[k];
                &&& safe(targets@, m)
                &&& exists|c: Context| admits(m.facts.premises(), c)
                &&& exists|j: int| 0 <= j < sources.len() && signature(#[trigger] sources[j], m)
                    && refines(sources[j], m, Scope::Typed)
            },
    {
        let m = &targets[i];
        for j in 0..i
            invariant i < targets.len(), forall|k: int| 0 <= k < j ==> distinct(*m, #[trigger] targets[k])
        {
            if !separate(m, &targets[j]) { return false; }
        }
        if !declared(sources, m) || audit(targets, m, &plans[i].calls, budget).is_err() { return false; }
        proof {
            let j = choose|j: int| 0 <= j < sources.len() && signature(#[trigger] sources[j], *m);
            assert(checked(sources[j], targets@, outcomes[j]));
            assert(outcomes[j] is Proven);
            let (scope, operations) = (outcomes[j]->Proven_0, outcomes[j]->Proven_1);
            assert(proves(sources[j], *m, scope, operations@));
            weaken(sources[j], *m, scope, Scope::Typed, operations@, operations@);
        }
    }
    true
}

pub open spec fn bindings_agree(h: SourceModule, m: TargetModule) -> bool {
    &&& m.unbound_exports.len() == 0
    &&& forall|i: int| 0 <= i < m.constants.len() ==> h.constants@.contains(#[trigger] m.constants[i])
}

fn initialized(constants: &Vec<Constant>, value: Constant) -> (ok: bool)
    ensures ok ==> constants@.contains(value)
{
    for i in 0..constants.len() {
        if constants[i].local == value.local && constants[i].function == value.function {
            assert(constants[i as int] == value);
            return true;
        }
    }
    false
}

fn bindings(h: &SourceModule, m: &TargetModule) -> (ok: bool)
    ensures ok ==> bindings_agree(*h, *m)
{
    if !m.unbound_exports.is_empty() { return false; }
    for i in 0..m.constants.len()
        invariant forall|k: int| 0 <= k < i ==> h.constants@.contains(#[trigger] m.constants[k])
    {
        if !initialized(&h.constants, m.constants[i]) { return false; }
    }
    true
}

pub fn validate_module(h: &SourceModule, m: &TargetModule, plans: &Vec<Plan>, budget: usize) -> (report: Report)
    requires plans.len() == m.functions.len()
    ensures report.outcomes.len() == h.functions.len(),
        forall|i: int| 0 <= i < h.functions.len() ==>
            checked(h.functions[i], m.functions@, #[trigger] report.outcomes[i]),
        report.linked ==> bindings_agree(*h, *m) && linked(h.functions@, m.functions@)
            && crate::composition::exports_refine(h.functions@, m.functions@),
{
    let (sources, targets) = (&h.functions, &m.functions);
    let mut outcomes = Vec::new();
    for i in 0..sources.len()
        invariant plans.len() == targets.len(), outcomes.len() == i,
            forall|k: int| 0 <= k < i ==> checked(sources[k], targets@, #[trigger] outcomes[k])
    {
        outcomes.push(judge(&sources[i], targets, plans, budget));
    }
    let linked = bindings(h, m) && link(sources, targets, plans, &outcomes, budget);
    proof { if linked { crate::composition::exports(sources@, targets@); } }
    Report { outcomes, linked }
}

}
