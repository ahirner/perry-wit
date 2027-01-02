//! Check contracts at the actual SSA use, before stepping the target machine.
use super::*;
use crate::contracts::{check_value, slot_fits, sufficient};
use crate::data::{Answer, Kind};
use crate::facts::{Premises, applies, consistent, disjoint, matches_answer, satisfies};
use vstd::prelude::*;

verus! {

broadcast use {
    group_hash_axioms, Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants,
    State::lasts, State::keeps,
};

pub open spec fn argument(row: Data, captures: usize, i: int) -> Data {
    if i < captures { row.lookup(0).lookup(i as nat) }
    else { row.lookup((i - captures + 1) as nat) }
}

pub open spec fn accepts(m: Mir, row: Data) -> bool {
    forall|i: int| 0 <= i < m.facts.inputs.len() ==>
        satisfies(#[trigger] m.facts.inputs[i], argument(row, m.captures, i))
}

pub open spec fn output(m: Mir, x: Data) -> bool {
    satisfies(m.result, x)
}

pub open spec fn supplies(answers: Seq<Answer>, m: Mir, row: Data) -> bool {
    forall|i: int, x: Data| 0 <= i < answers.len()
        && applies(#[trigger] answers[i], called(Operator::Call(m.symbol), row))
        && #[trigger] output(m, x) ==> matches_answer(answers[i], x)
}

// The host observes the actual returned value. Only a MIR caller can
// depend on an inferred result contract.
pub open spec fn callee(module: Seq<Mir>, f: Mir) -> bool {
    exists|j: int, i: int| 0 <= j < module.len() && 0 <= i < module[j].body.len()
        && (#[trigger] module[j].body[i] matches MirOp::Invoke(_, _, _, id, _)
            && id == f.instance)
}

fn called_in(module: &Vec<Mir>, f: &Mir) -> (yes: bool)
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

pub open spec fn site(module: Seq<Mir>, f: Mir, op: MirOp, values: Values) -> bool {
    match op {
        MirOp::Invoke(_, code, x, instance, _) => {
            &&& values.contains_key(x) && public(values[x])
            &&& exists|j: int| 0 <= j < module.len() && (#[trigger] module[j]).instance == instance
                && module[j].symbol == code && accepts(module[j], values[x]) && supplies(f.facts.answers@, module[j], values[x])
        },
        MirOp::Operate(_, Operator::Apply | Operator::Call(_), _) => false,
        MirOp::Return(x) => values.contains_key(x) && (callee(module, f) ==> output(f, values[x])),
        _ => true,
    }
}

// The machine before instruction `i` of this pass.
pub open spec fn at(f: Mir, c: Context, n: nat, i: int) -> Machine {
    let captures = f.captures as int;
    run(f.body@.take(i), if n == 0 { begin(f.args@, f.private@, captures, c) }
        else { turn(f, captures, c, (n - 1) as nat).again() }, c.world)
}

pub open spec fn prefix(module: Seq<Mir>, f: Mir, c: Context, n: nat, k: int) -> bool {
    forall|i: int| 0 <= i < k ==> {
        let state = at(f, c, n, i);
        state.at is Running ==> site(module, f, #[trigger] f.body[i], state.values)
    }
}

pub open spec fn safe(module: Seq<Mir>, f: Mir) -> bool {
    forall|c: Context, n: nat| admits(f.facts.premises(), c) ==>
        #[trigger] prefix(module, f, c, n, f.body.len() as int)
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
        supplies(g.facts.answers@, *m, #[trigger] g.value(row, c))
{
    let answers = g.facts.answers;
    let op = Operator::Call(m.symbol);
    for i in 0..answers.len()
        invariant g.valid(), row < g.count(), op == Operator::Call(m.symbol), answers == g.facts.answers,
            forall|c: Context, k: int, x: Data| admits(g.facts, c) && 0 <= k < i
            && applies(#[trigger] answers[k], called(op, #[trigger] g.value(row, c)))
            && #[trigger] output(*m, x) ==> matches_answer(answers[k], x)
    {
        let a = &answers[i];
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

fn invoke(g: &Terms, module: &Vec<Mir>, code: usize, id: usize, row: Term) -> (ok: bool)
    requires g.valid(), row < g.count()
    ensures ok ==> forall|c: Context| admits(g.facts, c) ==>
        exists|j: int| 0 <= j < module.len() && (#[trigger] module[j]).instance == id
            && module[j].symbol == code && accepts(module[j], #[trigger] g.value(row, c))
            && supplies(g.facts.answers@, module[j], g.value(row, c))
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

impl Target {
    fn check(&self, g: &mut Terms, module: &Vec<Mir>, f: &Mir, op: &MirOp, check_result: bool) -> (out: Result<(), Stop>)
        requires self.known(*old(g)), old(g).facts.answers@ == f.facts.answers@, callee(module@, *f) ==> check_result
        ensures
            final(g).extends(*old(g)),
            out is Ok ==> forall|m: Machine, c: Context| admits(old(g).facts, c)
                && #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c)
                ==> site(module@, *f, *op, m.values),
    {
        if self.here.live == FALSE { return Ok(()); }
        match op {
            MirOp::Invoke(_, code, x, id, _) => {
                let row = self.lookup(g, *x)?;
                g.published(row)?;
                if !invoke(g, module, *code, *id, row) { return Err(Stop::Unsupported); }
            },
            MirOp::Operate(_, Operator::Call(_) | Operator::Apply, _) => return Err(Stop::Unsupported),
            MirOp::Return(x) => {
                let held = self.lookup(g, *x)?;
                let ghost table = *g;
                let v = g.restrict(held, self.here.live)?;
                assert forall|c: Context| #[trigger] self.here.reached(*old(g), c) implies
                    g.value(v, c) == table.value(held, c) by {
                    assert(table.holds(self.here.live, c));
                    assert(g.at(v, c) == table.at(held, c));
                }
                if check_result && !check_value(g, &f.result, v) { return Err(Stop::Unsupported); }
            },
            _ => {},
        }
        Ok(())
    }
}

// The instructions of one pass.
spec fn sites(module: Seq<Mir>, f: Mir, start: Machine, c: Context, k: int) -> bool {
    forall|i: int| 0 <= i < k ==> {
        let state = run(f.body@.take(i), start, c.world);
        state.at is Running ==> site(module, f, #[trigger] f.body[i], state.values)
    }
}

proof fn skipped(module: Seq<Mir>, f: Mir, start: Machine, c: Context, n: int)
    requires 0 <= n <= f.body.len(), waits(f.body@, start, c.world, n)
    ensures sites(module, f, start, c, n), run(f.body@.take(n), start, c.world) == start
{
}

spec fn stands(cuts: Seq<Cut>, answers: &Vec<Answer>, world: World, m: Machine) -> bool {
    m.at is Left || exists|k: int, next: Context| 0 <= k < cuts.len() && #[trigger] cuts[k].lands(m.cells, m, next)
        && next.world == world && admits(cuts[k].premises(answers), next)
}

spec fn walks(module: Seq<Mir>, f: Mir, from: Option<&Cut>, cuts: Seq<Cut>, facts: Premises) -> bool {
    forall|start: Machine, c: Context| admits(facts, c) && #[trigger] opens(f, from, f.captures as int, start, c) ==>
        sites(module, f, start, c, f.body.len() as int)
            && stands(cuts, facts.answers, c.world, run(f.body@, start, c.world))
}

impl Target {
    // An instruction without its checks belongs to no machine that runs, so the symbolic state
    // also describes one that is stuck.
    proof fn missed(self, table: Terms, middle: Terms, next: Self, g: Terms, module: Seq<Mir>, f: Mir, start: Machine, c: Context, i: int)
        requires
            self.known(table), middle.extends(table), 0 <= i < f.body.len(), !sites(module, f, start, c, i + 1),
            self.tracks(table, run(f.body@.take(i), start, c.world), c),
            !sites(module, f, start, c, i) ==> exists|m: Machine| m.at is Stuck && #[trigger] self.tracks(table, m, c),
            self.here.reached(table, c) ==>
                site(module, f, f.body[i], run(f.body@.take(i), start, c.world).values),
            forall|m: Machine| #[trigger] self.tracks(middle, m, c) ==> next.tracks(g, m.step(f.body[i], c.world), c),
        ensures exists|m: Machine| m.at is Stuck && #[trigger] next.tracks(g, m, c)
    {
        hide(site);
        let state = run(f.body@.take(i), start, c.world);
        let stuck = if !sites(module, f, start, c, i) {
            choose|m: Machine| m.at is Stuck && #[trigger] self.tracks(table, m, c)
        } else {
            assert(state.at is Running && !site(module, f, f.body[i], state.values));
            state.go(At::Stuck)
        };
        assert(self.tracks(table, stuck, c));
        self.persists(middle, table);
        assert(stuck.step(f.body[i], c.world) == stuck);
    }

    // Step to the end of the body, and check every instruction on the way.
    fn walk(&mut self, g: &mut Terms, module: &Vec<Mir>, f: &Mir, first: usize, check_result: bool, Ghost(opened): Ghost<spec_fn(Machine, Context) -> bool>)
        -> (out: Result<(), Stop>)
        requires
            old(self).known(*old(g)), old(g).facts.answers@ == f.facts.answers@, callee(module@, *f) ==> check_result,
            first <= f.body.len(),
            forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opened(start, c) ==>
                old(self).tracks(*old(g), start, c) && waits(f.body@, start, c.world, first as int),
        ensures
            final(g).extends(*old(g)),
            out is Ok ==> final(self).known(*final(g)) && forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opened(start, c) ==> {
                &&& final(self).tracks(*final(g), run(f.body@, start, c.world), c)
                &&& !sites(module@, *f, start, c, f.body.len() as int) ==>
                    exists|m: Machine| m.at is Stuck && #[trigger] final(self).tracks(*final(g), m, c)
            },
    {
        hide(site);
        hide(operate);
        hide(create);
        hide(leave);
        hide(waits);
        hide(sites);
        assert forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opened(start, c) implies
            run(f.body@.take(first as int), start, c.world) == start && sites(module@, *f, start, c, first as int) by {
            skipped(module@, *f, start, c, first as int);
        }
        for i in first..f.body.len()
            invariant
                self.known(*g), g.extends(*old(g)), g.facts.answers@ == f.facts.answers@, callee(module@, *f) ==> check_result,
                forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opened(start, c) ==> {
                    &&& self.tracks(*g, run(f.body@.take(i as int), start, c.world), c)
                    &&& !sites(module@, *f, start, c, i as int) ==>
                        exists|m: Machine| m.at is Stuck && #[trigger] self.tracks(*g, m, c)
                },
        {
            let ghost (before, table) = (*self, *g);
            self.check(g, module, f, &f.body[i], check_result)?;
            proof { self.persists(*g, table); }
            let ghost middle = *g;
            self.step(g, &f.body[i])?;
            proof {
                let (fewer, more) = (f.body@.take(i as int), f.body@.take(i + 1));
                assert(more.drop_last() =~= fewer);
                assert forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opened(start, c)
                    && !sites(module@, *f, start, c, i + 1) implies
                        exists|m: Machine| m.at is Stuck && #[trigger] self.tracks(*g, m, c) by {
                    before.missed(table, middle, *self, *g, module@, *f, start, c, i as int);
                }
            }
        }
        assert(f.body@.take(f.body.len() as int) =~= f.body@);
        Ok(())
    }
}

// If an instruction is missed, a stuck machine also satisfies the symbolic invariant. The exits
// and the jumps back rule that out, including on paths through joins.
fn patrol(module: &Vec<Mir>, f: &Mir, from: Option<&Cut>, cuts: &Vec<Cut>, facts: Premises, check_result: bool, budget: usize)
    -> (out: Result<(), Stop>)
    requires facts.answers@ == f.facts.answers@, callee(module@, *f) ==> check_result
    ensures out is Ok ==> walks(module@, *f, from, cuts@, facts)
{
    hide(sites);
    let mut g = Terms::new(facts, budget);
    let mut s = Target::open(f, from, f.captures, &mut g)?;
    let ghost opened = |start: Machine, c: Context| opens(*f, from, f.captures as int, start, c);
    let ghost table = g;
    s.walk(&mut g, module, f, first(f, from), check_result, Ghost(opened))?;
    let mut covered = s.left();
    let ghost (walked, first) = (s, g);
    for k in 0..cuts.len()
        invariant
            first.valid(), first.facts == facts, g.extends(first), walked.known(first), s.known(g), covered < g.count(),
            forall|m: Machine, c: Context| admits(facts, c) && #[trigger] walked.tracks(first, m, c) ==>
                s.tracks(g, m, c) && (g.holds(covered, c) ==> stands(cuts@, facts.answers, c.world, m)),
    {
        let ghost (before, earlier, held) = (s, g, covered);
        if let Some(live) = s.land(&mut g, &cuts[k], None)? {
            let ghost middle = g;
            covered = g.choose(covered, TRUE, live)?;
            proof { s.persists(g, middle); }
            assert forall|m: Machine, c: Context| admits(facts, c) && #[trigger] walked.tracks(first, m, c) implies
                s.tracks(g, m, c) && (g.holds(covered, c) ==> stands(cuts@, facts.answers, c.world, m)) by {
                assert(before.tracks(earlier, m, c));
                if middle.holds(live, c) { assert(landed(cuts[k as int], None, earlier, m, c)); }
            }
        } else { return Err(Stop::Unsupported); }
    }
    if covered != TRUE { return Err(Stop::Unsupported); }
    assert forall|start: Machine, c: Context| admits(facts, c) && #[trigger] opens(*f, from, f.captures as int, start, c) implies
        sites(module@, *f, start, c, f.body.len() as int)
            && stands(cuts@, facts.answers, c.world, run(f.body@, start, c.world)) by {
        assert(opened(start, c));
        assert(g.holds(covered, c));
        if !sites(module@, *f, start, c, f.body.len() as int) {
            let m = choose|m: Machine| m.at is Stuck && #[trigger] walked.tracks(first, m, c);
            assert(stands(cuts@, facts.answers, c.world, m));
        }
    }
    Ok(())
}

proof fn passes(module: Seq<Mir>, f: Mir, cuts: Seq<Cut>, c: Context, n: nat)
    requires
        admits(f.facts.premises(), c), walks(module, f, None, cuts, f.facts.premises()),
        forall|k: int| #![trigger cuts[k]] 0 <= k < cuts.len() ==>
            walks(module, f, Some(&cuts[k]), cuts, cuts[k].premises(&f.facts.answers)),
    ensures
        prefix(module, f, c, n, f.body.len() as int),
        stands(cuts, &f.facts.answers, c.world, turn(f, f.captures as int, c, n)),
        turn(f, f.captures as int, c, n).cells == cells(f.private@),
    decreases n
{
    hide(site);
    let captures = f.captures as int;
    let start = if n == 0 { begin(f.args@, f.private@, captures, c) } else { turn(f, captures, c, (n - 1) as nat).again() };
    let length = f.body.len() as int;
    rests(f.body@, start, c.world);
    if n == 0 {
        assert(opens(f, None, captures, start, c));
        assert(sites(module, f, start, c, length));
    } else {
        passes(module, f, cuts, c, (n - 1) as nat);
        let state = turn(f, captures, c, (n - 1) as nat);
        if state.at is Left {
            assert forall|i: int| 0 <= i < length implies !(#[trigger] at(f, c, n, i).at is Running) by {
                rests(f.body@.take(i), start, c.world);
            }
        } else {
            let (k, next) = choose|k: int, next: Context| 0 <= k < cuts.len() && #[trigger] cuts[k].lands(state.cells, state, next)
                && next.world == c.world && admits(cuts[k].premises(&f.facts.answers), next);
            assert(walks(module, f, Some(&cuts[k]), cuts, cuts[k].premises(&f.facts.answers)));
            assert(opens(f, Some(&cuts[k]), captures, start, next));
            assert(sites(module, f, start, next, length));
        }
    }
    assert forall|i: int| 0 <= i < length && at(f, c, n, i).at is Running implies
        site(module, f, #[trigger] f.body[i], at(f, c, n, i).values) by {}
}

pub fn audit(module: &Vec<Mir>, f: &Mir, cuts: &Vec<Cut>, budget: usize) -> (out: Result<(), Stop>)
    ensures out is Ok ==> safe(module@, *f) && exists|c: Context| admits(f.facts.premises(), c)
{
    hide(walks);
    hide(prefix);
    hide(callee);
    if !consistent(f.facts.premises()) { return Err(Stop::Unsupported); }
    let check_result = called_in(module, f);
    patrol(module, f, None, cuts, f.facts.premises(), check_result, budget)?;
    for i in 0..cuts.len()
        invariant
            callee(module@, *f) ==> check_result,
            forall|k: int| #![trigger cuts[k]] 0 <= k < i ==>
                walks(module@, *f, Some(&cuts[k]), cuts@, cuts[k].premises(&f.facts.answers)),
    {
        patrol(module, f, Some(&cuts[i]), cuts, cuts[i].premises(&f.facts.answers), check_result, budget)?;
    }
    assert forall|c: Context, n: nat| admits(f.facts.premises(), c) implies
        #[trigger] prefix(module@, *f, c, n, f.body.len() as int) by {
        passes(module@, *f, cuts@, c, n);
    }
    Ok(())
}

}
