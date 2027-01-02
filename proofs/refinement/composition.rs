//! Finite executions of internal calls. Only the host and primitive operations
//! have type contracts. An internal answer must come from the selected body.
use crate::data::*;
use crate::facts::{admits, applies, matches_answer, satisfies};
use crate::module::{linked, signature};
use crate::replay::{agrees, extend, primitive, replay, same_primitives};
use crate::semantics::*;
use crate::source;
use crate::target::{self, At, Machine, links::{accepts, argument, callee, output, prefix, site, supplies}};
use crate::validator::refines;
use vstd::prelude::*;

verus! {

pub open spec fn inputs(kinds: Seq<Contract>, c: Context) -> bool {
    &&& forall|i: int| public(#[trigger] (c.inputs)(i))
    &&& forall|i: int| 0 <= i < kinds.len() ==> satisfies(#[trigger] kinds[i], (c.inputs)(i))
}

pub open spec fn converted(h: Hir, c: Context) -> bool {
    &&& forall|i: int| public(#[trigger] (c.inputs)(i))
    &&& forall|i: int| 0 <= i < h.converted.len() ==> fits(#[trigger] h.converted[i], (c.inputs)(i))
}

pub open spec fn response(f: Mir, h: History, x: Data) -> bool {
    public(x) && forall|k: int| 0 <= k < f.facts.answers.len() && h.len() > 0
        && applies(#[trigger] f.facts.answers[k], h.last()) ==> matches_answer(f.facts.answers[k], x)
}

pub open spec fn primitives(f: Mir, w: World) -> bool {
    forall|h: History| !(h.len() > 0 && h.last().operator is Call) ==>
        response(f, h, #[trigger] (w.answer)(h))
}

pub open spec fn at(f: Mir, c: Context, n: int) -> Machine {
    target::run(f.body@.take(n), target::begin(f.args@, f.private@, f.captures as int, c), c.world)
}

// A local history retains the call marker for resolution and replay. The public trace
// replaces each marker with the operations performed by the corresponding child.
pub open spec fn expand(h: History, effects: spec_fn(History) -> History) -> History
    decreases h.len()
{
    if h.len() == 0 { Seq::empty() } else {
        let before = expand(h.drop_last(), effects);
        if h.last().operator is Call { before + effects(h) } else { before.push(h.last()) }
    }
}

pub open spec fn invocation(m: Mir, code: usize, instance: usize, row: Data, child: Frame,
    world: World, calls: History, effects: History) -> bool {
    let d = child.context;
    &&& m.symbol == code && m.instance == instance
    &&& forall|k: int| #[trigger] (d.inputs)(k) == argument(row, m.captures, k)
    &&& at(m, d, m.body.len() as int).at matches At::Left(s)
        && effects == expand(s.history, child.effects)
        && s.values == match (world.exception)(calls) {
            Some(error) => seq![bit(true), error],
            None => seq![bit(false), (world.answer)(calls)],
        }
}

// A call's environment and arguments determine the callee's inputs. The world
// inside the callee can depend on the caller's entire history.
pub struct Frame {
    pub index: int,
    pub context: Context,
    pub calls: Map<int, Frame>,
    pub effects: spec_fn(History) -> History,
}

pub open spec fn execution(ms: Seq<Mir>, frame: Frame) -> bool
    decreases frame
{
    &&& 0 <= frame.index < ms.len()
    &&& ({
        let f = ms[frame.index];
        let c = frame.context;
        &&& primitives(f, c.world)
        &&& forall|i: int| 0 <= i < f.body.len() ==> {
            let state = at(f, c, i);
            match (state.at, #[trigger] f.body[i]) {
                (At::Running(s), MirOp::Invoke(_, code, x, instance, _)) => {
                    let row = state.values[x];
                    let calls = s.history.push(called(Operator::Call(code), row));
                    let child = frame.calls[i];
                    &&& state.values.contains_key(x)
                    &&& frame.calls.contains_key(i)
                    &&& execution(ms, child)
                    &&& invocation(ms[child.index], code, instance, row, child, c.world, calls, (frame.effects)(calls))
                },
                _ => true,
            }
        }
    })
}

// Complete the oracle away from the actual execution. Consistency supplies
// defaults for histories that no invocation ever observes.
spec fn completion(f: Mir, c: Context) -> Context {
    let witness = choose|d: Context| admits(&f.facts, d);
    Context {
        inputs: c.inputs,
        world: World {
            filled: c.world.filled,
            exception: c.world.exception,
            answer: |h: History| if response(f, h, (c.world.answer)(h)) {
                (c.world.answer)(h)
            } else { (witness.world.answer)(h) },
        },
    }
}

proof fn complete(f: Mir, c: Context)
    requires exists|d: Context| admits(&f.facts, d), inputs(f.facts.inputs@, c), primitives(f, c.world)
    ensures admits(&f.facts, completion(f, c)), same_primitives(completion(f, c).world, c.world)
{
    let witness = choose|d: Context| admits(&f.facts, d);
    let repaired = completion(f, c);
    assert forall|i: int, calls: History| 0 <= i < f.facts.answers.len() && calls.len() > 0
        && applies(f.facts.answers[i], calls.last()) implies
        matches_answer(#[trigger] f.facts.answers[i], #[trigger] (repaired.world.answer)(calls)) by {
        assert(matches_answer(f.facts.answers[i], (witness.world.answer)(calls)));
    }
}

pub open spec fn history(at: At) -> History {
    match at {
        At::Running(s) | At::Left(s) | At::Jump(_, s) => s.history,
        At::Stuck => Seq::empty(),
    }
}

spec fn result(ms: Seq<Mir>, f: Mir, state: Machine) -> bool {
    state.at matches At::Left(s) ==> public(s.values[1]) && (callee(ms, f) && s.values[0] == bit(false) ==> output(f, s.values[1]))
}

proof fn step(f: Mir, c: Context, ms: Seq<Mir>, state: Machine, op: MirOp)
    requires
        same_primitives(completion(f, c).world, c.world),
        agrees(completion(f, c).world, c.world, history(state.at)),
        result(ms, f, state),
        state.at is Running ==> site(ms, f, op, state.values),
        match (state.at, op) {
            (At::Running(s), MirOp::Invoke(_, code, x, _, _)) => {
                let calls = s.history.push(called(Operator::Call(code), state.values[x]));
                exception(c.world, calls) is Some || response(f, calls, (c.world.answer)(calls))
            },
            _ => true,
        }
    ensures
        state.step(op, c.world) == state.step(op, completion(f, c).world),
        agrees(completion(f, c).world, c.world, history(state.step(op, c.world).at)),
        result(ms, f, state.step(op, c.world)),
{
    let a = completion(f, c).world;
    if let At::Running(s) = state.at {
        let h = s.history;
        match op {
            MirOp::Invoke(_, code, x, _, _) => {
                let call = called(Operator::Call(code), state.values[x]);
                extend(a, c.world, h, call);
                assert(dispatch(Operator::Call(code), state.values[x], s, a)
                    == dispatch(Operator::Call(code), state.values[x], s, c.world));
            },
            MirOp::Operate(_, op, x) => primitive(a, c.world, op, state.values[x], h),
            MirOp::Cell(_, id, x) => primitive(a, c.world, Operator::Cell(id), state.values[x], h),
            MirOp::Return(x) => {
                assert(callee(ms, f) ==> output(f, state.values[x]));
            },
            _ => {},
        }
    }
}

proof fn captures(a: Context, b: Context, i: int, n: int)
    requires a.inputs == b.inputs
    ensures target::captured(i, n, a) == target::captured(i, n, b)
    decreases n - i
{
    if i < n { captures(a, b, i + 1, n); }
}

proof fn entry(a: Context, b: Context, args: Seq<Argument>, n: int)
    requires a.inputs == b.inputs
    ensures target::entry(args, n, a) == target::entry(args, n, b)
    decreases args.len()
{
    if args.len() > 0 {
        captures(a, b, 0, n);
        entry(a, b, args.drop_last(), n);
    }
}

pub open spec fn agrees_at(h: Hir, ms: Seq<Mir>, frame: Frame) -> bool {
    let c = frame.context;
    let m = ms[frame.index];
    &&& source::behavior(h, c) is Some
    &&& source::behavior(h, c) == target::behavior(m, h.captures.len() as int, h.params.len() as int, c)
}

// A return defines the SSA result. A throw bypasses that definition and either
// exits unchanged or passes the payload to the landing pad as its block argument.
pub open spec fn delivered(f: Mir, frame: Frame, i: int, m: Mir) -> bool {
    let c = frame.context;
    let child = frame.calls[i];
    let before = at(f, c, i);
    let after = at(f, c, i + 1);
    let done = at(m, child.context, m.body.len() as int);
    match (before.at, f.body[i], done.at) {
        (At::Running(s), MirOp::Invoke(id, _, _, _, handler), At::Left(exit)) => {
            let value = exit.values[1];
            let h = history(after.at);
            &&& expand(h, frame.effects) == expand(s.history, frame.effects) + expand(exit.history, child.effects)
            &&& if exit.values[0] == bit(true) {
                &&& after.values == before.values
                &&& match handler {
                    None => after.at == At::Left(Store { history: h, values: exit.values }),
                    Some(label) => after.at == At::Jump(label, Store { history: h, values: s.values.push(value) }),
                }
            } else {
                &&& exit.values[0] == bit(false)
                &&& after.values == before.values.insert(id, value)
                &&& after.at == At::Running(Store { history: h, ..s })
            }
        },
        _ => false,
    }
}

proof fn deliver(f: Mir, frame: Frame, i: int, m: Mir)
    requires
        0 <= i < f.body.len(),
        ({
            let before = at(f, frame.context, i);
            let child = frame.calls[i];
            let done = at(m, child.context, m.body.len() as int);
            match (before.at, f.body[i], done.at) {
                (At::Running(s), MirOp::Invoke(_, code, x, instance, _), At::Left(exit)) => {
                    let calls = s.history.push(called(Operator::Call(code), before.values[x]));
                    &&& before.values.contains_key(x) && public(before.values[x]) && public(exit.values[1])
                    &&& invocation(m, code, instance, before.values[x], child, frame.context.world, calls, (frame.effects)(calls))
                },
                _ => false,
            }
        })
    ensures delivered(f, frame, i, m)
{
    let c = frame.context;
    let before = at(f, c, i);
    assert(f.body@.take(i + 1).drop_last() =~= f.body@.take(i));
    assert(at(f, c, i + 1) == before.step(f.body[i], c.world));
    if let (At::Running(s), MirOp::Invoke(_, code, x, _, _)) = (before.at, f.body[i]) {
        let calls = s.history.push(called(Operator::Call(code), before.values[x]));
        assert(calls.drop_last() =~= s.history);
        assert(calls.last().operator is Call);
    }
}

// Agreement includes every internal invocation actually reached, even
// when the caller ignores the result.
pub open spec fn descendants(sources: Seq<Hir>, ms: Seq<Mir>, frame: Frame, n: int) -> bool
    decreases frame
{
    let f = ms[frame.index];
    forall|i: int| 0 <= i < n && at(f, frame.context, i).at is Running
        && (#[trigger] f.body[i] matches MirOp::Invoke(_, _, _, _, _)) ==> {
            let child = frame.calls[i];
            let m = ms[child.index];
            &&& frame.calls.contains_key(i)
            &&& delivered(f, frame, i, m)
            &&& exists|k: int| 0 <= k < sources.len() && (#[trigger] sources[k]).symbol == m.symbol
                && agrees_at(sources[k], ms, child)
            &&& descendants(sources, ms, child, m.body.len() as int)
    }
}

proof fn receives(m: Mir, row: Data, d: Context)
    requires forall|k: int| #[trigger] (d.inputs)(k) == argument(row, m.captures, k),
        accepts(m, row), public(row)
    ensures inputs(m.facts.inputs@, d)
{
    broadcast use public_part;
    assert forall|i: int| public(#[trigger] (d.inputs)(i)) by {
        assert((d.inputs)(i) == argument(row, m.captures, i));
    }
}

// The call that instruction `i` reaches runs the selected body, which satisfies the same theorem.
proof fn descend(sources: Seq<Hir>, ms: Seq<Mir>, j: int, c: Context, frame: Frame, i: int)
    requires
        linked(sources, ms), 0 <= j < ms.len(), 0 <= i < ms[j].body.len(),
        execution(ms, frame), frame.index == j, frame.context == c,
        at(ms[j], c, i).at is Running, site(ms, ms[j], ms[j].body[i], at(ms[j], c, i).values),
        ms[j].body[i] matches MirOp::Invoke(_, _, _, _, _),
    ensures
        ({
            let child = frame.calls[i];
            &&& exists|k: int| 0 <= k < sources.len() && (#[trigger] sources[k]).symbol == ms[child.index].symbol
                && agrees_at(sources[k], ms, child)
            &&& delivered(ms[j], frame, i, ms[child.index])
            &&& descendants(sources, ms, child, ms[child.index].body.len() as int)
        }),
        match (at(ms[j], c, i).at, ms[j].body[i]) {
            (At::Running(s), MirOp::Invoke(_, code, x, _, _)) => {
                let calls = s.history.push(called(Operator::Call(code), at(ms[j], c, i).values[x]));
                exception(c.world, calls) is Some || response(ms[j], calls, (c.world.answer)(calls))
            },
            _ => true,
        },
    decreases frame, 0int, 0int
{
    let (f, state) = (ms[j], at(ms[j], c, i));
    if let (At::Running(s), MirOp::Invoke(_, code, x, instance, _)) = (state.at, f.body[i]) {
        let row = state.values[x];
        let calls = s.history.push(called(Operator::Call(code), row));
        let answer = (c.world.answer)(calls);
        let child = frame.calls[i];
        let (k, d) = (child.index, child.context);
        assert(execution(ms, child));
        assert(invocation(ms[k], code, instance, row, child, c.world, calls, (frame.effects)(calls)));
        let t = choose|t: int| 0 <= t < ms.len() && (#[trigger] ms[t]).instance == instance
            && ms[t].symbol == code && accepts(ms[t], row) && supplies(f.facts, ms[t], row);
        assert(t == k) by {
            if k < t { assert(crate::module::distinct(ms[t], ms[k])); }
            if t < k { assert(crate::module::distinct(ms[k], ms[t])); }
        }
        let m = ms[k];
        receives(m, row, d);
        let source = choose|p: int| 0 <= p < sources.len() && signature(#[trigger] sources[p], m)
            && refines(sources[p], m, Scope::Typed);
        compose(sources, ms, k, sources[source], d, child);
        assert(agrees_at(sources[source], ms, child));
        deliver(f, frame, i, m);
        assert(callee(ms, m)) by { assert(ms[j].body[i] is Invoke); }
        if (c.world.exception)(calls) is None { assert(output(m, answer)); }
        assert(calls.last() == called(Operator::Call(m.symbol), row));
    }
}

// Induct first over the height of the call tree, then over instructions.
proof fn trace(sources: Seq<Hir>, ms: Seq<Mir>, j: int, c: Context, frame: Frame, n: int)
    requires
        linked(sources, ms), 0 <= j < ms.len(), 0 <= n <= ms[j].body.len(),
        inputs(ms[j].facts.inputs@, c), execution(ms, frame), frame.index == j, frame.context == c
    ensures
        at(ms[j], c, n) == at(ms[j], completion(ms[j], c), n),
        agrees(completion(ms[j], c).world, c.world, history(at(ms[j], c, n).at)),
        result(ms, ms[j], at(ms[j], c, n)),
        descendants(sources, ms, frame, n),
    decreases frame, 0int, n
{
    hide(Machine::step);
    reveal_with_fuel(descendants, 2);
    let f = ms[j];
    let repaired = completion(f, c);
    if n == 0 {
        entry(c, repaired, f.args@, f.captures as int);
        return;
    }
    complete(f, c);
    trace(sources, ms, j, c, frame, n - 1);
    let state = at(f, c, n - 1);
    let op = f.body[n - 1];
    assert(prefix(ms, f, repaired, f.body.len() as int));
    assert(state.at is Running ==> site(ms, f, op, state.values));
    if state.at is Running && op matches MirOp::Invoke(_, _, _, _, _) {
        descend(sources, ms, j, c, frame, n - 1);
    }
    step(f, c, ms, state, op);
    assert(f.body@.take(n).drop_last() =~= f.body@.take(n - 1));
}

proof fn compose(sources: Seq<Hir>, ms: Seq<Mir>, j: int, h: Hir, c: Context, frame: Frame)
    requires
        linked(sources, ms), 0 <= j < ms.len(), signature(h, ms[j]), refines(h, ms[j], Scope::Typed),
        inputs(ms[j].facts.inputs@, c), execution(ms, frame), frame.index == j, frame.context == c
    ensures
        agrees_at(h, ms, frame),
        descendants(sources, ms, frame, ms[j].body.len() as int),
        result(ms, ms[j], at(ms[j], c, ms[j].body.len() as int))
    decreases frame, 1int, 0int
{
    let f = ms[j];
    let repaired = completion(f, c);
    complete(f, c);
    trace(sources, ms, j, c, frame, f.body.len() as int);
    assert(f.body@.take(f.body.len() as int) =~= f.body@);
    assert(source::behavior(h, repaired) is Some);
    replay(h.body, source::scope(h), source::entry(h, c), repaired.world, c.world);
}

// The only input contract here is the host conversion recorded in the source.
pub open spec fn exports_refine(sources: Seq<Hir>, ms: Seq<Mir>) -> bool {
    forall|i: int, frame: Frame| 0 <= i < sources.len() && #[trigger] execution(ms, frame)
        && ms[frame.index].symbol == (#[trigger] sources[i]).symbol && ms[frame.index].linkage is Export
        && converted(sources[i], frame.context) ==> agrees_at(sources[i], ms, frame)
            && descendants(sources, ms, frame, ms[frame.index].body.len() as int)
}

pub proof fn exports(sources: Seq<Hir>, ms: Seq<Mir>)
    requires linked(sources, ms)
    ensures exports_refine(sources, ms)
{
    assert forall|i: int, frame: Frame| 0 <= i < sources.len() && #[trigger] execution(ms, frame)
        && ms[frame.index].symbol == (#[trigger] sources[i]).symbol && ms[frame.index].linkage is Export
        && converted(sources[i], frame.context) implies agrees_at(sources[i], ms, frame)
            && descendants(sources, ms, frame, ms[frame.index].body.len() as int) by {
        let j = frame.index;
        let k = choose|k: int| 0 <= k < sources.len() && signature(#[trigger] sources[k], ms[j])
            && refines(sources[k], ms[j], Scope::Typed);
        assert(k == i);
        let (f, c, h) = (ms[j], frame.context, sources[i]);
        assert forall|p: int| 0 <= p < f.facts.inputs.len() implies satisfies(#[trigger] f.facts.inputs[p], (c.inputs)(p)) by {
            assert(fits(h.converted[p], (c.inputs)(p)));
        }
        compose(sources, ms, j, h, c, frame);
    }
}

}
