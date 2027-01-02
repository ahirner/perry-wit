//! Finite executions of internal calls. Only the host and primitive operations
//! have type contracts. An internal answer must come from the selected body.
use crate::data::*;
use crate::facts::{admits, applies, header_invariant, initial, initializes, matches_answer, satisfies};
use crate::module::{linked, signature};
use crate::replay::{agrees, extend, primitive, replay, same_primitives};
use crate::semantics::*;
use crate::source;
use crate::iteration::{advance, prefix as observe, repeats, source_step, target_step};
use crate::target::{self, At, Machine};
use crate::links::{accepts, argument, callee, output, prefix, site, supplies};
use crate::validator::refines;
use vstd::prelude::*;

verus! {

pub(super) open spec fn inputs(kinds: Seq<Contract>, c: Context) -> bool {
    &&& forall|i: int| public(#[trigger] (c.inputs)(i))
    &&& forall|i: int| 0 <= i < kinds.len() ==> satisfies(#[trigger] kinds[i], (c.inputs)(i))
}

pub(super) open spec fn converted(h: Hir, c: Context) -> bool {
    &&& forall|i: int| public(#[trigger] (c.inputs)(i))
    &&& forall|i: int| 0 <= i < h.converted.len() ==> fits(#[trigger] h.converted[i], (c.inputs)(i))
}

pub(super) open spec fn response(f: Mir, h: History, x: Data) -> bool {
    public(x) && forall|k: int| 0 <= k < f.facts.answers.len() && h.len() > 0
        && applies(#[trigger] f.facts.answers[k], h.last()) ==> matches_answer(f.facts.answers[k], x)
}

pub(super) open spec fn primitives(f: Mir, w: World) -> bool {
    forall|h: History| !(h.len() > 0 && h.last().operator is Call) ==>
        response(f, h, #[trigger] (w.answer)(h))
}

pub(super) open spec fn at(f: Mir, c: Context, n: int) -> Machine {
    target::run(f.body@.take(n), target::begin(f.args@, f.private@, f.captures as int, c), c.world)
}

// A local history retains the call marker for resolution and replay. The public trace
// replaces each marker with the operations performed by the corresponding child.
pub(super) open spec fn expand(h: History, effects: spec_fn(History) -> History) -> History
    decreases h.len()
{
    if h.len() == 0 { Seq::empty() } else {
        let before = expand(h.drop_last(), effects);
        if h.last().operator is Call { before + effects(h) } else { before.push(h.last()) }
    }
}

pub(super) open spec fn invocation(m: Mir, code: usize, instance: usize, row: Data, child: Frame,
    world: World, calls: History, effects: History) -> bool {
    let d = child.context;
    &&& m.symbol == code && m.instance == instance
    &&& forall|k: int| #[trigger] (d.inputs)(k) == argument(row, m.captures, k)
    &&& d.world.control == initial(m.facts.carried@)
    &&& last(m, child).at matches At::Left(s)
        && effects == emitted(m, child)
        && s.values == match (world.exception)(calls) {
            Some(error) => seq![bit(true), error],
            None => seq![bit(false), (world.answer)(calls)],
        }
}

// A call's environment and arguments determine the callee's inputs. The world
// inside the callee can depend on the caller's entire history.
pub(super) struct Frame {
    pub(super) index: int,
    pub(super) context: Context,
    pub(super) calls: Map<int, Frame>,
    // A finite prefix may stop at a transfer. A delivered call must have exited.
    pub(super) next: Option<Box<Frame>>,
    pub(super) effects: spec_fn(History) -> History,
}

pub(super) open spec fn last(f: Mir, frame: Frame) -> Machine
    decreases frame
{
    match frame.next {
        Some(next) => last(f, *next),
        None => at(f, frame.context, f.body.len() as int),
    }
}

pub(super) open spec fn emitted(f: Mir, frame: Frame) -> History
    decreases frame
{
    let here = expand(history(at(f, frame.context, f.body.len() as int).at), frame.effects);
    match frame.next {
        Some(next) => here + emitted(f, *next),
        None => here,
    }
}

pub(super) open spec fn source_emitted(h: Hir, frame: Frame) -> History
    decreases frame
{
    let here = expand(source::behavior(h, frame.context)->0.history, frame.effects);
    match frame.next {
        Some(next) => here + source_emitted(h, *next),
        None => here,
    }
}

pub(super) open spec fn transfers(frame: Frame) -> nat
    decreases frame
{
    match frame.next { Some(next) => 1 + transfers(*next), None => 0 }
}

pub(super) open spec fn execution(ms: Seq<Mir>, frame: Frame) -> bool
    decreases frame
{
    &&& 0 <= frame.index < ms.len()
    &&& ({
        let f = ms[frame.index];
        let c = frame.context;
        &&& primitives(f, c.world)
        &&& frame.next matches Some(next) ==> {
            &&& next.index == frame.index
            &&& at(f, c, f.body.len() as int).at matches At::Left(s)
                && repeats(s) && next.context == advance(c, s)
            &&& execution(ms, *next)
        }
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
            control: c.world.control, base: c.world.base,
            filled: c.world.filled,
            exception: c.world.exception,
            answer: |h: History| if response(f, h, (c.world.answer)(h)) {
                (c.world.answer)(h)
            } else { (witness.world.answer)(h) },
        },
    }
}

proof fn complete(f: Mir, c: Context)
    requires exists|d: Context| admits(&f.facts, d), inputs(f.facts.inputs@, c), primitives(f, c.world),
        header_invariant(f.facts.carried@, c.world.control)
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

pub(super) open spec fn history(at: At) -> History {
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

pub(super) open spec fn agrees_at(h: Hir, ms: Seq<Mir>, frame: Frame) -> bool {
    let c = frame.context;
    let m = ms[frame.index];
    &&& source_emitted(h, frame) == emitted(m, frame)
    &&& last(m, frame).at matches At::Left(s)
        && observe(source_step(h), c, transfers(frame)) matches Some(t) && s.values == t.values
    &&& observe(source_step(h), c, transfers(frame)) == observe(target_step(h, m), c, transfers(frame))
    &&& source::behavior(h, c) is Some
    &&& source::behavior(h, c) == target::behavior(m, h.captures.len() as int, h.params.len() as int, c)
}

// A return defines the SSA result. A throw bypasses that definition and either
// exits unchanged or passes the payload to the landing pad as its block argument.
pub(super) open spec fn delivered(f: Mir, frame: Frame, i: int, m: Mir) -> bool {
    let c = frame.context;
    let child = frame.calls[i];
    let before = at(f, c, i);
    let after = at(f, c, i + 1);
    let done = last(m, child);
    match (before.at, f.body[i], done.at) {
        (At::Running(s), MirOp::Invoke(id, _, _, _, handler), At::Left(exit)) => {
            let value = exit.values[1];
            let h = history(after.at);
            &&& expand(h, frame.effects) == expand(s.history, frame.effects) + emitted(m, child)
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
            let done = last(m, child);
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
pub(super) open spec fn all_calls(sources: Seq<Hir>, ms: Seq<Mir>, frame: Frame) -> bool
    decreases frame, 1int
{
    &&& descendants(sources, ms, frame, ms[frame.index].body.len() as int)
    &&& frame.next matches Some(next) ==> all_calls(sources, ms, *next)
        && exists|k: int| 0 <= k < sources.len() && (#[trigger] sources[k]).symbol == ms[next.index].symbol
            && agrees_at(sources[k], ms, *next)
}

pub(super) open spec fn descendants(sources: Seq<Hir>, ms: Seq<Mir>, frame: Frame, n: int) -> bool
    decreases frame, 0int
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
            &&& all_calls(sources, ms, child)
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
            &&& all_calls(sources, ms, child)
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
    hide(Machine::step);
    hide(source::behavior);
    hide(target::behavior);
    hide(target::run);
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
        assert(sources.contains(sources[source]));
        initializes(m.facts.carried@);
        compose(sources, ms, k, sources[source], d, child);
        assert(agrees_at(sources[source], ms, child));
        deliver(f, frame, i, m);
        assert(callee(ms, m)) by { assert(ms[j].body[i] is Invoke); }
        if (c.world.exception)(calls) is None { assert(output(m, answer)); }
        assert(calls.last() == called(Operator::Call(m.symbol), row));
    }
}

// Induct over the tree of calls and transfers, then over instructions.
proof fn trace(sources: Seq<Hir>, ms: Seq<Mir>, j: int, c: Context, frame: Frame, n: int)
    requires
        linked(sources, ms), 0 <= j < ms.len(), 0 <= n <= ms[j].body.len(),
        inputs(ms[j].facts.inputs@, c), header_invariant(ms[j].facts.carried@, c.world.control),
        execution(ms, frame), frame.index == j, frame.context == c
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
        linked(sources, ms), sources.contains(h), 0 <= j < ms.len(), signature(h, ms[j]), refines(h, ms[j], Scope::Typed),
        inputs(ms[j].facts.inputs@, c), header_invariant(ms[j].facts.carried@, c.world.control),
        execution(ms, frame), frame.index == j, frame.context == c
    ensures
        agrees_at(h, ms, frame),
        all_calls(sources, ms, frame),
        result(ms, ms[j], last(ms[j], frame))
    decreases frame, 1int, 0int
{
    hide(Machine::step);
    hide(source::exec);
    hide(target::run);
    hide(agrees);
    hide(satisfies);
    let f = ms[j];
    let repaired = completion(f, c);
    complete(f, c);
    trace(sources, ms, j, c, frame, f.body.len() as int);
    assert(f.body@.take(f.body.len() as int) =~= f.body@);
    assert(source::behavior(h, repaired) is Some);
    replay(h.body, source::scope(h), source::entry(h, c), repaired.world, c.world);
    assert(source::behavior(h, c) == target::behavior(f, h.captures.len() as int, h.params.len() as int, c));
    let s = source::behavior(h, c)->0;
    assert(at(f, c, f.body.len() as int).at == At::Left(s));
    if let Some(next) = frame.next {
        assert(next.context == advance(c, s));
        assert(target::valid_exit(f.facts.carried@, s));
        compose(sources, ms, j, h, next.context, *next);
        assert(agrees_at(h, ms, *next));
        assert(sources[sources.index_of(h)] == h);
        assert(exists|k: int| 0 <= k < sources.len()
            && (#[trigger] sources[k]).symbol == ms[next.index].symbol && agrees_at(sources[k], ms, *next));
        assert(all_calls(sources, ms, *next));
        assert(descendants(sources, ms, frame, ms[frame.index].body.len() as int));
        assert(all_calls(sources, ms, frame));
        assert(observe(source_step(h), c, transfers(frame)) == crate::iteration::prepend(s.history,
            observe(source_step(h), next.context, transfers(*next))));
        assert(observe(target_step(h, f), c, transfers(frame)) == crate::iteration::prepend(s.history,
            observe(target_step(h, f), next.context, transfers(*next))));
    }
}

// The only input contract here is the host conversion recorded in the source.
pub(super) open spec fn exports_refine(sources: Seq<Hir>, ms: Seq<Mir>) -> bool {
    forall|i: int, frame: Frame| 0 <= i < sources.len() && #[trigger] execution(ms, frame)
        && ms[frame.index].symbol == (#[trigger] sources[i]).symbol && ms[frame.index].linkage is Export
        && frame.context.world.control == initial(ms[frame.index].facts.carried@)
        && converted(sources[i], frame.context) ==> agrees_at(sources[i], ms, frame)
            && all_calls(sources, ms, frame)
}

pub(super) proof fn exports(sources: Seq<Hir>, ms: Seq<Mir>)
    requires linked(sources, ms)
    ensures exports_refine(sources, ms)
{
    assert forall|i: int, frame: Frame| 0 <= i < sources.len() && #[trigger] execution(ms, frame)
        && ms[frame.index].symbol == (#[trigger] sources[i]).symbol && ms[frame.index].linkage is Export
        && frame.context.world.control == initial(ms[frame.index].facts.carried@)
        && converted(sources[i], frame.context) implies agrees_at(sources[i], ms, frame)
            && all_calls(sources, ms, frame) by {
        let j = frame.index;
        let k = choose|k: int| 0 <= k < sources.len() && signature(#[trigger] sources[k], ms[j])
            && refines(sources[k], ms[j], Scope::Typed);
        assert(k == i);
        let (f, c, h) = (ms[j], frame.context, sources[i]);
        assert forall|p: int| 0 <= p < f.facts.inputs.len() implies satisfies(#[trigger] f.facts.inputs[p], (c.inputs)(p)) by {
            assert(fits(h.converted[p], (c.inputs)(p)));
        }
        assert(sources.contains(sources[i]));
        initializes(f.facts.carried@);
        compose(sources, ms, j, h, c, frame);
    }
}

}
