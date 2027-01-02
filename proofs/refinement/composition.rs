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
    forall|i: int| 0 <= i < kinds.len() ==> satisfies(#[trigger] kinds[i], (c.inputs)(i))
}

pub open spec fn converted(h: Hir, c: Context) -> bool {
    forall|i: int| 0 <= i < h.converted.len() ==> fits(#[trigger] h.converted[i], (c.inputs)(i))
}

pub open spec fn response(f: Mir, h: History, x: Data) -> bool {
    forall|k: int| 0 <= k < f.facts.answers.len() && h.len() > 0
        && applies(#[trigger] f.facts.answers[k], h.last()) ==> matches_answer(f.facts.answers[k], x)
}

pub open spec fn primitives(f: Mir, w: World) -> bool {
    forall|h: History| h.len() > 0 && !(h.last().operator is Call) ==>
        response(f, h, #[trigger] (w.answer)(h))
}

pub open spec fn at(f: Mir, c: Context, n: int) -> Machine {
    target::run(f.body@.take(n), target::begin(f.args@, f.captures as int, c), c.world)
}

pub open spec fn returns(f: Mir, c: Context, x: Data) -> bool {
    at(f, c, f.body.len() as int).at matches At::Left(s)
        && s.values == seq![bit(false), x]
}

pub open spec fn invocation(m: Mir, code: usize, instance: usize, row: Data, d: Context, x: Data) -> bool {
    &&& m.symbol == code && m.instance == instance
    &&& forall|k: int| 0 <= k < m.facts.inputs.len() ==>
        #[trigger] (d.inputs)(k) == argument(row, m.captures, k)
    &&& returns(m, d, x)
}

// A call's environment and arguments determine the callee's inputs. The world
// inside the callee can depend on the caller's entire history.
pub struct Frame {
    pub index: int,
    pub context: Context,
    pub calls: Map<int, Frame>,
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
                (At::Running(h), MirOp::Operate(_, Operator::Call(code), x, Some(instance))) => {
                    let row = state.values[x];
                    let calls = h.push(called(Operator::Call(code), row));
                    let child = frame.calls[i];
                    &&& state.values.contains_key(x)
                    &&& frame.calls.contains_key(i)
                    &&& execution(ms, child)
                    &&& invocation(ms[child.index], code, instance, row, child.context, (c.world.answer)(calls))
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

spec fn history(at: At) -> History {
    match at {
        At::Running(h) => h,
        At::Left(s) | At::Jump(_, s) => s.history,
        At::Stuck => Seq::empty(),
    }
}

spec fn result(ms: Seq<Mir>, f: Mir, state: Machine) -> bool {
    state.at matches At::Left(s) ==> (callee(ms, f) && s.values[0] == bit(false) ==> output(f, s.values[1]))
}

proof fn step(f: Mir, c: Context, ms: Seq<Mir>, state: Machine, op: MirOp)
    requires
        same_primitives(completion(f, c).world, c.world),
        agrees(completion(f, c).world, c.world, history(state.at)),
        result(ms, f, state),
        state.at is Running ==> site(ms, f, op, state.values),
        match (state.at, op) {
            (At::Running(h), MirOp::Operate(_, Operator::Call(code), x, _)) => {
                let calls = h.push(called(Operator::Call(code), state.values[x]));
                response(f, calls, (c.world.answer)(calls))
            },
            _ => true,
        }
    ensures
        state.step(op, c.world) == state.step(op, completion(f, c).world),
        agrees(completion(f, c).world, c.world, history(state.step(op, c.world).at)),
        result(ms, f, state.step(op, c.world)),
{
    let a = completion(f, c).world;
    if let At::Running(h) = state.at {
        match op {
            MirOp::Operate(_, op, x, _) => {
                if op is Call {
                    let call = called(op, state.values[x]);
                    assert((a.answer)(h.push(call)) == (c.world.answer)(h.push(call)));
                    extend(a, c.world, h, call);
                } else {
                    primitive(a, c.world, op, state.values[x], h);
                }
            },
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

// Agreement includes every internal invocation actually reached, even
// when the caller ignores the result.
pub open spec fn descendants(sources: Seq<Hir>, ms: Seq<Mir>, frame: Frame, n: int) -> bool
    decreases frame
{
    let f = ms[frame.index];
    forall|i: int| 0 <= i < n && at(f, frame.context, i).at is Running
        && (#[trigger] f.body[i] matches MirOp::Operate(_, Operator::Call(_), _, Some(_))) ==> {
            let child = frame.calls[i];
            let m = ms[child.index];
            &&& frame.calls.contains_key(i)
            &&& exists|k: int| 0 <= k < sources.len() && (#[trigger] sources[k]).symbol == m.symbol
                && agrees_at(sources[k], ms, child)
            &&& descendants(sources, ms, child, m.body.len() as int)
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
    hide(perform);
    hide(source::behavior);
    hide(refines);
    hide(Machine::instruction);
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
    if let (At::Running(h), MirOp::Operate(_, Operator::Call(code), x, Some(instance))) = (state.at, op) {
        let row = state.values[x];
        let calls = h.push(called(Operator::Call(code), row));
        let answer = (c.world.answer)(calls);
        assert(frame.calls.contains_key(n - 1));
        let child = frame.calls[n - 1];
        let (k, d) = (child.index, child.context);
        assert(execution(ms, child));
        assert(invocation(ms[k], code, instance, row, d, answer));
        let t = choose|t: int| 0 <= t < ms.len() && (#[trigger] ms[t]).instance == instance
            && ms[t].symbol == code && accepts(ms[t], row) && supplies(f.facts, ms[t], row);
        assert(t == k) by {
            if k < t { assert(crate::module::distinct(ms[t], ms[k])); }
            if t < k { assert(crate::module::distinct(ms[k], ms[t])); }
        }
        let m = ms[k];
        assert forall|p: int| 0 <= p < m.facts.inputs.len() implies
            satisfies(#[trigger] m.facts.inputs[p], (d.inputs)(p)) by {
            assert((d.inputs)(p) == argument(row, m.captures, p));
        }
        let source = choose|p: int| 0 <= p < sources.len() && signature(#[trigger] sources[p], m)
            && refines(sources[p], m, Scope::Typed);
        compose(sources, ms, k, sources[source], d, child);
        assert(agrees_at(sources[source], ms, child));
        assert(callee(ms, m)) by { assert(ms[j].body[n - 1] == op); }
        assert(output(m, answer));
        assert(response(f, calls, answer)) by {
            assert(calls.last() == called(Operator::Call(m.symbol), row));
        }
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
    let values = Seq::new(source::scope(h).len(), |i: int| (c.inputs)(i));
    let s = Store { values, history: Seq::empty() };
    replay(crate::bindings::body(h, 0), source::scope(h), s, repaired.world, c.world);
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
