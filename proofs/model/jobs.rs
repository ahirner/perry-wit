use crate::structure::Shape;
use super::language::*;
use vstd::prelude::*;

verus! {

pub struct State {
    pub heap: Heap,
    pub ready: Seq<Job>,
    pub issued: nat,
    pub pending: Map<nat, Wait>,
}

pub enum Input { Call(nat, Data), Run, Complete(nat, bool, Atom) }
pub enum Status { Active, Waiting, Idle }

pub open spec fn jobs(q: Seq<Job>, ctx: Context) -> bool {
    forall |i: int| 0 <= i < q.len() ==> #[trigger] q[i].valid(ctx)
}

pub open spec fn valid(s: State, ctx: Context) -> bool {
    &&& valid_heap(s.heap)
    &&& jobs(s.ready, ctx)
    &&& forall |id: nat| #[trigger] s.pending.contains_key(id) ==> {
        &&& id < s.issued
        &&& prepared(s.pending[id], ctx)
    }
}

pub open spec fn initial(h: Header) -> State {
    State { heap: Map::empty(), ready: seq![h.initial], issued: 0, pending: Map::empty() }
}

pub open spec fn status(s: State) -> Status {
    if s.ready.len() > 0 { Status::Active }
    else if s.pending.dom().is_empty() { Status::Idle }
    else { Status::Waiting }
}

pub open spec fn legal(h: Header, s: State, x: Input) -> bool {
    match x {
        Input::Call(i, v) => status(s) == Status::Idle && i < h.exports.len()
            && h.exports[i as int].accepts(h.signatures, v.shape()),
        Input::Run => s.ready.len() > 0,
        Input::Complete(id, _, _) => s.ready.len() == 0 && s.pending.contains_key(id),
    }
}

pub open spec fn enqueue(q: Seq<Job>, e: Effect) -> Seq<Job> {
    let tail = q.skip(1);
    let queued = match e.later { None => tail, Some(j) => tail.push(j) };
    match e.now { None => queued, Some(j) => seq![j] + queued }
}

pub open spec fn commit(s: State, e: Effect) -> State {
    State {
        heap: match e.write { Some(w) => s.heap.insert(w.place, w.value), None => s.heap },
        ready: enqueue(s.ready, e),
        issued: if e.request is Some { s.issued + 1 } else { s.issued },
        pending: match e.request {
            Some(w) => s.pending.insert(s.issued, w),
            None => s.pending,
        },
    }
}

pub open spec fn reactions(w: Wait, ok: bool, v: Atom) -> Seq<Job> {
    Seq::new(w.len(), |i: int|
        (if ok { w[i].fulfilled } else { w[i].rejected }).bind(Data::Atom(v)))
}

pub open spec fn settle(s: State, id: nat, ok: bool, v: Atom) -> State {
    State {
        ready: reactions(s.pending[id], ok, v),
        pending: s.pending.remove(id),
        ..s
    }
}

pub type Step = (Event, State);

pub open spec fn source(p: Source, s: State, x: Input) -> Step {
    match x {
        Input::Call(i, v) => (Event::Silent, State {
            ready: seq![p.header.exports[i as int].bind(v)], ..s
        }),
        Input::Run => {
            let e = source_effect(p, s.ready[0], s.heap, s.issued);
            (e.event, commit(s, e))
        },
        Input::Complete(id, ok, v) => (Event::Silent, settle(s, id, ok, v)),
    }
}

pub proof fn start(p: Source)
    requires typed(p)
    ensures valid(initial(p.header), p.header.signatures),
        legal(p.header, initial(p.header), Input::Run)
{
    let s = initial(p.header);
    assert(s.ready[0] == p.header.initial);
}

pub proof fn fifo(q: Seq<Job>, e: Effect)
    requires q.len() > 0
    ensures
        enqueue(q, e).len() == q.len() - 1 + (e.now is Some) as int + (e.later is Some) as int,
        e.now matches Some(j) ==> enqueue(q, e)[0] == j,
        e.later matches Some(j) ==> enqueue(q, e).last() == j,
        forall |i: int| 0 < i < q.len() ==> #[trigger] q[i] ==
            enqueue(q, e)[i - 1 + (e.now is Some) as int]
{
    let tail = q.skip(1);
    assert forall |i: int| 0 < i < q.len() implies #[trigger] q[i] ==
        enqueue(q, e)[i - 1 + (e.now is Some) as int] by {
        assert(tail[i - 1] == q[i]);
    }
}

pub proof fn preserves(s: State, e: Effect, ctx: Context, n: nat)
    requires valid(s, ctx), s.ready.len() > 0, links(e, ctx, n)
    ensures valid(commit(s, e), ctx),
        e.write matches Some(w) ==> w.place.read(commit(s, e).heap) == w.value,
        forall |c: Cell| (e.write matches Some(w) ==> w.place != c) ==>
            #[trigger] c.read(commit(s, e).heap) == c.read(s.heap)
{
    let t = commit(s, e);
    let q = s.ready;
    fifo(q, e);
    assert forall |i: int| 0 <= i < t.ready.len() implies #[trigger] t.ready[i].valid(ctx) by {
        let k = i + 1 - (e.now is Some) as int;
        if 0 < k < q.len() {
            assert(q[k].valid(ctx));
            assert(q[k] == t.ready[i]);
        }
    }
    assert forall |id: nat| t.pending.contains_key(id) implies
        id < t.issued && prepared(#[trigger] t.pending[id], ctx) by {
        if id != s.issued || e.request is None {
            assert(s.pending.contains_key(id));
            assert(prepared(s.pending[id], ctx));
        }
    }
    assert forall |c: Cell| t.heap.contains_key(c) implies c.admits(#[trigger] t.heap[c]) by {
        if s.heap.contains_key(c) { assert(c.admits(s.heap[c])); }
    }
}

pub proof fn host_order(s: State, ctx: Context, id: nat, ok: bool, v: Atom)
    requires valid(s, ctx), s.ready.len() == 0, s.pending.contains_key(id)
    ensures valid(settle(s, id, ok, v), ctx),
        !settle(s, id, ok, v).pending.contains_key(id),
        settle(s, id, ok, v).ready.len() == s.pending[id].len(),
        forall |i: int| 0 <= i < s.pending[id].len() ==>
            #[trigger] settle(s, id, ok, v).ready[i] ==
                (if ok { s.pending[id][i].fulfilled } else { s.pending[id][i].rejected }).bind(Data::Atom(v))
{
    let t = settle(s, id, ok, v);
    let w = s.pending[id];
    assert(prepared(w, ctx));
    assert forall |i: int| 0 <= i < t.ready.len() implies #[trigger] t.ready[i].valid(ctx) by {
        assert(w[i].fulfilled.accepts(ctx, Shape::Atom) && w[i].rejected.accepts(ctx, Shape::Atom));
    }
    assert forall |k: nat| t.pending.contains_key(k) implies
        k < t.issued && prepared(#[trigger] t.pending[k], ctx) by {
        assert(s.pending.contains_key(k)); assert(prepared(s.pending[k], ctx));
    }
}

pub proof fn preservation(p: Source, s: State, x: Input)
    requires typed(p), valid(s, p.header.signatures), legal(p.header, s, x)
    ensures valid(source(p, s, x).1, p.header.signatures)
{
    let ctx = p.header.signatures;
    match x {
        Input::Run => {
            let j = s.ready[0];
            assert(j.valid(ctx));
            block_lowering(p, j, s.heap, s.issued);
            preserves(s, source_effect(p, j, s.heap, s.issued), ctx, p.header.regions);
        },
        Input::Call(i, v) => {
            let t = source(p, s, x).1;
            assert(t.ready[0] == p.header.exports[i as int].bind(v));
        },
        Input::Complete(id, ok, v) => host_order(s, ctx, id, ok, v),
    }
}

pub proof fn progress(h: Header, s: State)
    ensures
        status(s) == Status::Active ==> legal(h, s, Input::Run),
        status(s) == Status::Waiting ==> exists |id: nat| #[trigger] legal(h, s, Input::Complete(id, true, Atom::Null)),
        status(s) == Status::Idle ==> s.ready.len() == 0 && s.pending.dom().is_empty()
{
    if status(s) == Status::Waiting {
        let id = choose |id: nat| s.pending.dom().contains(id);
        assert(legal(h, s, Input::Complete(id, true, Atom::Null)));
    }
}

pub open spec fn sample(t: Shape) -> Data
    decreases t
{
    match t {
        Shape::End => Data::End,
        Shape::Atom => Data::Atom(Atom::Null),
        Shape::Field(k, x, xs) => Data::Field(k, Box::new(sample(*x)), Box::new(sample(*xs))),
        Shape::Variant(x) => Data::Variant(0, Box::new(sample(*x))),
        Shape::Named(id, x) => Data::Named(id, Box::new(sample(*x))),
    }
}

pub proof fn shape_inhabited(t: Shape)
    ensures sample(t).shape() == t
    decreases t
{
    match t {
        Shape::Field(_, x, xs) => { shape_inhabited(*x); shape_inhabited(*xs); }
        Shape::Variant(x) | Shape::Named(_, x) => shape_inhabited(*x),
        _ => (),
    }
}

pub proof fn callable(h: Header, s: State, i: nat)
    requires interface(h), i < h.exports.len(), status(s) == Status::Idle
    ensures exists |v: Data| #[trigger] legal(h, s, Input::Call(i, v))
{
    let f = h.exports[i as int];
    let t = h.signatures[f.pc as int].arg;
    shape_inhabited(t);
    assert(legal(h, s, Input::Call(i, sample(t))));
}

}
