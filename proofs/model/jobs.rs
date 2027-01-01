use crate::structure::Shape;
use super::language::*;
use crate::allocation;
use vstd::prelude::*;

verus! {

pub struct State {
    pub store: Store,
    pub functions: Functions,
    pub published: Set<FunctionId>,
    pub heap: Heap,
    pub ready: Seq<Job>,
    pub issued: nat,
    pub pending: Map<nat, Wait>,
}

pub enum Input { Call(nat, Data), Invoke(FunctionId), Same(FunctionId, FunctionId), Run, Complete(nat, bool, Atom) }
pub enum Status { Active, Waiting, Idle }

pub open spec fn jobs(q: Seq<Job>, ctx: Context) -> bool {
    forall |i: int| 0 <= i < q.len() ==> #[trigger] q[i].valid(ctx)
}

pub open spec fn valid(s: State, ctx: Context) -> bool {
    let live = ctx.at(s.store);
    &&& extends(ctx.store, s.store)
    &&& valid_heap(s.heap, s.store)
    &&& forall |c: Cell| ctx.store.len() <= c.identity < s.store.len() ==>
        #[trigger] s.heap.contains_key(c)
    &&& jobs(s.ready, live)
    &&& callable_objects(s.functions, live)
    &&& forall |f: FunctionId| #[trigger] s.published.contains(f) ==> f.live(s.functions)
    &&& forall |id: nat| #[trigger] s.pending.contains_key(id) ==> {
        &&& id < s.issued
        &&& prepared(s.pending[id], live)
    }
}

pub open spec fn initial(h: Header) -> State {
    State {
        store: h.signatures.store, functions: Seq::empty(), published: Set::empty(), heap: Heap::empty(),
        ready: seq![h.initial], issued: 0, pending: Map::empty(),
    }
}

pub open spec fn status(s: State) -> Status {
    if s.ready.len() > 0 { Status::Active }
    else if s.pending.dom().is_empty() { Status::Idle }
    else { Status::Waiting }
}

pub struct Observation {
    pub status: Status,
    pub pending: Set<nat>,
    pub published: Set<FunctionId>,
}

pub open spec fn observe(s: State) -> Observation {
    Observation { status: status(s), pending: s.pending.dom(), published: s.published }
}

pub open spec fn permitted(h: Header, o: Observation, x: Input) -> bool {
    match x {
        Input::Call(i, v) => o.status == Status::Idle && argument(h, i, v),
        Input::Invoke(f) => o.status == Status::Idle && o.published.contains(f),
        Input::Same(a, b) => o.status == Status::Idle && o.published.contains(a) && o.published.contains(b),
        Input::Run => o.status == Status::Active,
        Input::Complete(id, ok, v) => o.status != Status::Active && o.pending.contains(id)
            && completion(h, ok, v),
    }
}

pub open spec fn legal(h: Header, s: State, x: Input) -> bool { permitted(h, observe(s), x) }

pub open spec fn enqueue(q: Seq<Job>, e: Effect) -> Seq<Job> {
    let tail = q.skip(1);
    let queued = match e.later { None => tail, Some(j) => tail.push(j) };
    match e.now() { None => queued, Some(j) => seq![j] + queued }
}

pub open spec fn commit(s: State, e: Effect) -> State {
    State {
        store: e.after(s.store),
        functions: if e.created.len() == 0 { s.functions } else { s.functions + e.created },
        published: match e.event {
            Event::Publish(fs) => s.published.union(fs.to_set()),
            _ => s.published,
        },
        heap: if e.writes == Heap::empty() { s.heap } else { s.heap.union_prefer_right(e.writes) },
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
        Input::Invoke(f) => (Event::Silent, State {
            ready: seq![f.entry(s.functions).bind(Data::Atom(Atom::Undefined))], ..s
        }),
        Input::Same(a, b) => (a.same(b), s),
        Input::Run => {
            let e = source_effect(p, s.ready[0], s.heap, s.issued, s.store, s.functions);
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
        enqueue(q, e).len() == q.len() - 1 + (e.now() is Some) as int + (e.later is Some) as int,
        e.now() matches Some(j) ==> enqueue(q, e)[0] == j,
        e.later matches Some(j) ==> enqueue(q, e).last() == j,
        forall |i: int| 0 < i < q.len() ==> #[trigger] q[i] ==
            enqueue(q, e)[i - 1 + (e.now() is Some) as int]
{
    let tail = q.skip(1);
    assert forall |i: int| 0 < i < q.len() implies #[trigger] q[i] ==
        enqueue(q, e)[i - 1 + (e.now() is Some) as int] by {
        assert(tail[i - 1] == q[i]);
    }
}

pub proof fn preserves(s: State, e: Effect, ctx: Context, n: nat)
    requires valid(s, ctx), s.ready.len() > 0, links(e, ctx.at(s.store), n, s.functions)
    ensures
        valid(commit(s, e), ctx),
        extends(s.store, commit(s, e).store),
        extends(s.functions, commit(s, e).functions),
        assigned(s.store, n) ==> assigned(commit(s, e).store, n),
        forall |c: Cell| #[trigger] c.read(commit(s, e).heap) ==
            if e.writes.contains_key(c) { e.writes[c] } else { c.read(s.heap) }
{
    let t = commit(s, e);
    let old = ctx.at(s.store);
    let next = ctx.at(t.store);
    assert(extends(s.store, t.store));
    assert forall |c: Cell| t.heap.contains_key(c) implies c.admits(t.store, #[trigger] t.heap[c]) by {
        if !e.writes.contains_key(c) {
            assert(c.admits(s.store, s.heap[c]));
            assert(t.store[c.identity as int] == s.store[c.identity as int]);
        }
    }
    assert forall |c: Cell| ctx.store.len() <= c.identity < t.store.len() implies
        #[trigger] t.heap.contains_key(c) by {
        if c.live(s.store) { assert(s.heap.contains_key(c)); }
        else { assert(e.writes.contains_key(c)); }
    }
    if assigned(s.store, n) {
        assert forall |i: int| 0 <= i < t.store.len() implies (#[trigger] t.store[i]).region < n by {
            if i < s.store.len() { assert(s.store[i].region < n); }
            else { assert(e.writes.contains_key(Cell { identity: i as nat })); }
        }
    }
    allocation::transitive(ctx.store, s.store, t.store);
    let q = s.ready;
    fifo(q, e);
    assert forall |i: int| 0 <= i < t.ready.len() implies #[trigger] t.ready[i].valid(next) by {
        let k = i + 1 - (e.now() is Some) as int;
        if 0 < k < q.len() {
            assert(q[k].valid(old));
            allocation::retain(q[k].call, q[k].arg.shape(), old, t.store);
            assert(q[k] == t.ready[i]);
        }
    }
    assert(extends(s.functions, t.functions));
    assert forall |i: int| 0 <= i < t.functions.len() implies
        #[trigger] t.functions[i].accepts(next, Shape::Atom) by {
        if i < s.functions.len() {
            allocation::retain(s.functions[i], Shape::Atom, old, t.store);
        } else {
            assert(t.functions[i] == e.created[i - s.functions.len()]);
        }
    }
    assert forall |f: FunctionId| #[trigger] t.published.contains(f) implies f.live(t.functions) by {
        if !s.published.contains(f) {
            let fs = e.event->Publish_0;
            assert(fs.contains(f));
            let i = choose |i: int| 0 <= i < fs.len() && fs[i] == f;
            assert(fs[i].live(s.functions));
        }
    }
    assert forall |id: nat| #[trigger] t.pending.contains_key(id) implies
        id < t.issued && prepared(t.pending[id], next) by {
        if id != s.issued || e.request is None {
            assert(s.pending.contains_key(id));
            allocation::retain_wait(s.pending[id], old, t.store);
        }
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
    let ctx = ctx.at(s.store);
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
    ensures valid(source(p, s, x).1, p.header.signatures),
        extends(s.store, source(p, s, x).1.store),
        extends(s.functions, source(p, s, x).1.functions),
        assigned(s.store, p.header.regions) ==> assigned(source(p, s, x).1.store, p.header.regions),
        s.published.subset_of(source(p, s, x).1.published)
{
    let ctx = p.header.signatures;
    match x {
        Input::Run => {
            let j = s.ready[0];
            assert(j.valid(ctx.at(s.store)));
            block_lowering(p, j, s.heap, s.issued, s.store, s.functions);
            preserves(s, source_effect(p, j, s.heap, s.issued, s.store, s.functions), ctx, p.header.regions);
        },
        Input::Call(i, v) => {
            let t = source(p, s, x).1;
            let f = p.header.exports[i as int];
            allocation::retain(f, v.shape(), ctx, s.store);
            assert(t.ready[0] == f.bind(v));
        },
        Input::Same(..) => (),
        Input::Invoke(f) => {
            assert(f.entry(s.functions).accepts(ctx.at(s.store), Shape::Atom));
            assert(source(p, s, x).1.ready[0] == f.entry(s.functions).bind(Data::Atom(Atom::Undefined)));
        },
        Input::Complete(id, ok, v) => host_order(s, ctx, id, ok, v),
    }
}

pub proof fn progress(h: Header, s: State)
    requires interface(h)
    ensures
        status(s) == Status::Active ==> legal(h, s, Input::Run),
        status(s) == Status::Waiting ==> exists |id: nat, ok: bool, v: Atom|
            #[trigger] legal(h, s, Input::Complete(id, ok, v)),
        status(s) == Status::Idle ==> s.ready.len() == 0 && s.pending.dom().is_empty()
{
    if status(s) == Status::Waiting {
        let id = choose |id: nat| s.pending.dom().contains(id);
        let (ok, v) = choose |ok: bool, v: Atom| completion(h, ok, v);
        assert(legal(h, s, Input::Complete(id, ok, v)));
    }
}

pub proof fn callable(h: Header, s: State, i: nat)
    requires interface(h), i < h.exports.len(), status(s) == Status::Idle
    ensures exists |v: Data| #[trigger] legal(h, s, Input::Call(i, v))
{
    assert(callable_export(h, i));
    let v = choose |v: Data| argument(h, i, v);
    assert(legal(h, s, Input::Call(i, v)));
}

}
