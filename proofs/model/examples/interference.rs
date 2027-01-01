use super::*;
use crate::analysis::{Interval, inductive, reachable};

verus! {

spec fn microtasks() -> Source {
    script(seq![
        block(literal(big(1)), Action::Store(0, Dest::Local(1))),
        block(literal(big(0)), Action::Queue(Dest::Local(3), Dest::Local(2))),
        block(literal(big(1)), Action::Await(Dest::Local(4))),
        block(literal(big(4294967296)), Action::Store(0, Dest::Local(5))),
        block(get(1), Action::Return),
        block(literal(Atom::Null), Action::Return),
    ], seq![at(0)])
}

spec fn range() -> Interval {
    Interval::singleton(1).hull(Interval::singleton(4294967296))
}

proof fn bounded(xs: History)
    ensures
        typed(microtasks()),
        replay(microtasks().header, guest(microtasks()), xs) matches Some((_, s))
            ==> range().covers(cell())(s)
{
    let p = microtasks();
    let h = p.header;
    let ctx = h.signatures;
    entry(p);
    names_become_slots(h.initial, Heap::empty());
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5);
        assert(b.operand.typed(ctx.code[k].frame()));
        assert forall |j: Job, heap: Heap, id: nat, live: Store, objects: Functions|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(heap, live) implies
            links(#[trigger] b.action.effect(j.call.env, heap, b.operand.eval(j.frame(heap)), id, live, objects),
                ctx.at(live), 1, objects) by {}
    }
    assert forall |j: Job, heap: Heap, id: nat, live: Store, objects: Functions|
        extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(heap, live)
        && #[trigger] source_effect(p, j, heap, id, live, objects).writes.contains_key(cell())
        implies range().gamma().contains(atom(source_effect(p, j, heap, id, live, objects).writes[cell()])) by {
        let k = j.call.pc;
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5);
        let value = source_effect(p, j, heap, id, live, objects).writes[cell()];
        assert(value == big(1) || value == big(4294967296));
        Interval::singleton(1).sound(Interval::singleton(4294967296), 256, value, big(1));
    }
    range().writes(p, cell());
    reachable(p, range().covers(cell()), xs);
}

spec fn suspended() -> History { seq![Input::Run, Input::Run, Input::Run] }

spec fn tasks() -> Seq<Job> { seq![at(3).bind(atom(big(0))), at(4).bind(atom(big(1)))] }

spec fn before_await() -> State {
    stored(1, seq![at(2).bind(atom(big(0))), at(3).bind(atom(big(0)))])
}

proof fn await_order()
    ensures slot_step(lower(microtasks()), general(1), before_await(), Input::Run)
        matches Some(t) && t.1.ready =~= tasks()
{
    let p = microtasks();
    let s = before_await();
    let j = s.ready[0];
    bounded(Seq::empty());
    assert(j.call == at(2));
    assert(s.ready[1].call == at(3));
    assert(j.valid(p.header.signatures));
    assert(p.header.signatures.store[0] == shared());
    block_lowering(p, j, s.heap, 0, s.store, s.functions);
}

proof fn cannot_resume_inline()
    ensures ({
        let p = microtasks();
        let h = p.header;
        &&& typed(p)
        &&& replay(h, guest(p), suspended()) == Some((Event::Silent, stored(1, tasks())))
        &&& replay(h, compiled(lower(p), general(1)), suspended()) matches Some(u)
            && u.1.ready[0].call == at(3) && u.1.ready[1].call == at(4)
    })
{
    let p = microtasks();
    let h = p.header;
    let r = guest(p);
    let s = initial(h);
    let x = Input::Run;
    let t = stored(1, seq![at(1).bind(atom(big(1)))]);
    let u = before_await();
    await_order();
    bounded(suspended());
    initialized(h, r);
    last_step(h, r, Seq::empty(), x, (Event::Silent, s));
    assert(s.ready[0] == h.initial);
    assert(r(s, x).unwrap().1.ready =~= t.ready);
    assert(r(s, x).unwrap().1.heap =~= t.heap);
    last_step(h, r, seq![x], x, (Event::Silent, t));
    assert(t.ready[0].call == at(1));
    assert(r(t, x).unwrap().1.ready =~= u.ready);
    assert(seq![x].push(x) == seq![x, x]);
    last_step(h, r, seq![x, x], x, (Event::Silent, u));
    assert(u.ready[0].call == at(2));
    assert(r(u, x).unwrap().1.ready =~= tasks());
    assert(seq![x, x].push(x) == suspended());
    assert(tasks()[0].call == at(3) && tasks()[1].call == at(4));
    history(p, suspended());
}

proof fn guarded_increment(xs: History, s: State, x: int)
    requires
        replay(microtasks().header, guest(microtasks()), xs) == Some((Event::Silent, s)),
        cell().read(s.heap) == big(x), x < 256
    ensures
        range().below(256).gamma().contains(atom(big(x))),
        Arithmetic::Add.apply(big(x), big(1)) == Ok(big(x + 1)),
        (Carrier::I32 { signed: false, family: Family::BigInt }).encode(big(x + 1))
            matches Some(word) && word.decode() == big(x + 1)
{
    bounded(xs);
    let one = Interval::singleton(1);
    let small = range().below(256);
    assert(s.heap.contains_key(cell()));
    assert(range().gamma().contains(atom(big(x))));
    range().sound(one, 256, big(x), big(1));
    small.sound(one, 256, big(x), big(1));
    small.plus(one).specialize(big(x + 1));
}

proof fn interference()
    ensures ({
        let p = microtasks();
        let pre = suspended();
        let post = pre.push(Input::Run);
        let small = range().below(256);
        let carrier = Carrier::I32 { signed: false, family: Family::BigInt };
        &&& replay(p.header, guest(p), pre) matches Some((_, a)) && a.heap.contains_key(cell())
            && small.covers(cell())(a) && carrier.encode(big(2)).unwrap().decode() == big(2)
        &&& replay(p.header, guest(p), post) matches Some((_, b)) && !small.covers(cell())(b)
            && range().covers(cell())(b) && cell().read(b.heap) == big(4294967296)
        &&& replay(p.header, compiled(lower(p), layout(p)), post.push(Input::Run))
            matches Some(callback) && callback.0 == Event::Return(atom(Atom::Null))
            && status(callback.1) == Status::Active
        &&& replay(p.header, compiled(lower(p), layout(p)), post.push(Input::Run).push(Input::Run))
            matches Some(t) && t.0 == Event::Return(atom(big(4294967296)))
            && status(t.1) == Status::Idle
        &&& !inductive(p, small.covers(cell()))
        &&& carrier.encode(big(4294967297)).unwrap().decode() != big(4294967297)
    })
{
    let p = microtasks();
    let r = guest(p);
    let s = stored(1, tasks());
    let pre = suspended();
    let post = pre.push(Input::Run);
    cannot_resume_inline();
    guarded_increment(pre, s, 1);
    assert(tasks()[0].call == at(3));
    last_step(p.header, r, pre, Input::Run, (Event::Silent, s));
    let t = source(p, s, Input::Run).1;
    assert(t.ready[0].call == at(5));
    assert(!range().below(256).covers(cell())(t));
    bounded(post);
    if inductive(p, range().below(256).covers(cell())) {
        reachable(p, range().below(256).covers(cell()), post);
    }
    last_step(p.header, r, post, Input::Run, (Event::Silent, t));
    let callback = source(p, t, Input::Run);
    assert(callback.0 == Event::Return(atom(Atom::Null)));
    assert(callback.1.ready =~= seq![at(4).bind(atom(big(1)))]);
    let resume = post.push(Input::Run);
    last_step(p.header, r, resume, Input::Run, callback);
    assert(callback.1.ready[0].call == at(4));
    names_become_slots(callback.1.ready[0], callback.1.heap);
    assert(source(p, callback.1, Input::Run).1.pending.dom().is_empty());
    module(p);
    assert(agrees(p, layout(p), resume));
    assert(agrees(p, layout(p), resume.push(Input::Run)));
}

pub(super) proof fn acceptance() {
    interference();
}

}
