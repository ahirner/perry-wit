use super::*;
use crate::schemes::{position, after_spread, tuple};

verus! {

spec fn spread_write() -> Term<Atom> {
    let optional = seq![atom(big(1))];
    let argument = atom(Atom::Alias(cell()));
    let record = tuple(optional + seq![argument], 0);
    let place = Term::Get(optional.len(), Box::new(Term::Literal(record)));
    Term::Field(0, Box::new(place), Box::new(literal(big(2))))
}

proof fn spread_target(frame: Data)
    ensures
        spread_write().output(frame.shape()) == Shape::Field(0, Box::new(Shape::Atom), Box::new(Shape::Atom)),
        spread_write().typed(frame.shape()),
        spread_write().eval(frame) == Data::Field(0, Box::new(atom(Atom::Alias(cell()))), Box::new(atom(big(2))))
{
    let xs = seq![atom(big(1))];
    let rest = seq![atom(Atom::Alias(cell()))];
    after_spread(xs, rest, 0);
    position(xs + rest, 0, 1);
    assert((xs + rest)[1] == atom(Atom::Alias(cell())));
    assert(tuple(xs + rest, 0).slot(2) == Data::End) by {
        reveal_with_fuel(tuple, 3);
        reveal_with_fuel(Value::<_>::slot, 3);
    }
    reveal_with_fuel(Term::<_>::typed, 3);
    reveal_with_fuel(Term::<_>::eval, 3);
    reveal_with_fuel(Term::<_>::output, 3);
}

spec fn watch() -> Reaction { Reaction { fulfilled: at(4), rejected: at(5) } }

spec fn delayed() -> Source {
    script(seq![
        block(literal(big(1)), Action::Store(0, Dest::Local(1))),
        block(get(0), Action::Request(seq![watch()], Some(Dest::Local(2)))),
        block(spread_write(), Action::ThroughAlias(Dest::Local(3))),
        block(literal(Atom::Null), Action::Return),
        block(get(1), Action::Return),
        block(get(0), Action::Throw(None)),
    ], seq![at(0), at(4)])
}

proof fn delayed_typed()
    ensures typed(delayed())
{
    let p = delayed();
    let ctx = p.header.signatures;
    entry(p);
    assert(p.header.exports[0] == at(0));
    assert(p.header.exports[1] == at(4));
    assert(seq![watch()][0] == watch());
    assert(prepared(seq![watch()], ctx));
    spread_target(p.header.initial.frame(Heap::empty()));
    tuple_shape(p.header.initial.captures(Heap::empty()), 1);
    assert(p.header.initial.frame(Heap::empty()).shape() == ctx.code[2].frame());
    names_become_slots(p.header.initial, Heap::empty());
    reveal_with_fuel(Term::<_>::typed, 2);
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5);
        assert(b.operand.typed(ctx.code[k].frame()));
        assert forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(h, live) implies
            links(#[trigger] b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), id, live, objects),
                ctx.at(live), 1, objects) by {
            spread_target(j.frame(h));
            names_become_slots(j, h);
        }
    }
}

proof fn after_request()
    ensures replay(delayed().header, guest(delayed()), seq![Input::Run, Input::Run]) ==
        Some((Event::Request(0, atom(big(1))), waiting_at(1, seq![at(2).bind(atom(big(1)))])))
{
    delayed_typed();
    let p = delayed();
    let s = initial(p.header);
    let r = guest(p);
    let x = Input::Run;
    let t = stored(1, seq![at(1).bind(atom(big(1)))]);
    assert(s.ready[0] == p.header.initial);
    assert(s.ready.skip(1) =~= Seq::<Job>::empty());
    initialized(p.header, r);
    last_step(p.header, r, Seq::empty(), x, (Event::Silent, s));
    assert(r(s, x).unwrap().1.ready =~= t.ready);
    assert(r(s, x).unwrap().1.heap =~= t.heap);
    last_step(p.header, r, seq![x], x, (Event::Silent, t));
    assert(t.ready[0] == at(1).bind(atom(big(1))));
    names_become_slots(t.ready[0], t.heap);
    let u = waiting_at(1, seq![at(2).bind(atom(big(1)))]);
    assert(r(t, x).unwrap().1.ready =~= u.ready);
    assert(seq![x, x] == seq![x].push(x));
}

spec fn waiting_at(v: int, q: Seq<Job>) -> State {
    State { issued: 1, pending: Map::empty().insert(0, seq![watch()]), ..stored(v, q) }
}

spec fn waiting_prefix() -> History { seq![Input::Run, Input::Run, Input::Run, Input::Run] }

proof fn captured_write()
    ensures replay(delayed().header, guest(delayed()), waiting_prefix()) ==
        Some((Event::Return(atom(Atom::Null)), waiting_at(2, Seq::empty())))
{
    after_request();
    let p = delayed();
    let s = waiting_at(1, seq![at(2).bind(atom(big(1)))]);
    let t = waiting_at(2, seq![at(3).bind(atom(big(2)))]);
    let r = guest(p);
    let x = Input::Run;
    assert(s.ready[0] == at(2).bind(atom(big(1))));
    assert(!legal(p.header, s, Input::Complete(0, true, Atom::Null)));
    last_step(p.header, r, seq![x, x], x, (Event::Request(0, atom(big(1))), s));
    assert(p.code[2].operand.eval(s.ready[0].frame(s.heap)) ==
        Data::Field(0, Box::new(atom(Atom::Alias(cell()))), Box::new(atom(big(2))))) by {
        spread_target(s.ready[0].frame(s.heap));
    }
    assert(r(s, x).unwrap().1.ready =~= t.ready);
    assert(r(s, x).unwrap().1.heap =~= t.heap);
    assert(r(s, x).unwrap().1.heap =~= t.heap);
    assert(seq![x, x].push(x) == seq![x, x, x]);
    last_step(p.header, r, seq![x, x, x], x, (Event::Silent, t));
    assert(t.ready[0] == at(3).bind(atom(big(2))));
    assert(r(t, x).unwrap().1.ready =~= Seq::<Job>::empty());
    assert(seq![x, x, x].push(x) == waiting_prefix());
}

proof fn resume(ok: bool, v: Atom)
    requires completion(delayed().header, ok, v)
    ensures
        replay(delayed().header, compiled(lower(delayed()), layout(delayed())),
            waiting_prefix().push(Input::Complete(0, ok, v)).push(Input::Run)) matches Some(t)
        && t.0 == (if ok { Event::Return(atom(big(2))) } else { Event::Throw(atom(v)) })
        && status(t.1) == Status::Idle
{
    delayed_typed();
    captured_write();
    let p = delayed();
    let s = waiting_at(2, Seq::empty());
    let r = guest(p);
    let x = Input::Complete(0, ok, v);
    last_step(p.header, r, waiting_prefix(), x, (Event::Return(atom(Atom::Null)), s));
    let t = settle(s, 0, ok, v);
    assert(seq![watch()][0] == watch());
    assert(t.ready[0] == (if ok { at(4) } else { at(5) }).bind(atom(v)));
    assert(t.pending =~= Map::<nat, Wait>::empty());
    assert(!legal(p.header, t, x));
    let xs = waiting_prefix().push(x);
    last_step(p.header, r, xs, Input::Run, (Event::Silent, t));
    names_become_slots(t.ready[0], t.heap);
    let u = source(p, t, Input::Run);
    assert(u.1.ready.len() == 0);
    assert(u.1.pending.dom().is_empty());
    assert(u.0 == (if ok { Event::Return(atom(big(2))) } else { Event::Throw(atom(v)) }));
    module(p);
    assert(agrees(p, layout(p), xs.push(Input::Run)));
}

pub(super) proof fn reactions_after_write() {
    resume(true, Atom::Null);
    resume(false, Atom::TypeError);
}

}
