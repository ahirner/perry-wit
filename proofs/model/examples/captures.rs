use super::*;
use crate::numbers::{Float, integral_exact};
use crate::allocation::{activate, allocate, Activation};

verus! {

spec fn alias_write(c: Cell, v: Atom) -> Term<Atom> {
    Term::Field(0, Box::new(literal(Atom::Alias(c))), Box::new(literal(v)))
}

spec fn byte() -> Cell {
    Cell { identity: 1 }
}

spec fn attempt(i: int) -> Source {
    script(seq![
        block(alias_write(byte(), number(Float::from_integer(i))), Action::ThroughAlias(Dest::Local(1))),
        block(get(0), Action::Return),
    ], seq![at(0)])
}

proof fn static_rejection(i: int)
    requires -9007199254740992 < i < 9007199254740992
    ensures typed(attempt(i)) <==> (0 <= i < 256)
{
    let p = attempt(i);
    let ctx = p.header.signatures;
    entry(p);
    let v = number(Float::from_integer(i));
    integral_exact(i);
    let e = alias_write(byte(), v);
    reveal_with_fuel(Term::<_>::eval, 2);
    reveal_with_fuel(Term::<_>::typed, 2);
    assert(byte().admits(ctx.store, v) == (0 <= i < 256));
    assert(ctx.store[1] == restricted());
    if i < 0 || i >= 256 {
        let j = p.header.initial;
        let h = Map::empty();
        assert(valid_heap(h, ctx.store));
        assert(j.valid(ctx));
        let b = p.code[0];
        let out = b.action.effect(j.call.cell, h, b.operand.eval(j.frame(h)), 0, ctx.store);
        assert(out.write == Some(Write { place: Place::Existing(byte()), value: v }));
        assert(!links(out, ctx, 1));
        assert(!typed_block(p, 0));
    } else {
        assert(p.header.exports[0] == at(0));
        names_become_slots(p.header.initial, Map::empty());
        assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
            let b = p.code[k];
            if k != 0 { assert(k == 1); }
            assert(b.operand.typed(ctx.code[k].frame()));
            assert forall |j: Job, h: Heap, id: nat, live: Store|
                j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(h, live) implies
                links(#[trigger] b.action.effect(j.call.cell, h, b.operand.eval(j.frame(h)), id, live),
                    ctx.at(live), 1) by {
                if k == 0 { assert(b.operand == e); }
            }
        }
    }
}

spec fn counter() -> Binding {
    Binding {
        region: 0,
        domain: crate::logical::atoms(|a: Atom| a matches Atom::Num(crate::numbers::Numeric::Big(_))),
    }
}

spec fn increment(c: Cell) -> Closure { Closure { pc: 0, cell: c } }
spec fn read(c: Cell) -> Closure { Closure { pc: 1, cell: c } }

spec fn first() -> Activation { allocate(Seq::empty(), Map::empty(), counter(), big(0)) }
spec fn second() -> Activation { allocate(first().store, first().heap, counter(), big(0)) }

spec fn counters() -> Source {
    let a = first().local;
    let b = second().local;
    let code = seq![
        block(literal(big(1)), Action::Update(Arithmetic::Add, Dest::Local(1), None)),
        block(get(1), Action::Return),
        block(literal(big(0)), Action::Store(Dest::Closed(Closure { pc: 3, cell: b }))),
        block(literal(big(0)), Action::Store(Dest::Local(1))),
    ];
    let p = script(code, seq![increment(a), read(a), increment(b), read(b)]);
    let signature = Signature { capture: counter(), arg: Shape::Atom };
    let ctx = Context { code: Seq::new(4, |_: int| signature), store: second().store };
    let initial = (Closure { pc: 2, cell: a }).bind(atom(Atom::Null));
    Program { header: Header { signatures: ctx, initial, ..p.header }, ..p }
}

proof fn counter_module()
    ensures typed(counters()), first().local != second().local,
        valid_heap(second().heap, second().store)
{
    let a = first();
    let b = second();
    activate(Seq::empty(), Map::empty(), counter(), big(0));
    activate(a.store, a.heap, counter(), big(0));
    assert(a.local.binding(b.store) == counter());
    let p = counters();
    let h = p.header;
    let ctx = h.signatures;
    assert(completion(h, true, Atom::Null));
    assert forall |i: nat| i < h.exports.len() implies #[trigger] callable_export(h, i) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
        assert(argument(h, i, atom(Atom::Null)));
    }
    names_become_slots(h.initial, b.heap);
    reveal_with_fuel(Term::<_>::typed, 2);
    reveal_with_fuel(Shape::member, 2);
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let block = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3);
        assert(block.operand.typed(ctx.code[k].frame()));
        assert forall |j: Job, heap: Heap, id: nat, live: Store|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(heap, live) implies
            links(#[trigger] block.action.effect(j.call.cell, heap, block.operand.eval(j.frame(heap)), id, live),
                ctx.at(live), 1) by {
            let c = j.call.cell;
            assert(c.binding(live) == counter());
            if heap.contains_key(c) { assert(c.admits(live, heap[c])); }
            names_become_slots(j, heap);
        }
    }
}

spec fn state(heap: Heap, ready: Seq<Job>) -> State {
    State { store: second().store, published: Set::empty(), ready, heap, issued: 0, pending: Map::empty() }
}

spec fn boot() -> History { seq![Input::Run, Input::Run, Input::Run] }

proof fn initialized_counters()
    ensures replay(counters().header, guest(counters()), boot()) ==
        Some((Event::Return(atom(big(0))), state(second().heap, Seq::empty())))
{
    let p = counters();
    let h = p.header;
    let r = guest(p);
    let s = initial(h);
    let x = Input::Run;
    let b = second().local;
    let t = state(first().heap, seq![(Closure { pc: 3, cell: b }).bind(atom(big(0)))]);
    let u = state(second().heap, seq![read(b).bind(atom(big(0)))]);
    initialized(h, r);
    last_step(h, r, Seq::empty(), x, (Event::Silent, s));
    assert(s.ready[0].call.pc == 2);
    assert(r(s, x).unwrap().1.ready =~= t.ready);
    last_step(h, r, seq![x], x, (Event::Silent, t));
    assert(t.ready[0].call.pc == 3);
    assert(r(t, x).unwrap().1.ready =~= u.ready);
    assert(seq![x].push(x) == seq![x, x]);
    last_step(h, r, seq![x, x], x, (Event::Silent, u));
    assert(u.ready[0].call == read(b));
    names_become_slots(u.ready[0], u.heap);
    assert(r(u, x).unwrap().1.ready =~= Seq::<Job>::empty());
    assert(seq![x, x].push(x) == boot());
}

spec fn call(xs: History, i: nat) -> History {
    xs.push(Input::Call(i, atom(Atom::Null))).push(Input::Run)
}

proof fn visit(xs: History, heap: Heap, prev: Event, i: nat, n: int)
    requires
        i < 4,
        replay(counters().header, guest(counters()), xs) == Some((prev, state(heap, Seq::empty()))),
        counters().header.exports[i as int].cell.read(heap) == big(n)
    ensures ({
        let p = counters();
        let c = p.header.exports[i as int].cell;
        let update = i == 0 || i == 2;
        let out = if update { heap.insert(c, big(n + 1)) } else { heap };
        let ys = if update { call(xs, i).push(Input::Run) } else { call(xs, i) };
        let event = Event::Return(atom(big(if update { n + 1 } else { n })));
        &&& replay(p.header, guest(p), ys) == Some((event, state(out, Seq::empty())))
        &&& replay(p.header, compiled(lower(p), layout(p)), ys) matches Some(t) && t.0 == event
    })
{
    counter_module();
    let p = counters();
    let h = p.header;
    let r = guest(p);
    let f = h.exports[i as int];
    let c = f.cell;
    let a = atom(Atom::Null);
    let x = Input::Call(i, a);
    let s = state(heap, Seq::empty());
    assert(i == 0 || i == 1 || i == 2 || i == 3);
    assert(c.binding(h.signatures.store) == counter());
    assert(s.pending.dom().is_empty());
    last_step(h, r, xs, x, (prev, s));
    let t = state(heap, seq![f.bind(a)]);
    last_step(h, r, xs.push(x), Input::Run, (Event::Silent, t));
    assert(t.ready[0].call == f);
    let update = i == 0 || i == 2;
    let ys = if update { call(xs, i).push(Input::Run) } else { call(xs, i) };
    if update {
        let u = state(heap.insert(c, big(n + 1)), seq![read(c).bind(atom(big(n + 1)))]);
        assert(r(t, Input::Run).unwrap().1.ready =~= u.ready);
        last_step(h, r, call(xs, i), Input::Run, (Event::Silent, u));
        assert(u.ready[0].call == read(c));
        names_become_slots(u.ready[0], u.heap);
        assert(r(u, Input::Run).unwrap().1.ready =~= Seq::<Job>::empty());
    } else {
        names_become_slots(t.ready[0], t.heap);
        assert(r(t, Input::Run).unwrap().1.ready =~= Seq::<Job>::empty());
    }
    module(p);
    assert(agrees(p, layout(p), ys));
}

proof fn shared_captures()
    ensures ({
        let p = counters();
        let bumped = call(boot(), 0).push(Input::Run);
        let other = call(bumped, 3);
        let again = call(other, 1);
        let run = compiled(lower(p), layout(p));
        &&& first().local != second().local
        &&& replay(p.header, run, bumped) matches Some(a) && a.0 == Event::Return(atom(big(1)))
        &&& replay(p.header, run, other) matches Some(b) && b.0 == Event::Return(atom(big(0)))
        &&& replay(p.header, run, again) matches Some(c) && c.0 == Event::Return(atom(big(1)))
    })
{
    counter_module();
    initialized_counters();
    let p = counters();
    let a = first().local;
    let b = second().local;
    assert(p.header.exports[0] == increment(a));
    assert(p.header.exports[1] == read(a));
    assert(p.header.exports[3] == read(b));
    let heap = second().heap;
    visit(boot(), heap, Event::Return(atom(big(0))), 0, 0);
    let bumped = call(boot(), 0).push(Input::Run);
    let next = heap.insert(a, big(1));
    visit(bumped, next, Event::Return(atom(big(1))), 3, 0);
    visit(call(bumped, 3), next, Event::Return(atom(big(0))), 1, 1);
}

}
