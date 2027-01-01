use super::structure::*;
use super::schemes::{position, after_spread, tuple};
use super::language::*;
use super::jobs::*;
use super::histories::*;
use super::physical::*;
use super::optimal::*;
use super::numbers::{Integer, Width, Float, integral_exact};
use vstd::prelude::*;

verus! {

spec fn cell() -> Cell { Cell { region: 0, identity: 0, domain: None } }
spec fn at(pc: nat) -> Closure { Closure { pc, cell: cell() } }
spec fn atom(x: Atom) -> Data { Data::Atom(x) }
spec fn literal(x: Atom) -> Term<Atom> { Term::Literal(atom(x)) }
spec fn get(k: nat) -> Term<Atom> { Term::Get(k, Box::new(Term::Input)) }
spec fn block(operand: Term<Atom>, action: Action) -> Block<Term<Atom>> {
    Block { operand, action }
}
spec fn script(code: Seq<Block<Term<Atom>>>, exports: Seq<Closure>) -> Source {
    Program {
        header: Header {
            signatures: Seq::new(code.len(), |_: int| Signature { region: 0, arg: Shape::Atom, domain: None }),
            initial: at(0).bind(atom(Atom::Null)), exports, regions: 1,
        },
        code,
    }
}

proof fn names_become_slots(j: Job, h: Heap)
    ensures
        get(0).eval(j.frame(h)) == j.arg,
        get(1).eval(j.frame(h)) == atom(j.call.cell.read(h)),
        j.arg.shape() == Shape::Atom ==> get(0).typed((Signature { region: 0, arg: Shape::Atom, domain: None }).frame()),
        j.arg.shape() == Shape::Atom ==> get(1).typed((Signature { region: 0, arg: Shape::Atom, domain: None }).frame())
{
    reveal_with_fuel(Term::<_>::eval, 2);
    reveal_with_fuel(Term::<_>::typed, 2);
    reveal_with_fuel(Value::<_>::lookup, 2);
    reveal_with_fuel(Shape::member, 2);
}

spec fn record(id: nat, first: nat, x: bool, second: nat, y: bool) -> Value<bool> {
    Value::Named(id, Box::new(Value::Field(first, Box::new(Value::Atom(x)),
        Box::new(Value::Field(second, Box::new(Value::Atom(y)), Box::new(Value::End))))))
}

proof fn opposite_orders(x: bool, y: bool)
    ensures ({
        let a = record(1, 4, x, 5, y);
        let b = record(2, 5, y, 4, x);
        let e = Term::<bool>::Get(4, Box::new(Term::Input));
        &&& a.shape() != b.shape()
        &&& e.specialize(a.shape()).run(a) == Value::Atom(x)
        &&& e.specialize(b.shape()).run(b) == Value::Atom(x)
        &&& x != y ==> b.slot(a.shape().index(4)) != e.eval(b)
    })
{
    let a = record(1, 4, x, 5, y);
    let b = record(2, 5, y, 4, x);
    let e = Term::<bool>::Get(4, Box::new(Term::Input));
    reveal_with_fuel(Value::<_>::lookup, 3);
    reveal_with_fuel(Value::<_>::slot, 3);
    reveal_with_fuel(Value::<_>::shape, 4);
    reveal_with_fuel(Term::<_>::typed, 2);
    reveal_with_fuel(Term::<_>::eval, 2);
    reveal_with_fuel(Shape::member, 3);
    reveal_with_fuel(Shape::index, 3);
    crate::schemes::open_row(4, a, Shape::Atom);
    crate::schemes::open_row(4, b, Shape::Atom);
    specialize(e, a);
    specialize(e, b);
    assert(b.slot(a.shape().index(4)) == Value::Atom(y));
}

spec fn saved(mask: bool) -> Source {
    script(seq![
        block(literal(big(4294967296)), Action::Store(Dest::Local(1))),
        block(literal(Atom::Null), Action::Return),
        if mask { block(literal(big(0)), Action::Compute(Arithmetic::LowByte, Dest::Local(3), None)) }
        else { block(get(1), Action::Transfer(Dest::Local(3))) },
        block(get(0), Action::Return),
    ], seq![at(2)])
}

proof fn saved_typed(mask: bool)
    ensures typed(saved(mask))
{
    let p = saved(mask);
    let ctx = p.header.signatures;
    assert(p.header.exports[0] == at(2));
    assert forall |i: int| 0 <= i < p.code.len() implies #[trigger] typed_block(p, i) by {
        names_become_slots(p.header.initial, Map::empty());
        let b = p.code[i];
        assert(i == 0 || i == 1 || i == 2 || i == 3);
        assert(b.operand.typed(ctx[i].frame()));
        assert forall |j: Job, h: Heap, id: nat|
            j.call.pc == i && j.valid(ctx) && valid_heap(h) implies
            links(#[trigger] b.action.effect(j.call.cell, h, b.operand.eval(j.frame(h)), id), ctx, 1) by {
            names_become_slots(j, h);
            assert(j.arg.shape() == Shape::Atom);
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
    }
}

spec fn equivalent(a: State, b: State) -> bool {
    &&& a.ready == b.ready && a.issued == b.issued && a.pending == b.pending
    &&& forall |c: Cell| #[trigger] c.read(a.heap) == #[trigger] c.read(b.heap) ||
        (c.read(a.heap) == big(4294967296) && c.read(b.heap) == big(0))
}

spec fn narrow() -> Layout { seq![(Carrier::I32 { signed: false, family: Family::BigInt })] }

proof fn masked_step(a: State, b: State, x: Input)
    requires equivalent(a, b), valid(a, saved(true).header.signatures),
        valid(b, saved(true).header.signatures), legal(saved(true).header, a, x)
    ensures
        legal(saved(true).header, b, x),
        target(lower(saved(true)), narrow(), b, x) matches Some(t)
            && seen(saved(true).header, source(saved(true), a, x), t)
            && equivalent(source(saved(true), a, x).1, t.1)
{
    saved_typed(true);
    let p = saved(true);
    let ctx = p.header.signatures;
    preservation(p, a, x);
    assert(legal(p.header, b, x));
    if x is Run {
        let j = a.ready[0];
        let i = j.call.pc;
        let c = j.call.cell;
        assert(j.valid(ctx));
        block_lowering(p, j, b.heap, b.issued);
        block_lowering(p, j, a.heap, a.issued);
        names_become_slots(j, a.heap);
        names_become_slots(j, b.heap);
        assert(c.read(a.heap) == c.read(b.heap) ||
            (c.read(a.heap) == big(4294967296) && c.read(b.heap) == big(0)));
        let e = source_effect(p, j, a.heap, a.issued);
        assert(i == 0 || i == 1 || i == 2 || i == 3);
        assert(e == source_effect(p, j, b.heap, b.issued));
        let out = if i == 0 {
            Effect { write: Some(Write { place: c, value: big(0) }), ..e }
        } else { e };
        assert(narrow()[0] == (Carrier::I32 { signed: false, family: Family::BigInt }));
        assert(pack(narrow(), e) == Some(out));
        dispatch_order(b, out);
        preserves(b, out, ctx, 1);
        let s = commit(a, e);
        let t = commit(b, out);
        assert forall |k: Cell| #[trigger] k.read(s.heap) == #[trigger] k.read(t.heap) ||
            (k.read(s.heap) == big(4294967296) && k.read(t.heap) == big(0)) by {
            assert(k.read(a.heap) == k.read(b.heap) ||
                (k.read(a.heap) == big(4294967296) && k.read(b.heap) == big(0)));
        }
        assert(equivalent(s, t));
    } else {
        preservation(p, b, x);
        faithful_step(p, b, x);
    }
}

proof fn masked_history(xs: History)
    ensures
        agrees(saved(true), narrow(), xs),
        replay(saved(true).header, guest(saved(true)), xs) matches Some(a) ==>
            replay(saved(true).header, compiled(lower(saved(true)), narrow()), xs) matches Some(b)
                && equivalent(a.1, b.1)
    decreases xs.len()
{
    reveal(replay);
    saved_typed(true);
    let p = saved(true);
    let h = p.header;
    start(p);
    if xs.len() > 0 {
        let pre = xs.drop_last();
        masked_history(pre);
        history(p, pre);
        if let Some(a) = replay(h, guest(p), pre) {
            if legal(h, a.1, xs.last()) {
                let b = replay(h, compiled(lower(p), narrow()), pre).unwrap();
                masked_step(a.1, b.1, xs.last());
            }
        }
    }
}

proof fn cheap_when_masked()
    ensures minimal(saved(true), narrow()), !minimal(saved(true), general(1)),
        layout(saved(true))[0].rank() == 0
{
    let p = saved(true);
    assert forall |xs: History| #[trigger] agrees(p, narrow(), xs) by {
        masked_history(xs);
    }
    assert(narrow()[0].rank() == 0);
    assert(general(1)[0].rank() == 4);
    assert(eligible(p, narrow()));
    assert(improves(narrow(), general(1)));
    saved_typed(true);
    module(p);
    let l = layout(p);
    if l[0].rank() > 0 {
        assert(improves(narrow(), l));
    }
}

spec fn read_once() -> History {
    seq![Input::Run, Input::Run, Input::Call(0, atom(Atom::Null)), Input::Run, Input::Run]
}

proof fn last_step(h: Header, run: Machine, xs: History, x: Input, a: Step)
    requires replay(h, run, xs) == Some(a), legal(h, a.1, x)
    ensures replay(h, run, xs.push(x)) == run(a.1, x)
{
    reveal(replay);
    assert(xs.push(x).drop_last() =~= xs);
    assert(xs.push(x).last() == x);
}

spec fn stored(x: int, q: Seq<Job>) -> State {
    State { heap: Map::empty().insert(cell(), big(x)), ready: q, issued: 0, pending: Map::empty() }
}

spec fn trial(machine: bool) -> Machine {
    if machine { compiled(lower(saved(false)), narrow()) } else { guest(saved(false)) }
}

spec fn expected(machine: bool) -> int { if machine { 0 } else { 4294967296 } }

proof fn initialized(h: Header, run: Machine)
    ensures replay(h, run, Seq::empty()) == Some((Event::Silent, initial(h)))
{ reveal(replay); }

proof fn first_write(machine: bool)
    ensures replay(saved(false).header, trial(machine), seq![Input::Run])
        == Some((Event::Silent, stored(expected(machine), seq![at(1).bind(atom(big(4294967296)))])))
{
    let p = saved(false);
    let s = initial(p.header);
    let r = trial(machine);
    assert(narrow()[0] == (Carrier::I32 { signed: false, family: Family::BigInt }));
    assert(s.ready[0] == p.header.initial);
    assert(s.ready.skip(1) =~= Seq::<Job>::empty());
    initialized(p.header, r);
    last_step(p.header, r, Seq::empty(), Input::Run, (Event::Silent, s));
    let t = r(s, Input::Run).unwrap().1;
    let u = stored(expected(machine), seq![at(1).bind(atom(big(4294967296)))]);
    assert(t.ready =~= u.ready);
}

proof fn first_call(machine: bool)
    ensures replay(saved(false).header, trial(machine), read_once().take(3))
        == Some((Event::Silent, stored(expected(machine), seq![at(2).bind(atom(Atom::Null))])))
{
    first_write(machine);
    let h = saved(false).header;
    let r = trial(machine);
    let x = Input::Run;
    let s = stored(expected(machine), seq![at(1).bind(atom(big(4294967296)))]);
    last_step(h, r, seq![x], x, (Event::Silent, s));
    assert(s.ready[0].call == at(1));
    let t = stored(expected(machine), Seq::empty());
    assert(r(s, x).unwrap().1.ready =~= t.ready);
    assert(r(s, x) == Some((Event::Return(atom(Atom::Null)), t)));
    assert(h.exports[0] == at(2));
    assert(t.pending.dom().is_empty());
    let call = Input::Call(0, atom(Atom::Null));
    assert(seq![x].push(x) == seq![x, x]);
    last_step(h, r, seq![x, x], call, (Event::Return(atom(Atom::Null)), t));
    assert(r(t, call) == Some((Event::Silent, stored(expected(machine), seq![at(2).bind(atom(Atom::Null))]))));
    assert(read_once().take(3) =~= seq![x, x].push(call));
    assert(replay(h, r, seq![x, x].push(call)) == r(t, call));
}

proof fn full_read(machine: bool)
    ensures replay(saved(false).header, trial(machine), read_once()) matches Some(a)
        && a.0 == Event::Return(atom(big(expected(machine))))
{
    first_call(machine);
    saved_typed(false);
    let p = saved(false);
    let r = trial(machine);
    let x = Input::Run;
    let k = expected(machine);
    let pre = read_once().take(3);
    let s = stored(k, seq![at(2).bind(atom(Atom::Null))]);
    let t = stored(k, seq![at(3).bind(atom(big(k)))]);
    last_step(p.header, r, pre, x, (Event::Silent, s));
    assert(s.ready[0] == at(2).bind(atom(Atom::Null)));
    names_become_slots(s.ready[0], s.heap);
    block_lowering(p, s.ready[0], s.heap, 0);
    assert(r(s, x).unwrap().1.ready =~= t.ready);
    last_step(p.header, r, pre.push(x), x, (Event::Silent, t));
    assert(t.ready[0] == at(3).bind(atom(big(k))));
    names_become_slots(t.ready[0], t.heap);
    block_lowering(p, t.ready[0], t.heap, 0);
    assert(pre.push(x).push(x) =~= read_once());
}

proof fn lost_high_word()
    ensures typed(saved(false)), !eligible(saved(false), narrow())
{
    saved_typed(false);
    full_read(false);
    full_read(true);
    assert(!agrees(saved(false), narrow(), read_once()));
}

spec fn alias_write(c: Cell, v: Atom) -> Term<Atom> {
    Term::Field(0, Box::new(literal(Atom::Alias(c))), Box::new(literal(v)))
}

spec fn byte() -> Cell {
    Cell { domain: Some(Integer { width: Width::W8, signed: false }), ..cell() }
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
    let v = number(Float::from_integer(i));
    integral_exact(i);
    let e = alias_write(byte(), v);
    reveal_with_fuel(Term::<_>::eval, 2);
    reveal_with_fuel(Term::<_>::typed, 2);
    assert(byte().admits(v) == (0 <= i < 256));
    if i < 0 || i >= 256 {
        let j = p.header.initial;
        let h = Map::empty();
        assert(valid_heap(h));
        assert(j.valid(ctx));
        let b = p.code[0];
        let out = b.action.effect(j.call.cell, h, b.operand.eval(j.frame(h)), 0);
        assert(out.write == Some(Write { place: byte(), value: v }));
        assert(!links(out, ctx, 1));
        assert(!typed_block(p, 0));
    } else {
        assert(p.header.exports[0] == at(0));
        names_become_slots(p.header.initial, Map::empty());
        assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
            let b = p.code[k];
            if k != 0 { assert(k == 1); }
            assert(b.operand.typed(ctx[k].frame()));
            assert forall |j: Job, h: Heap, id: nat|
                j.call.pc == k && j.valid(ctx) && valid_heap(h) implies
                links(#[trigger] b.action.effect(j.call.cell, h, b.operand.eval(j.frame(h)), id), ctx, 1) by {
                if k == 0 { assert(b.operand == e); }
            }
        }
    }
}

spec fn spread_write() -> Term<Atom> {
    let optional = seq![atom(big(1))];
    let argument = atom(Atom::Alias(cell()));
    let record = tuple(optional + seq![argument], 0);
    let place = Term::Get(optional.len(), Box::new(Term::Literal(record)));
    Term::Field(0, Box::new(place), Box::new(literal(big(2))))
}

proof fn spread_target(frame: Data)
    ensures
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
    reveal_with_fuel(Term::<_>::output, 2);
}

spec fn watch() -> Reaction { Reaction { fulfilled: at(4), rejected: at(5) } }

spec fn delayed() -> Source {
    script(seq![
        block(literal(big(1)), Action::Store(Dest::Local(1))),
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
    assert(p.header.exports[0] == at(0));
    assert(p.header.exports[1] == at(4));
    assert(seq![watch()][0] == watch());
    assert(prepared(seq![watch()], ctx));
    spread_target(p.header.initial.frame(Map::empty()));
    assert(p.header.initial.frame(Map::empty()).shape() == ctx[2].frame()) by {
        reveal_with_fuel(Value::<_>::shape, 3);
    }
    names_become_slots(p.header.initial, Map::empty());
    reveal_with_fuel(Term::<_>::typed, 2);
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5);
        assert(b.operand.typed(ctx[k].frame()));
        assert forall |j: Job, h: Heap, id: nat|
            j.call.pc == k && j.valid(ctx) && valid_heap(h) implies
            links(#[trigger] b.action.effect(j.call.cell, h, b.operand.eval(j.frame(h)), id), ctx, 1) by {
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
    assert(seq![x, x].push(x) == seq![x, x, x]);
    last_step(p.header, r, seq![x, x, x], x, (Event::Silent, t));
    assert(t.ready[0] == at(3).bind(atom(big(2))));
    assert(r(t, x).unwrap().1.ready =~= Seq::<Job>::empty());
    assert(seq![x, x, x].push(x) == waiting_prefix());
}

proof fn resume(ok: bool, v: Atom)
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

spec fn microtasks() -> Source {
    script(seq![
        block(literal(big(0)), Action::Queue(Dest::Local(2), Dest::Local(1))),
        block(literal(big(1)), Action::Await(Dest::Local(3))),
        block(literal(big(2)), Action::Store(Dest::Local(3))),
        block(get(1), Action::Return),
    ], seq![at(0)])
}

proof fn cannot_resume_inline()
    ensures ({
        let p = microtasks();
        let h = p.header;
        let xs = seq![Input::Run, Input::Run];
        &&& typed(p)
        &&& replay(h, compiled(lower(p), general(1)), xs) matches Some(u)
            && u.1.ready[0].call == at(2)
        &&& replay(h, guest(p), xs) matches Some(t)
            && t.1.ready == seq![at(2).bind(atom(big(0))), at(3).bind(atom(big(1)))]
            && t.1.ready[0].call != at(3)
    })
{
    let p = microtasks();
    let h = p.header;
    let ctx = h.signatures;
    assert(h.exports[0] == at(0));
    names_become_slots(h.initial, Map::empty());
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3);
        assert(b.operand.typed(ctx[k].frame()));
        assert forall |j: Job, heap: Heap, id: nat|
            j.call.pc == k && j.valid(ctx) && valid_heap(heap) implies
            links(#[trigger] b.action.effect(j.call.cell, heap, b.operand.eval(j.frame(heap)), id), ctx, 1) by {}
    }
    let r = guest(p);
    let s = initial(h);
    let x = Input::Run;
    let first = at(2).bind(atom(big(0)));
    let t = State { ready: seq![at(1).bind(atom(big(0))), first], ..s };
    initialized(h, r);
    last_step(h, r, Seq::empty(), x, (Event::Silent, s));
    assert(s.ready[0] == h.initial);
    assert(r(s, x).unwrap().1.ready =~= t.ready);
    last_step(h, r, seq![x], x, (Event::Silent, t));
    assert(t.ready[0].call == at(1));
    assert(seq![x].push(x) == seq![x, x]);
    let q = r(t, x).unwrap().1.ready;
    assert(q =~= seq![first, at(3).bind(atom(big(1)))]);
    assert(q[0] == first);
    assert(typed(p));
    history(p, seq![x, x]);
}

spec fn spinning() -> Source {
    script(seq![block(get(0), Action::Transfer(Dest::Local(0)))], Seq::empty())
}

proof fn unbounded_execution(n: nat)
    ensures ({
        let p = spinning();
        let runs = Seq::new(n, |_: int| Input::Run);
        &&& typed(p)
        &&& replay(p.header, guest(p), runs) == Some((Event::Silent, initial(p.header)))
        &&& replay(p.header, compiled(lower(p), layout(p)), runs) matches Some(t)
            && status(t.1) == Status::Active && t.0 == Event::Silent
    })
    decreases n
{
    let p = spinning();
    let h = p.header;
    let ctx = h.signatures;
    let s = initial(h);
    let r = guest(p);
    let runs = Seq::new(n, |_: int| Input::Run);
    assert(p.code[0] == block(get(0), Action::Transfer(Dest::Local(0))));
    names_become_slots(h.initial, s.heap);
    assert(typed_block(p, 0)) by {
        let b = p.code[0];
        assert forall |j: Job, heap: Heap, id: nat|
            j.call.pc == 0 && j.valid(ctx) && valid_heap(heap) implies
            links(#[trigger] b.action.effect(j.call.cell, heap, b.operand.eval(j.frame(heap)), id), ctx, 1) by {
            names_become_slots(j, heap);
        }
    }
    assert(typed(p));
    if n == 0 {
        assert(runs =~= Seq::<Input>::empty());
        initialized(h, r);
    } else {
        unbounded_execution((n - 1) as nat);
        let pre = Seq::new((n - 1) as nat, |_: int| Input::Run);
        assert(runs =~= pre.push(Input::Run));
        last_step(h, r, pre, Input::Run, (Event::Silent, s));
        assert(s.ready[0] == h.initial);
        assert(source(p, s, Input::Run).1.ready =~= s.ready);
    }
    module(p);
    assert(agrees(p, layout(p), runs));
}

}
