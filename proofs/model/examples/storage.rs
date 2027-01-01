use super::*;
use crate::observation::{Demand, byte_read};
use crate::simulation::*;

verus! {

spec fn saved(mask: bool) -> Source {
    script(seq![
        block(literal(big(4294967296)), Action::Store(0, Dest::Local(1))),
        block(literal(Atom::Null), Action::Return),
        if mask { block(literal(big(0)), Action::Compute(0, Arithmetic::LowByte, Dest::Local(3), None)) }
        else { block(get(1), Action::Transfer(Dest::Local(3))) },
        block(get(0), Action::Return),
    ], seq![at(2)])
}

proof fn saved_typed(mask: bool)
    ensures typed(saved(mask))
{
    let p = saved(mask);
    let ctx = p.header.signatures;
    entry(p);
    assert(p.header.exports[0] == at(2));
    assert forall |i: int| 0 <= i < p.code.len() implies #[trigger] typed_block(p, i) by {
        names_become_slots(p.header.initial, Heap::empty());
        let b = p.code[i];
        assert(i == 0 || i == 1 || i == 2 || i == 3);
        assert(b.operand.typed(ctx.code[i].frame()));
        assert forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions|
            j.call.pc == i && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(h, live) implies
            links(#[trigger] b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), id, live, objects),
                ctx.at(live), 1, objects) by {
            names_become_slots(j, h);
            assert(j.arg.shape() == Shape::Atom);
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
    }
}

spec fn equivalent(a: State, b: State) -> bool {
    &&& a.store == b.store && a.functions == b.functions && a.published == b.published
    &&& a.ready == b.ready && a.issued == b.issued && a.pending == b.pending
    &&& valid(a, saved(true).header.signatures) && valid(b, saved(true).header.signatures)
    &&& forall |c: Cell| #[trigger] Demand::LowBits(8).agrees(c.read(a.heap), c.read(b.heap))
}

spec fn narrow() -> Layout { seq![(Carrier::I32 { signed: false, family: Family::BigInt })] }

proof fn masked_step(a: State, b: State, x: Input)
    requires equivalent(a, b), legal(saved(true).header, a, x)
    ensures
        legal(saved(true).header, b, x),
        target(lower(saved(true)), narrow(), b, x) matches Some(t)
            && mir_step(lower(saved(true)), a, x).0 == t.0
            && equivalent(mir_step(lower(saved(true)), a, x).1, t.1)
{
    saved_typed(true);
    let p = saved(true);
    let ctx = p.header.signatures;
    typed_lowering(p);
    faithful_step(lower(p), a, x);
    assert(legal(p.header, b, x));
    if x is Run {
        let j = a.ready[0];
        let i = j.call.pc;
        let c = j.call.env[0];
        assert(j.valid(ctx.at(a.store)));
        block_lowering(p, j, b.heap, b.issued, b.store, b.functions);
        block_lowering(p, j, a.heap, a.issued, a.store, a.functions);
        names_become_slots(j, a.heap);
        names_become_slots(j, b.heap);
        assert(c.binding(a.store) == shared());
        byte_read(c.read(a.heap), c.read(b.heap), big(0));
        let e = source_effect(p, j, a.heap, a.issued, a.store, a.functions);
        assert(i == 0 || i == 1 || i == 2 || i == 3);
        assert(e == source_effect(p, j, b.heap, b.issued, b.store, b.functions));
        let out = if i == 0 {
            Effect { writes: Heap::empty().insert(c, big(0)), ..e }
        } else { e };
        assert(narrow()[0] == (Carrier::I32 { signed: false, family: Family::BigInt }));
        if i == 0 {
            assert(e.writes == Heap::empty().insert(c, big(4294967296)));
            assert(narrow()[0].encode(big(4294967296)).unwrap().decode() == big(0));
        }
        assert(pack(a.store, narrow(), e).unwrap().writes =~= out.writes);
        assert(pack(a.store, narrow(), e) == Some(out));
        dispatch_order(b, out);
        preserves(b, out, ctx, 1);
        let s = commit(a, e);
        let t = commit(b, out);
        assert(crate::numbers::power(8) == 256) by(compute);
        assert forall |k: Cell| #[trigger] Demand::LowBits(8).agrees(k.read(s.heap), k.read(t.heap)) by {
            assert(Demand::LowBits(8).agrees(k.read(a.heap), k.read(b.heap)));
        }
        assert(equivalent(s, t));
    } else {
        faithful_step(lower(p), b, x);
    }
}

proof fn masked_history(xs: History)
    ensures agrees(saved(true), narrow(), xs)
{
    saved_typed(true);
    let p = saved(true);
    let h = p.header;
    let f = system(h, guest(p));
    let g = system(h, logical(lower(p)));
    let t = system(h, compiled(lower(p), narrow()));
    let mask = |a: State, b: State| equivalent(a, b);
    start(p);
    structural_pass(p);
    assert forall |a: State, b: State, x: Input| mask(a, b) implies
        #[trigger] advances(g, t, mask, a, b, x) by {
        if legal(h, a, x) { masked_step(a, b, x); }
    }
    assert(simulates(g, t, mask));
    compose(f, g, t, same(h), mask);
    histories(f, t, chain(same(h), mask), xs);
    if let Some((_, a)) = execute(f, xs) {
        let b = execute(t, xs).unwrap().1;
        let mid = choose |s: State| #[trigger] same(h)(a, s) && mask(s, b);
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

spec fn trial(machine: bool) -> Machine {
    if machine { compiled(lower(saved(false)), narrow()) } else { guest(saved(false)) }
}

spec fn expected(machine: bool) -> int { if machine { 0 } else { 4294967296 } }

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
    assert(p.header.signatures.store[0] == shared());
    assert(narrow()[0].encode(big(4294967296)).unwrap().decode() == big(0));
    let t = r(s, Input::Run).unwrap().1;
    let u = stored(expected(machine), seq![at(1).bind(atom(big(4294967296)))]);
    assert(t.ready =~= u.ready);
    assert(t.heap =~= u.heap);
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
    assert(r(s, x).unwrap().1.heap =~= t.heap);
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
    block_lowering(p, s.ready[0], s.heap, 0, s.store, s.functions);
    assert(r(s, x).unwrap().1.ready =~= t.ready);
    last_step(p.header, r, pre.push(x), x, (Event::Silent, t));
    assert(t.ready[0] == at(3).bind(atom(big(k))));
    names_become_slots(t.ready[0], t.heap);
    block_lowering(p, t.ready[0], t.heap, 0, t.store, t.functions);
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

}
