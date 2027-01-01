use super::*;
use crate::analysis::Interval;
use crate::observation::{Demand, byte_read};
use crate::simulation::*;

verus! {

spec fn binding() -> Binding {
    Binding { region: 0, domain: (Interval { lo: 1, hi: 4294967296 }).gamma() }
}

spec fn saved(mask: bool) -> Source {
    let code = seq![
        block(literal(big(4294967296)), Action::Store(0, Dest::Local(1))),
        block(literal(Atom::Null), Action::Return),
        if mask { block(literal(big(0)), Action::Compute(0, Arithmetic::LowByte, Dest::Local(3), None)) }
        else { block(get(1), Action::Transfer(Dest::Local(3))) },
        block(get(0), Action::Return),
    ];
    let p = script(code, seq![at(2)]);
    let host = Host { arguments: |_: nat| ISet::new(|v: Data| v == atom(Atom::Null)), ..p.header.host };
    let signatures = Context {
        code: Seq::new(code.len(), |_: int| Signature { captures: seq![binding()], arg: Shape::Atom }),
        store: seq![binding()],
    };
    Program { header: Header { signatures, host, ..p.header }, ..p }
}

proof fn saved_typed(mask: bool)
    ensures typed(saved(mask))
{
    let p = saved(mask);
    let ctx = p.header.signatures;
    assert(ctx.store[0] == binding());
    assert(p.header.exports[0] == at(2));
    assert(argument(p.header, 0, atom(Atom::Null)));
    assert(callable_export(p.header, 0));
    assert(completion(p.header, true, Atom::Null));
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
            assert(j.call.env[0].binding(live) == binding());
        }
    }
}

spec fn narrow() -> Layout { seq![(Carrier::I32 { signed: false, family: Family::BigInt })] }
spec fn saved_value(machine: bool) -> Atom { big(if machine { 0 } else { 4294967296 }) }

spec fn phase(mask: bool, machine: bool, k: nat) -> State {
    let s = initial(saved(mask).header);
    let value = saved_value(machine);
    let ready = if k == 1 { seq![at(1).bind(atom(value))] }
        else if k == 2 { Seq::empty() }
        else if k == 3 { seq![at(2).bind(atom(Atom::Null))] }
        else { seq![at(3).bind(atom(if mask { big(0) } else { value }))] };
    if k == 0 { s } else { State { heap: s.heap.insert(cell(), value), ready, ..s } }
}

spec fn input(k: nat) -> Input {
    if k == 2 { Input::Call(0, atom(Atom::Null)) } else { Input::Run }
}

spec fn event(mask: bool, machine: bool, k: nat) -> Event {
    if k == 1 { Event::Return(atom(Atom::Null)) }
    else if k == 4 { Event::Return(atom(if mask { big(0) } else { saved_value(machine) })) }
    else { Event::Silent }
}

spec fn trial(mask: bool, machine: bool) -> Machine {
    let p = saved(mask);
    if machine { compiled(lower(p), narrow()) } else { guest(p) }
}

proof fn transition(mask: bool, machine: bool, k: nat)
    requires k <= 4
    ensures ({
        let s = phase(mask, machine, k);
        let t = phase(mask, machine, if k == 4 { 2 } else { k + 1 });
        &&& forall |x: Input| #[trigger] legal(saved(mask).header, s, x) <==> x == input(k)
        &&& trial(mask, machine)(s, input(k)) == Some((event(mask, machine, k), t))
    })
{
    let p = saved(mask);
    let s = phase(mask, machine, k);
    let t = phase(mask, machine, if k == 4 { 2 } else { k + 1 });
    let r = trial(mask, machine);
    assert(p.header.signatures.store[0] == binding());
    assert(p.header.exports[0] == at(2));
    assert(s.pending.dom().is_empty());
    assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4);
    if k != 2 {
        let j = s.ready[0];
        names_become_slots(j, s.heap);
        assert(s.ready.skip(1) =~= Seq::<Job>::empty());
        reveal_with_fuel(Tree::<_>::run, 2);
        reveal_with_fuel(Term::<_>::specialize, 2);
        reveal_with_fuel(Shape::index, 2);
        reveal_with_fuel(Value::<_>::slot, 2);
        if k == 0 {
            let c = Carrier::I32 { signed: false, family: Family::BigInt };
            assert(narrow()[0] == c);
            assert((Carrier::I32 { signed: false, family: Family::BigInt }).encode(big(4294967296))
                .unwrap().decode() == big(0)) by(compute);
            let out = r(s, input(k)).unwrap().1;
            assert(out.heap =~= t.heap);
            assert(out.ready[0].arg == atom(saved_value(machine)));
        }
        if k == 3 {
            assert(crate::numbers::power(8) == 256) by(compute);
            assert(Demand::LowBits(8).agrees(saved_value(false), saved_value(true))) by(compute);
            byte_read(saved_value(false), saved_value(true), big(0));
        }
        assert(r(s, input(k)).unwrap().1.ready =~= t.ready);
    }
}

spec fn paired(a: State, b: State) -> bool {
    exists |k: nat| k <= 4 && a == #[trigger] phase(true, false, k) && b == phase(true, true, k)
}

proof fn first_write_requires_storage(l: Layout)
    requires slots(saved(true)).eligible(saved(true), l)
    ensures l[0] != Carrier::Vacant
{
    let p = saved(true);
    let h = p.header;
    let r = compiled(lower(p), l);
    let x = Input::Run;
    let s = initial(h);
    initialized(h, guest(p));
    initialized(h, r);
    last_step(h, guest(p), Seq::empty(), x, (Event::Silent, s));
    last_step(h, r, Seq::empty(), x, (Event::Silent, s));
    assert(agrees_at(p, storage(p, l), Seq::empty().push(x)));
    assert(s.ready[0] == h.initial);
    assert(h.signatures.store[0] == binding());
    let e = target_effect(lower(p), h.initial, s.heap, 0, s.store, s.functions);
    assert(e.writes.contains_key(cell()));
    assert(pack(s.store, l, e) is Some);
    assert(encode(s.store, l, cell(), e.writes[cell()]) is Some);
}

proof fn cheap_when_masked()
    ensures
        slots(saved(true)).minimal(saved(true), narrow()),
        layout(saved(true))[0] is I32,
        replay(saved(true).header, trial(true, true), seq![Input::Run]) matches Some((_, t))
            && !valid_heap(t.heap, t.store) && t.ready[0].arg == atom(big(0)) && t.heap[cell()] == big(0)
{
    saved_typed(true);
    let p = saved(true);
    let f = system(p.header, guest(p));
    let g = storage(p, narrow());
    let rel = |a: State, b: State| paired(a, b);
    assert(f.start == phase(true, false, 0) && g.start == phase(true, true, 0));
    assert forall |a: State, b: State| #[trigger] rel(a, b) implies (f.observe)(a) == (g.observe)(b) by {
        let k = choose |k: nat| k <= 4 && a == #[trigger] phase(true, false, k) && b == phase(true, true, k);
    }
    assert forall |a: State, b: State, x: Input| rel(a, b) implies #[trigger] advances(f, g, rel, a, b, x) by {
        let k = choose |k: nat| k <= 4 && a == #[trigger] phase(true, false, k) && b == phase(true, true, k);
        transition(true, false, k);
        transition(true, true, k);
        assert(legal(p.header, a, x) == legal(p.header, b, x));
    }
    assert(simulates(f, g, rel));
    assert forall |xs: History| #[trigger] agrees_at(p, g, xs) by { histories(f, g, rel, xs); }
    assert(slots(p).eligible(p, narrow()));
    module(p);
    let l = layout(p);
    first_write_requires_storage(l);
    assert(ranks(narrow())[0] == 1);
    assert forall |other: Layout| #[trigger] slots(p).eligible(p, other) implies
        !improves(ranks(other), ranks(narrow())) by {
        first_write_requires_storage(other);
        assert(ranks(other)[0] == other[0].rank());
    }
    if l[0].rank() > 1 {
        assert(ranks(l)[0] == l[0].rank());
        assert(improves(ranks(narrow()), ranks(l)));
        assert(!slots(p).eligible(p, narrow()));
    }
    transition(true, true, 0);
    initialized(p.header, trial(true, true));
    last_step(p.header, trial(true, true), Seq::empty(), Input::Run, (Event::Silent, g.start));
    assert(!cell().admits(p.header.signatures.store, big(0)));
}

proof fn full_read(machine: bool, k: nat)
    requires k <= 4
    ensures ({
        let xs = Seq::new(k + 1, |i: int| input(i as nat));
        replay(saved(false).header, trial(false, machine), xs) ==
            Some((event(false, machine, k), phase(false, machine, if k == 4 { 2 } else { k + 1 })))
    })
    decreases k
{
    let h = saved(false).header;
    let r = trial(false, machine);
    let pre = Seq::new(k, |i: int| input(i as nat));
    if k > 0 { full_read(machine, (k - 1) as nat); }
    else { assert(pre =~= Seq::<Input>::empty()); initialized(h, r); }
    transition(false, machine, k);
    assert(pre.push(input(k)) =~= Seq::new(k + 1, |i: int| input(i as nat)));
    last_step(h, r, pre, input(k), replay(h, r, pre).unwrap());
}

proof fn lost_high_word()
    ensures typed(saved(false)), !slots(saved(false)).eligible(saved(false), narrow())
{
    saved_typed(false);
    full_read(false, 4);
    full_read(true, 4);
    let xs = Seq::new(5, |i: int| input(i as nat));
    assert(!agrees_at(saved(false), storage(saved(false), narrow()), xs));
}

spec fn read_empty() -> Source {
    script(seq![block(get(1), Action::Return)], Seq::empty())
}

proof fn unwritten()
    ensures ({
        let p = read_empty();
        &&& layout(p)[0] == Carrier::Vacant
        &&& replay(p.header, compiled(lower(p), layout(p)), seq![Input::Run])
            matches Some((e, _)) && e == Event::Return(atom(Atom::Undefined))
    })
{
    let p = read_empty();
    let h = p.header;
    let s = initial(h);
    entry(p);
    names_become_slots(h.initial, s.heap);
    assert(p.code[0] == block(get(1), Action::Return));
    assert(typed_block(p, 0));
    module(p);
    let l = seq![Carrier::Vacant];
    let f = system(h, guest(p));
    let g = storage(p, l);
    let done = State { ready: Seq::empty(), ..s };
    let rel = |a: State, b: State| a == b && (a == s || a == done);
    assert(s.ready[0] == h.initial);
    assert(source(p, s, Input::Run).1.ready =~= done.ready);
    block_lowering(p, h.initial, s.heap, 0, s.store, s.functions);
    assert forall |a: State, b: State, x: Input| rel(a, b) implies #[trigger] advances(f, g, rel, a, b, x) by {
        if legal(h, a, x) {
            assert(a == s && x == Input::Run);
            dispatch_order(s, source_effect(p, h.initial, s.heap, 0, s.store, s.functions));
        }
    }
    assert(simulates(f, g, rel));
    assert forall |xs: History| #[trigger] agrees_at(p, g, xs) by { histories(f, g, rel, xs); }
    assert(slots(p).eligible(p, l));
    if layout(p)[0] != Carrier::Vacant {
        assert(ranks(l)[0] == 0 && ranks(layout(p))[0] > 0);
        assert(improves(ranks(l), ranks(layout(p))));
    }
    initialized(h, guest(p));
    last_step(h, guest(p), Seq::empty(), Input::Run, (Event::Silent, s));
    assert(agrees(p, layout(p), seq![Input::Run]));
}

pub(super) proof fn acceptance() {
    unwritten();
    cheap_when_masked();
    lost_high_word();
}

}
