use super::*;
use crate::numbers::{Float, Numeric, integral_exact, power_positive, unit};
use crate::logical::atoms;
use vstd::prelude::*;

verus! {

spec fn local() -> Binding {
    Binding { region: 0, domain: atoms(|a: Atom| a matches Atom::Num(Numeric::Number(_))) }
}

spec fn zero() -> Float { Float::from_integer(0) }
spec fn one() -> Float { Float::from_integer(1) }

// One static export. Each execution of block 1 binds x, then block 2 returns () => ++x.
spec fn factory() -> Source {
    let code = seq![
        block(literal(Atom::Null), Action::Return),
        block(literal(number(zero())), Action::Enter(local(), 2)),
        block(literal(Atom::Null), Action::Publish(3)),
        block(literal(number(one())), Action::Update(Arithmetic::Add, Dest::Local(4), None)),
        block(get(0), Action::Return),
    ];
    let p = script(code, seq![at(1)]);
    let outer = Signature { capture: shared(), arg: Shape::Atom };
    let inner = Signature { capture: local(), arg: Shape::Atom };
    let signatures = Context { store: seq![shared()], code: seq![outer, outer, inner, inner, inner] };
    Program { header: Header { signatures, ..p.header }, ..p }
}

proof fn typed_factory()
    ensures typed(factory())
{
    let p = factory();
    let h = p.header;
    let ctx = h.signatures;
    assert(h.exports[0] == at(1));
    assert(ctx.store[0] == shared());
    assert(argument(h, 0, atom(Atom::Null)));
    assert(callable_export(h, 0));
    assert(completion(h, true, Atom::Null));
    reveal_with_fuel(Term::<_>::typed, 2);
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4);
        assert(b.operand.typed(ctx.code[k].frame()));
        assert forall |j: Job, heap: Heap, id: nat, live: Store|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live))
                && valid_heap(heap, live) implies
            links(#[trigger] b.action.effect(j.call.cell, heap, b.operand.eval(j.frame(heap)), id, live),
                ctx.at(live), 1) by {
            let c = j.call.cell;
            if k == 1 {
                assert(live.push(local())[live.len() as int] == local());
            }
            if k == 3 && heap.contains_key(c) {
                assert(c.binding(live) == local());
                assert(c.admits(live, heap[c]));
            }
            names_become_slots(j, heap);
        }
    }
}

spec fn counter(i: nat) -> Closure {
    Closure { pc: 3, cell: Cell { identity: i + 1 } }
}

// At 2^53 the next integer is a tie that rounds back to the even significand.
spec fn value(n: nat) -> Float {
    Float::from_integer(if n < 9007199254740992 { n as int } else { 9007199254740992 })
}

proof fn increment_value(n: nat)
    ensures value(n).add(one()) == value(n + 1)
{
    let k: nat = if n < 9007199254740992 { n } else { 9007199254740992 };
    if k < 9007199254740992 { integral_exact(k as int); }
    else { crate::numbers::lost_digit(); }
    integral_exact(1);
    power_positive(1074);
    assert(k * unit() + unit() == (k + 1) * unit()) by(nonlinear_arith);
    assert(value(n) == Float::Finite(false, k * unit()));
    assert(1 * unit() == unit()) by(nonlinear_arith);
    assert(one() == Float::Finite(false, unit()));
    assert(value(n).add(one()) == Float::from_integer(k as int + 1));
}

spec fn issued(s: State, n: nat) -> bool {
    &&& status(s) == Status::Idle
    &&& s.store.len() == n + 1
    &&& forall |i: nat| #[trigger] s.published.contains(counter(i)) <==> i < n
    &&& forall |f: Closure| #[trigger] s.published.contains(f) ==>
        f.pc == 3 && 1 <= f.cell.identity <= n
    &&& forall |i: nat| i < n ==> #[trigger] counter(i).cell.binding(s.store) == local()
}

spec fn represents(s: State, counts: Seq<nat>) -> bool {
    &&& issued(s, counts.len())
    &&& forall |i: nat| i < counts.len() ==>
        #[trigger] counter(i).cell.read(s.heap) == number(value(counts[i as int]))
}

spec fn create(xs: History) -> History {
    xs.push(Input::Call(0, atom(Atom::Null))).push(Input::Run).push(Input::Run)
}

spec fn increment(xs: History, i: nat) -> History {
    xs.push(Input::Invoke(counter(i))).push(Input::Run).push(Input::Run)
}

proof fn boot()
    ensures replay(factory().header, guest(factory()), seq![Input::Run]) matches Some((e, s))
        && e == Event::Return(atom(Atom::Null)) && represents(s, Seq::empty())
{
    let p = factory();
    let s = initial(p.header);
    initialized(p.header, guest(p));
    last_step(p.header, guest(p), Seq::empty(), Input::Run, (Event::Silent, s));
    assert(s.ready[0].call == at(0));
    let t = source(p, s, Input::Run).1;
    assert(t.ready.len() == 0 && t.pending.dom().is_empty());
}

proof fn create_step(xs: History, prev: Event, s: State, counts: Seq<nat>)
    requires replay(factory().header, guest(factory()), xs) == Some((prev, s)), represents(s, counts)
    ensures
        !legal(factory().header, s, Input::Invoke(counter(counts.len()))),
        replay(factory().header, guest(factory()), create(xs)) matches Some((e, t))
            && e == Event::Publish(counter(counts.len())) && represents(t, counts.push(0))
{
    let p = factory();
    let h = p.header;
    let run = guest(p);
    let call = Input::Call(0, atom(Atom::Null));
    let next = counter(counts.len());
    assert(!s.published.contains(next));
    assert(h.exports[0] == at(1));
    assert(h.signatures.store[0] == shared());
    last_step(h, run, xs, call, (prev, s));
    let a = source(p, s, call);
    assert(a.1.ready[0].call == at(1));
    last_step(h, run, xs.push(call), Input::Run, a);
    let b = source(p, a.1, Input::Run);
    assert(crate::allocation::fresh(s.store) == next.cell);
    assert(b.1.ready[0].call == (Closure { pc: 2, cell: next.cell }));
    last_step(h, run, xs.push(call).push(Input::Run), Input::Run, b);
    let t = source(p, b.1, Input::Run).1;
    assert(t.ready.len() == 0 && t.pending.dom().is_empty());
    assert(t.store == s.store.push(local()));
    assert(t.published == s.published.insert(next));
    assert(t.heap == s.heap.insert(next.cell, number(zero())));
    assert forall |i: nat| #[trigger] t.published.contains(counter(i)) <==> i < counts.len() + 1 by {
        assert(s.published.contains(counter(i)) == (i < counts.len()));
    }
    assert forall |i: nat| i < counts.len() + 1 implies
        #[trigger] counter(i).cell.binding(t.store) == local() by {
        if i < counts.len() { assert(counter(i).cell.binding(s.store) == local()); }
    }
    assert forall |i: nat| i < counts.push(0).len() implies
        #[trigger] counter(i).cell.read(t.heap) == number(value(counts.push(0)[i as int])) by {
        if i < counts.len() {
            assert(counter(i).cell.read(s.heap) == number(value(counts[i as int])));
        }
    }
}

proof fn increment_step(xs: History, prev: Event, s: State, counts: Seq<nat>, i: nat)
    requires replay(factory().header, guest(factory()), xs) == Some((prev, s)),
        represents(s, counts), i < counts.len()
    ensures ({
        let n = counts[i as int] + 1;
        replay(factory().header, guest(factory()), increment(xs, i)) matches Some((e, t))
            && e == Event::Return(atom(number(value(n)))) && represents(t, counts.update(i as int, n))
    })
{
    let p = factory();
    let h = p.header;
    let run = guest(p);
    let c = counter(i);
    let invoke = Input::Invoke(c);
    let n = counts[i as int];
    assert(s.published.contains(c));
    assert(c.cell.read(s.heap) == number(value(n)));
    last_step(h, run, xs, invoke, (prev, s));
    let a = source(p, s, invoke);
    assert(a.1.ready[0].call == c);
    last_step(h, run, xs.push(invoke), Input::Run, a);
    let b = source(p, a.1, Input::Run);
    increment_value(n);
    assert(b.1.ready[0].call.pc == 4);
    assert(b.1.ready[0].arg == atom(number(value(n + 1))));
    last_step(h, run, xs.push(invoke).push(Input::Run), Input::Run, b);
    names_become_slots(b.1.ready[0], b.1.heap);
    let t = source(p, b.1, Input::Run).1;
    assert(t.ready.len() == 0 && t.pending.dom().is_empty());
    assert(t.heap == s.heap.insert(c.cell, number(value(n + 1))));
    let next = counts.update(i as int, n + 1);
    assert forall |k: nat| k < next.len() implies
        #[trigger] counter(k).cell.read(t.heap) == number(value(next[k as int])) by {
        if k != i { assert(counter(k).cell.read(s.heap) == number(value(counts[k as int]))); }
    }
}

// The reference trace names a closure by its order of creation.
enum Command { Make, Next(nat) }

spec fn counts(cmds: Seq<Command>) -> Seq<nat>
    decreases cmds.len()
{
    if cmds.len() == 0 { Seq::empty() }
    else {
        let ns = counts(cmds.drop_last());
        match cmds.last() {
            Command::Make => ns.push(0),
            Command::Next(i) => ns.update(i as int, ns[i as int] + 1),
        }
    }
}

spec fn allowed(cmds: Seq<Command>) -> bool
    decreases cmds.len()
{
    cmds.len() == 0 || (allowed(cmds.drop_last()) && match cmds.last() {
        Command::Make => true,
        Command::Next(i) => i < counts(cmds.drop_last()).len(),
    })
}

spec fn inputs(cmds: Seq<Command>) -> History
    decreases cmds.len()
{
    if cmds.len() == 0 { seq![Input::Run] }
    else {
        let xs = inputs(cmds.drop_last());
        match cmds.last() {
            Command::Make => create(xs),
            Command::Next(i) => increment(xs, i),
        }
    }
}

spec fn answer(cmds: Seq<Command>) -> Event {
    if cmds.len() == 0 { Event::Return(atom(Atom::Null)) }
    else {
        let ns = counts(cmds.drop_last());
        match cmds.last() {
            Command::Make => Event::Publish(counter(ns.len())),
            Command::Next(i) => Event::Return(atom(number(value(ns[i as int] + 1)))),
        }
    }
}

proof fn source_model(cmds: Seq<Command>)
    requires allowed(cmds)
    ensures replay(factory().header, guest(factory()), inputs(cmds)) matches Some((e, s))
        && e == answer(cmds) && represents(s, counts(cmds))
    decreases cmds.len()
{
    if cmds.len() == 0 { boot(); }
    else {
        let pre = cmds.drop_last();
        source_model(pre);
        let xs = inputs(pre);
        let prev = replay(factory().header, guest(factory()), xs).unwrap();
        match cmds.last() {
            Command::Make => create_step(xs, prev.0, prev.1, counts(pre)),
            Command::Next(i) => increment_step(xs, prev.0, prev.1, counts(pre), i),
        }
    }
}

spec fn result(cmds: Seq<Command>) -> Option<Step> {
    let p = factory();
    replay(p.header, compiled(lower(p), layout(p)), inputs(cmds))
}

proof fn make_counter(cmds: Seq<Command>)
    requires allowed(cmds)
    ensures
        typed(factory()),
        layout(factory()).len() == 1,
        result(cmds) matches Some((e, s)) && e == answer(cmds) && issued(s, counts(cmds).len()),
        forall |i: nat| #[trigger] legal(factory().header, result(cmds).unwrap().1,
            Input::Invoke(counter(i))) <==> i < counts(cmds).len()
{
    let p = factory();
    typed_factory();
    source_model(cmds);
    module(p);
    assert(agrees(p, layout(p), inputs(cmds)));
    let t = result(cmds).unwrap().1;
    assert(issued(t, counts(cmds).len()));
    assert forall |i: nat| #[trigger] legal(p.header, t, Input::Invoke(counter(i)))
        <==> i < counts(cmds).len() by {
        assert(t.published.contains(counter(i)) == (i < counts(cmds).len()));
    }
}

spec fn factories(n: nat) -> Seq<Command> { Seq::new(n, |_: int| Command::Make) }

proof fn creations(n: nat)
    ensures
        allowed(factories(n)),
        counts(factories(n)) == Seq::new(n, |_: int| 0nat)
    decreases n
{
    let cmds = factories(n);
    if n > 0 {
        creations((n - 1) as nat);
        assert(cmds.last() == Command::Make);
        assert(cmds.drop_last() =~= factories((n - 1) as nat));
    }
    assert(counts(cmds) =~= Seq::new(n, |_: int| 0nat));
}

proof fn arbitrary_activations(n: nat)
    ensures ({
        let cmds = factories(n);
        &&& result(cmds) matches Some((_, s)) && issued(s, n)
        &&& n > 0 ==> result(cmds).unwrap().0 == Event::Publish(counter((n - 1) as nat))
        &&& forall |i: nat, j: nat| 0 <= i < j < n ==>
            #[trigger] counter(i).cell != #[trigger] counter(j).cell
        &&& forall |i: nat| i < n ==>
            (#[trigger] result(cmds.push(Command::Next(i))) matches Some((e, _))
                && e == Event::Return(atom(number(one()))))
    })
{
    let cmds = factories(n);
    creations(n);
    make_counter(cmds);
    if n > 0 {
        assert(cmds.last() == Command::Make);
        assert(cmds.drop_last() =~= factories((n - 1) as nat));
        creations((n - 1) as nat);
    }
    assert forall |i: nat| i < n implies
        (#[trigger] result(cmds.push(Command::Next(i))) matches Some((e, _))
            && e == Event::Return(atom(number(one())))) by {
        let more = cmds.push(Command::Next(i));
        assert(more.drop_last() =~= cmds);
        assert(more.last() == Command::Next(i));
        assert(counts(cmds)[i as int] == 0);
        make_counter(more);
    }
}

proof fn two_counters()
    ensures ({
        let a = factories(2).push(Command::Next(0));
        let b = a.push(Command::Next(1));
        let again = b.push(Command::Next(0));
        &&& result(a) matches Some((x, _)) && x == Event::Return(atom(number(one())))
        &&& result(b) matches Some((y, _)) && y == Event::Return(atom(number(one())))
        &&& result(again) matches Some((z, _)) && z == Event::Return(atom(number(Float::from_integer(2))))
    })
{
    let start = factories(2);
    let a = start.push(Command::Next(0));
    let b = a.push(Command::Next(1));
    let again = b.push(Command::Next(0));
    creations(2);
    assert(a.drop_last() =~= start && a.last() == Command::Next(0));
    assert(b.drop_last() =~= a && b.last() == Command::Next(1));
    assert(again.drop_last() =~= b && again.last() == Command::Next(0));
    assert(counts(start)[0] == 0 && counts(start)[1] == 0);
    reveal_with_fuel(counts, 3);
    reveal_with_fuel(allowed, 3);
    make_counter(a);
    assert(counts(a) =~= seq![1nat, 0nat]);
    make_counter(b);
    assert(counts(b) =~= seq![1nat, 1nat]);
    make_counter(again);
}

}
