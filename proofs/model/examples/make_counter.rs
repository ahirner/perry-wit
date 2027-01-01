use super::*;
use crate::numbers::{Float, Numeric, integral_exact, power_positive, unit};
use crate::logical::atoms;
use crate::schemes::{position, tuple};
use crate::allocation::{activation, fresh, initializes};

verus! {

spec fn local() -> Binding {
    Binding { region: 0, domain: atoms(|a: Atom| a matches Atom::Num(Numeric::Number(_))) }
}

spec fn zero() -> Float { Float::from_integer(0) }
spec fn one() -> Float { Float::from_integer(1) }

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

// Each handle increments its first capture and returns its last capture.
struct Factory { width: nat, arity: nat, views: Seq<Projection> }

spec fn locals(n: nat) -> Store { Seq::new(n, |_: int| local()) }
spec fn zeros(n: nat) -> Seq<Data> { Seq::new(n, |_: int| atom(number(zero()))) }
spec fn outer(pc: nat) -> Closure { Closure { pc, env: Seq::empty() } }

impl Factory {
    spec fn valid(self) -> bool {
        &&& self.views.len() > 0 && self.arity > 0 && self.width > 0
        &&& forall |i: int| 0 <= i < self.views.len() ==> {
            let v = #[trigger] self.views[i];
            v.pc == 3 && v.slots.len() == self.arity && v.scoped(self.width)
        }
    }

    spec fn program(self) -> Source {
        let init = tuple(zeros(self.width), 0);
        let code = seq![
            block(literal(Atom::Null), Action::Return),
            block(Term::Literal(init), Action::Enter(locals(self.width), 2)),
            block(literal(Atom::Null), Action::Publish(self.views)),
            block(literal(number(one())), Action::Update(0, Arithmetic::Add, Dest::Local(4), None)),
            block(get(self.arity), Action::Return),
        ];
        let p = script(code, seq![outer(1)]);
        let root = Signature { captures: Seq::empty(), arg: Shape::Atom };
        let body = Signature { captures: locals(self.width), arg: init.shape() };
        let call = Signature { captures: locals(self.arity), arg: Shape::Atom };
        let signatures = Context { store: Seq::empty(), code: seq![root, root, body, call, call] };
        let initial = outer(0).bind(atom(Atom::Null));
        Program { header: Header { signatures, initial, ..p.header }, ..p }
    }
}

proof fn initializers(n: nat)
    ensures
        initializes(tuple(zeros(n), 0), n),
        forall |i: nat| i < n ==> #[trigger] tuple(zeros(n), 0).lookup(i) == atom(number(zero()))
{
    assert forall |i: nat| i < n implies #[trigger] tuple(zeros(n), 0).lookup(i) == atom(number(zero())) by {
        position(zeros(n), 0, i as int);
    }
}

proof fn typed_factory(d: Factory)
    requires d.valid()
    ensures typed(d.program())
{
    let p = d.program();
    let h = p.header;
    let ctx = h.signatures;
    assert(h.exports[0] == outer(1));
    assert(argument(h, 0, atom(Atom::Null)));
    assert(callable_export(h, 0));
    assert(completion(h, true, Atom::Null));
    initializers(d.width);
    tuple_shape(zeros(d.arity), 1);
    position(zeros(d.arity), 1, d.arity - 1);
    reveal_with_fuel(Term::<_>::typed, 2);
    reveal_with_fuel(Shape::member, 2);
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4);
        assert(b.operand.typed(ctx.code[k].frame()));
        assert forall |j: Job, heap: Heap, id: nat, live: Store|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live))
                && valid_heap(heap, live) implies
            links(#[trigger] b.action.effect(j.call.env, heap, b.operand.eval(j.frame(heap)), id, live),
                ctx.at(live), 1) by {
            let env = j.call.env;
            let e = b.action.effect(env, heap, b.operand.eval(j.frame(heap)), id, live);
            if k == 1 {
                let next = e.after(live);
                let f = e.now.unwrap().call;
                assert forall |i: int| 0 <= i < d.width implies {
                    let c = #[trigger] f.env[i];
                    c.live(next) && c.binding(next) == local()
                } by {
                    assert(f.env[i].identity == live.len() + i);
                    assert(next[live.len() + i] == locals(d.width)[i]);
                }
                assert(e.now.unwrap().valid(ctx.at(next)));
                assert forall |c: Cell| #[trigger] e.writes.contains_key(c) implies
                    c.admits(next, e.writes[c]) && c.binding(next).region < 1 by {
                    let i = (c.identity - live.len()) as nat;
                    assert(next[c.identity as int] == locals(d.width)[i as int]);
                    assert(tuple(zeros(d.width), 0).lookup(i) == atom(number(zero())));
                }
            } else if k == 2 {
                let fs = e.event->Publish_0;
                assert forall |i: int| 0 <= i < fs.len() implies #[trigger] fs[i].accepts(ctx.at(live), Shape::Atom) by {
                    let v = d.views[i];
                    assert(fs[i] == v.close(env));
                    assert forall |r: int| 0 <= r < d.arity implies {
                        let c = #[trigger] fs[i].env[r];
                        c.live(live) && c.binding(live) == local()
                    } by {
                        assert(v.slots[r] < d.width);
                        assert(fs[i].env[r] == env[v.slots[r] as int]);
                    }
                }
            } else if k == 3 {
                let c = env[0];
                assert(c.binding(live) == local());
                if heap.contains_key(c) { assert(c.admits(live, heap[c])); }
            }
        }
    }
}

// The reference machine numbers activations in creation order.
enum Command { Make, Call(nat, nat) }

struct Trace {
    made: nat,
    counts: Seq<nat>,
    inputs: History,
    answer: Event,
    allowed: bool,
}

impl Factory {
    spec fn offset(self, a: nat) -> nat { a * self.width }

    spec fn slot(self, a: nat, i: nat, k: int) -> nat {
        self.offset(a) + self.views[i as int].slots[k]
    }

    spec fn handles(self, a: nat) -> Seq<Closure> {
        Seq::new(self.views.len(), |i: int| Closure {
            pc: 3, env: Seq::new(self.arity, |k: int| Cell { identity: self.slot(a, i as nat, k) }),
        })
    }

    spec fn trace(self, cmds: Seq<Command>) -> Trace
        decreases cmds.len()
    {
        if cmds.len() == 0 {
            Trace { made: 0, counts: Seq::empty(), allowed: true, inputs: seq![Input::Run],
                answer: Event::Return(atom(Atom::Null)) }
        } else {
            let t = self.trace(cmds.drop_last());
            match cmds.last() {
                Command::Make => Trace {
                    made: t.made + 1, counts: t.counts + Seq::new(self.width, |_: int| 0nat),
                    answer: Event::Publish(self.handles(t.made)),
                    inputs: t.inputs.push(Input::Call(0, atom(Atom::Null))).push(Input::Run).push(Input::Run),
                    ..t
                },
                Command::Call(a, i) if a >= t.made || i >= self.views.len() => Trace { allowed: false, ..t },
                Command::Call(a, i) => {
                    let write = self.slot(a, i, 0) as int;
                    let read = self.slot(a, i, self.arity - 1) as int;
                    let counts = t.counts.update(write, t.counts[write] + 1);
                    Trace {
                        counts, answer: Event::Return(atom(number(value(counts[read])))),
                        inputs: t.inputs.push(Input::Invoke(self.handles(a)[i as int]))
                            .push(Input::Run).push(Input::Run), ..t
                    }
                },
            }
        }
    }

    spec fn models(self, cmds: Seq<Command>) -> bool {
        let t = self.trace(cmds);
        let p = self.program();
        replay(p.header, guest(p), t.inputs) matches Some((e, s)) && e == t.answer && self.represents(s, t)
    }

    spec fn issued(self, s: State, n: nat) -> bool {
        &&& status(s) == Status::Idle
        &&& s.store.len() == self.offset(n)
        &&& forall |f: Closure| #[trigger] s.published.contains(f) <==>
            exists |a: nat| a < n && #[trigger] self.handles(a).contains(f)
    }

    spec fn represents(self, s: State, t: Trace) -> bool {
        &&& self.issued(s, t.made)
        &&& t.counts.len() == s.store.len()
        &&& forall |k: nat| k < t.counts.len() ==>
            #[trigger] (Cell { identity: k }).read(s.heap) == number(value(t.counts[k as int]))
    }

    proof fn bounds(self, a: nat, i: nat, k: int)
        requires self.valid(), i < self.views.len(), 0 <= k < self.arity
        ensures
            self.handles(a)[i as int].env[k].identity == self.slot(a, i, k),
            self.offset(a) <= self.slot(a, i, k) < self.offset(a + 1)
    {
        assert(self.views[i as int].slots[k] < self.width);
        assert(self.offset(a + 1) == self.offset(a) + self.width) by(nonlinear_arith);
    }
}

proof fn create(d: Factory, cmds: Seq<Command>)
    requires d.valid(), cmds.len() > 0, cmds.last() == Command::Make,
        d.models(cmds.drop_last())
    ensures d.models(cmds)
{
    let t = d.trace(cmds.drop_last());
    let p = d.program();
    let h = p.header;
    let r = guest(p);
    let call = Input::Call(0, atom(Atom::Null));
    let xs = t.inputs;
    let s = replay(h, r, xs).unwrap().1;
    let n = t.made;
    let fs = d.handles(n);
    initializers(d.width);
    assert(h.exports[0] == outer(1));
    last_step(h, r, xs, call, (t.answer, s));
    let a = source(p, s, call);
    assert(a.1.ready[0].call == outer(1));
    last_step(h, r, xs.push(call), Input::Run, a);
    let b = source(p, a.1, Input::Run);
    activation(a.1, locals(d.width), Seq::empty(), tuple(zeros(d.width), 0), 2);
    let f = b.1.ready[0].call;
    assert(f.pc == 2);
    last_step(h, r, xs.push(call).push(Input::Run), Input::Run, b);
    let (e, u) = source(p, b.1, Input::Run);
    assert(e->Publish_0 =~= fs) by {
        assert forall |i: int| 0 <= i < fs.len() implies e->Publish_0[i] == #[trigger] fs[i] by {
            let v = d.views[i];
            assert(e->Publish_0[i] == v.close(f.env));
            assert(v.close(f.env).env =~= fs[i].env) by {
                assert forall |k: int| 0 <= k < d.arity implies v.close(f.env).env[k] == #[trigger] fs[i].env[k] by {
                    d.bounds(n, i as nat, k);
                    assert(f.env[v.slots[k] as int].identity == d.offset(n) + v.slots[k]);
                }
            }
        }
    }
    assert(u.ready.len() == 0 && u.pending.dom().is_empty());
    assert(d.offset(n + 1) == d.offset(n) + d.width) by(nonlinear_arith);
    assert forall |g: Closure| #[trigger] u.published.contains(g) <==>
        (exists |a: nat| a < n + 1 && #[trigger] d.handles(a).contains(g)) by {
        assert(u.published.contains(g) == (s.published.contains(g) || fs.contains(g)));
        if exists |a: nat| a < n + 1 && #[trigger] d.handles(a).contains(g) {
            let a = choose |a: nat| a < n + 1 && #[trigger] d.handles(a).contains(g);
            if a < n { assert(s.published.contains(g)); }
        } else if s.published.contains(g) {
            let a = choose |a: nat| a < n && #[trigger] d.handles(a).contains(g);
            assert(false);
        }
    }
    let counts = d.trace(cmds).counts;
    assert(counts == t.counts + Seq::new(d.width, |_: int| 0nat));
    assert(u.heap == b.1.heap);
    assert forall |k: nat| k < counts.len() implies
        #[trigger] (Cell { identity: k }).read(u.heap) == number(value(counts[k as int])) by {
        let c = Cell { identity: k };
        if k < t.counts.len() {
            assert(c.read(s.heap) == number(value(t.counts[k as int])));
        } else {
            let i = k - t.counts.len();
            assert(c == fresh(s.store.len(), d.width)[i]);
            assert(tuple(zeros(d.width), 0).lookup(i as nat) == atom(number(zero())));
        }
    }
}

proof fn invoke(d: Factory, cmds: Seq<Command>, a: nat, i: nat)
    requires d.valid(), cmds.len() > 0, cmds.last() == Command::Call(a, i), d.trace(cmds).allowed,
        d.models(cmds.drop_last())
    ensures d.models(cmds)
{
    let t = d.trace(cmds.drop_last());
    let p = d.program();
    let h = p.header;
    let r = guest(p);
    let f = d.handles(a)[i as int];
    let call = Input::Invoke(f);
    let xs = t.inputs;
    let s = replay(h, r, xs).unwrap().1;
    d.bounds(a, i, 0);
    d.bounds(a, i, d.arity - 1);
    assert(d.offset(a + 1) <= d.offset(t.made)) by(nonlinear_arith)
        requires a < t.made;
    let c = f.env[0];
    let n = t.counts[c.identity as int];
    assert(d.handles(a).contains(f));
    assert(s.published.contains(f));
    assert(c.read(s.heap) == number(value(n)));
    last_step(h, r, xs, call, (t.answer, s));
    let entry = source(p, s, call);
    assert(entry.1.ready[0].call == f);
    last_step(h, r, xs.push(call), Input::Run, entry);
    let b = source(p, entry.1, Input::Run);
    increment_value(n);
    let j = b.1.ready[0];
    assert(j.call.pc == 4 && j.call.env == f.env);
    last_step(h, r, xs.push(call).push(Input::Run), Input::Run, b);
    let (e, u) = source(p, b.1, Input::Run);
    assert(u.ready.len() == 0 && u.pending.dom().is_empty());
    let counts = d.trace(cmds).counts;
    assert(counts == t.counts.update(c.identity as int, n + 1));
    assert(u.heap == b.1.heap);
    assert(u.heap =~= s.heap.insert(c, number(value(n + 1)))) by {
        let e = source_effect(p, entry.1.ready[0], s.heap, s.issued, s.store);
        assert(e.writes == Heap::empty().insert(c, number(value(n + 1))));
        assert(e.writes.contains_key(c));
    }
    assert forall |k: nat| k < counts.len() implies
        #[trigger] (Cell { identity: k }).read(u.heap) == number(value(counts[k as int])) by {
        if k != c.identity {
            assert((Cell { identity: k }).read(s.heap) == number(value(t.counts[k as int])));
        }
    }
    let last = f.env[d.arity - 1];
    names_become_slots(j, b.1.heap);
    assert(get(d.arity).eval(j.frame(b.1.heap)) == atom(last.read(u.heap)));
    assert(last.read(u.heap) == number(value(counts[last.identity as int])));
}

proof fn source_model(d: Factory, cmds: Seq<Command>)
    requires d.valid(), d.trace(cmds).allowed
    ensures d.models(cmds)
    decreases cmds.len()
{
    let p = d.program();
    if cmds.len() == 0 {
        let s = initial(p.header);
        initialized(p.header, guest(p));
        last_step(p.header, guest(p), Seq::empty(), Input::Run, (Event::Silent, s));
        assert(s.ready[0].call == outer(0));
        let t = source(p, s, Input::Run).1;
        assert(t.ready.len() == 0 && t.pending.dom().is_empty());
    } else {
        source_model(d, cmds.drop_last());
        match cmds.last() {
            Command::Make => create(d, cmds),
            Command::Call(a, i) => invoke(d, cmds, a, i),
        }
    }
}

spec fn result(d: Factory, cmds: Seq<Command>) -> Option<Step> {
    let p = d.program();
    replay(p.header, compiled(lower(p), layout(p)), d.trace(cmds).inputs)
}

proof fn make_counter(d: Factory, cmds: Seq<Command>)
    requires d.valid(), d.trace(cmds).allowed
    ensures
        typed(d.program()), layout(d.program()).len() == 1,
        result(d, cmds) matches Some((e, s)) && e == d.trace(cmds).answer && d.issued(s, d.trace(cmds).made),
        forall |f: Closure| #[trigger] legal(d.program().header, result(d, cmds).unwrap().1, Input::Invoke(f))
            <==> (exists |a: nat| a < d.trace(cmds).made && #[trigger] d.handles(a).contains(f))
{
    let p = d.program();
    typed_factory(d);
    source_model(d, cmds);
    module(p);
    assert(agrees(p, layout(p), d.trace(cmds).inputs));
    assert(d.issued(result(d, cmds).unwrap().1, d.trace(cmds).made));
}

spec fn factories(n: nat) -> Seq<Command> { Seq::new(n, |_: int| Command::Make) }

proof fn arbitrary_activations(d: Factory, n: nat)
    requires d.valid()
    ensures ({
        let t = d.trace(factories(n));
        &&& t.allowed && t.made == n
        &&& t.counts == Seq::new(d.offset(n), |_: int| 0nat)
        &&& result(d, factories(n)) matches Some((_, s)) && d.issued(s, n)
        &&& forall |a: nat, i: nat| a < n && i < d.views.len() ==>
            #[trigger] legal(d.program().header, result(d, factories(n)).unwrap().1,
                Input::Invoke(d.handles(a)[i as int]))
    })
    decreases n
{
    let cmds = factories(n);
    if n > 0 {
        let m = (n - 1) as nat;
        arbitrary_activations(d, m);
        assert(cmds.last() == Command::Make && cmds.drop_last() =~= factories(m));
        assert(d.offset(n) == d.offset(m) + d.width) by(nonlinear_arith) requires n == m + 1;
    }
    assert(d.trace(cmds).counts =~= Seq::new(d.offset(n), |_: int| 0nat));
    make_counter(d, cmds);
    assert forall |a: nat, i: nat| a < n && i < d.views.len() implies
        #[trigger] legal(d.program().header, result(d, cmds).unwrap().1,
            Input::Invoke(d.handles(a)[i as int])) by {
        assert(d.handles(a).contains(d.handles(a)[i as int]));
    }
}

proof fn disjoint(d: Factory, a: nat, b: nat, i: nat, j: nat, k: int, r: int)
    requires d.valid(), a < b, i < d.views.len(), j < d.views.len(), 0 <= k < d.arity, 0 <= r < d.arity
    ensures d.handles(a)[i as int].env[k] != d.handles(b)[j as int].env[r]
{
    d.bounds(a, i, k);
    d.bounds(b, j, r);
    assert(d.offset(a + 1) <= d.offset(b)) by(nonlinear_arith) requires a < b;
}

spec fn neighbors(width: nat) -> Factory {
    Factory { width, arity: if width == 1 { 1 } else { 2 },
        views: Seq::new(width, |i: int| Projection {
            pc: 3, slots: if width == 1 { seq![0nat] }
                else { seq![i as nat, if i + 1 == width { 0nat } else { (i + 1) as nat }] },
        }),
    }
}

spec fn returns(d: Factory, cmds: Seq<Command>, n: nat) -> bool {
    result(d, cmds) matches Some((e, _)) && e == Event::Return(atom(number(value(n))))
}

proof fn shared_captures(width: nat, n: nat, a: nat)
    requires a < n, width >= 3
    ensures ({
        let start = factories(n);
        let x = start.push(Command::Call(a, 0));
        let y = x.push(Command::Call(a, 1));
        let again = y.push(Command::Call(a, 0));
        let z = again.push(Command::Call(a, (width - 1) as nat));
        let d = neighbors(width);
        &&& returns(neighbors(1), x, 1)
        &&& returns(d, x, 0) && returns(d, y, 0)
        &&& returns(d, again, 1) && returns(d, z, 2)
    })
{
    let start = factories(n);
    let x = start.push(Command::Call(a, 0));
    let y = x.push(Command::Call(a, 1));
    let again = y.push(Command::Call(a, 0));
    let z = again.push(Command::Call(a, (width - 1) as nat));
    assert(x.drop_last() =~= start && x.last() == Command::Call(a, 0));
    assert(y.drop_last() =~= x && y.last() == Command::Call(a, 1));
    assert(again.drop_last() =~= y && again.last() == Command::Call(a, 0));
    assert(z.drop_last() =~= again && z.last() == Command::Call(a, (width - 1) as nat));
    arbitrary_activations(neighbors(1), n);
    make_counter(neighbors(1), x);
    let d = neighbors(width);
    arbitrary_activations(d, n);
    assert(d.offset(a) + 2 < d.offset(n)) by(nonlinear_arith) requires a < n, d.width >= 3;
    assert(d.trace(start).counts[d.offset(a) as int] == 0);
    make_counter(d, x);
    make_counter(d, y);
    make_counter(d, again);
    make_counter(d, z);
}

}
