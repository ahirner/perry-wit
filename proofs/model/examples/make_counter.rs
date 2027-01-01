use super::*;
use crate::numbers::{Float, Numeric, integral_exact, power_positive, unit};
use crate::logical::atoms;
use crate::schemes::{position, tuple};
use crate::functions::references;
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
enum Scope { Module, Activation }
struct Factory { scope: Scope, width: nat, arity: nat, views: Seq<Projection> }

spec fn locals(n: nat) -> Store { Seq::new(n, |_: int| local()) }
spec fn zeros(n: nat) -> Seq<Data> { Seq::new(n, |_: int| atom(number(zero()))) }
spec fn outer(pc: nat) -> Closure { Closure { pc, env: Seq::empty() } }

impl Factory {
    spec fn valid(self) -> bool {
        &&& self.scope is Module ==> self.width == 1
        &&& self.views.len() > 0 && self.arity > 0 && self.width > 0
        &&& forall |i: int| 0 <= i < self.views.len() ==> {
            let v = #[trigger] self.views[i];
            v.pc == 3 && v.slots.len() == self.arity && v.scoped(self.width)
        }
    }

    spec fn outputs(self) -> Seq<nat> {
        let slots = Seq::new(self.views.len(), |i: int| i as nat);
        if self.scope is Module { slots.push(0) } else { slots }
    }

    spec fn program(self) -> Source {
        let init = tuple(zeros(self.width), 0);
        let shared = self.scope is Module;
        let code = seq![
            if shared { block(literal(number(zero())), Action::Store(0, Dest::Local(6))) }
            else { block(literal(Atom::Null), Action::Return) },
            if shared { block(get(0), Action::Transfer(Dest::Local(2))) }
            else { block(Term::Literal(init), Action::Enter(locals(self.width), 2)) },
            block(literal(Atom::Null), Action::Create(self.views, Dest::Local(5))),
            block(literal(number(one())), Action::Update(0, Arithmetic::Add, Dest::Local(4), None)),
            block(get(self.arity), Action::Return),
            block(get(0), Action::Publish(self.outputs())),
            block(literal(Atom::Null), Action::Return),
        ];
        let store = if shared { locals(1) } else { Seq::empty() };
        let p = script(code, seq![if shared { at(1) } else { outer(1) }]);
        let root = Signature { captures: store, arg: Shape::Atom };
        let body = Signature { captures: locals(self.width), arg: if shared { Shape::Atom } else { init.shape() } };
        let call = Signature { captures: locals(self.arity), arg: Shape::Atom };
        let publish = Signature { captures: locals(self.width), arg: fields(self.views.len(), 0) };
        let signatures = Context { store, code: seq![root, root, body, call, call, publish, root] };
        let initial = (if shared { at(0) } else { outer(0) }).bind(atom(Atom::Null));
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
    assert(h.exports[0] == if d.scope is Module { at(1) } else { outer(1) });
    assert(argument(h, 0, atom(Atom::Null)));
    assert(callable_export(h, 0));
    assert(completion(h, true, Atom::Null));
    initializers(d.width);
    tuple_shape(zeros(d.arity), 1);
    position(zeros(d.arity), 1, d.arity - 1);
    tuple_shape(zeros(d.width), 0);
    tuple_shape(zeros(d.views.len()), 0);
    assert forall |i: nat| i < d.width implies #[trigger] fields(d.width, 0).member(i) == Some(Shape::Atom) by {
        position(zeros(d.width), 0, i as int);
    }
    assert forall |i: int| 0 <= i < d.outputs().len() implies
        fields(d.views.len(), 0).member(#[trigger] d.outputs()[i]) == Some(Shape::Atom) by {
        assert(d.outputs()[i] < d.views.len());
        position(zeros(d.views.len()), 0, d.outputs()[i] as int);
    }
    assert(locals(d.width) + Seq::empty() =~= locals(d.width));
    assert forall |i: int| 0 <= i < d.views.len() implies #[trigger] d.views[i].checked(ctx, locals(d.width)) by {
        let v = d.views[i];
        assert(v.pc == 3);
        assert forall |r: int| 0 <= r < v.slots.len() implies
            locals(d.arity)[r] == locals(d.width)[#[trigger] v.slots[r] as int] by {
            assert(v.slots[r] < d.width);
        }
    }
    reveal_with_fuel(Term::<_>::output, 2);
    reveal_with_fuel(Term::<_>::typed, 2);
    reveal_with_fuel(Shape::member, 2);
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6);
        assert(b.operand.typed(ctx.code[k].frame()));
        assert forall |j: Job, heap: Heap, id: nat, live: Store, objects: Functions|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live))
                && valid_heap(heap, live) implies
            links(#[trigger] b.action.effect(j.call.env, heap, b.operand.eval(j.frame(heap)), id, live, objects),
                ctx.at(live), 1, objects) by {
            let env = j.call.env;
            let e = b.action.effect(env, heap, b.operand.eval(j.frame(heap)), id, live, objects);
            names_become_slots(j, heap);
            if k == 1 && d.scope is Activation {
                let next = e.after(live);
                let f = e.now().unwrap().call;
                assert forall |i: int| 0 <= i < d.width implies {
                    let c = #[trigger] f.env[i];
                    c.live(next) && c.binding(next) == local()
                } by {
                    assert(f.env[i].identity == live.len() + i);
                    assert(next[live.len() + i] == locals(d.width)[i]);
                }
                assert(e.now().unwrap().valid(ctx.at(next)));
                assert forall |c: Cell| #[trigger] e.writes.contains_key(c) implies
                    c.admits(next, e.writes[c]) && c.binding(next).region < 1 by {
                    let i = (c.identity - live.len()) as nat;
                    assert(next[c.identity as int] == locals(d.width)[i as int]);
                    assert(tuple(zeros(d.width), 0).lookup(i) == atom(number(zero())));
                }
            } else if k == 2 {
                tuple_shape(references(objects.len(), d.views.len()), 0);
                let fs = e.created;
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
            } else if k == 5 {
                if let Event::Publish(fs) = e.event {
                    let slots = d.outputs();
                    assert forall |i: int| 0 <= i < fs.len() implies #[trigger] fs[i].live(objects) by {
                        assert(j.arg.lookup(slots[i]) matches Data::Atom(Atom::Function(f)) && f.live(objects));
                    }
                }
            } else if k == 0 && d.scope is Module {
                assert(env[0].binding(live) == local());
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
    spec fn offset(self, a: nat) -> nat {
        if self.scope is Module { 0 } else { a * self.width }
    }

    spec fn size(self, n: nat) -> nat { if self.scope is Module { 1 } else { self.offset(n) } }

    spec fn id(self, a: nat, i: nat) -> FunctionId {
        FunctionId { index: a * self.views.len() + i }
    }

    spec fn returned(self, a: nat) -> Seq<FunctionId> {
        let ids = Seq::new(self.views.len(), |i: int| self.id(a, i as nat));
        if self.scope is Module { ids.push(self.id(a, 0)) } else { ids }
    }

    spec fn slot(self, a: nat, i: nat, k: int) -> nat {
        self.offset(a) + self.views[i as int].slots[k]
    }

    spec fn entries(self, a: nat) -> Seq<Closure> {
        Seq::new(self.views.len(), |i: int| Closure {
            pc: 3, env: Seq::new(self.arity, |k: int| Cell { identity: self.slot(a, i as nat, k) }),
        })
    }

    spec fn trace(self, cmds: Seq<Command>) -> Trace
        decreases cmds.len()
    {
        if cmds.len() == 0 {
            Trace { made: 0, counts: Seq::new(self.size(0), |_: int| 0nat), allowed: true,
                inputs: if self.scope is Module { seq![Input::Run, Input::Run] } else { seq![Input::Run] },
                answer: Event::Return(atom(Atom::Null)) }
        } else {
            let t = self.trace(cmds.drop_last());
            match cmds.last() {
                Command::Make => Trace {
                    made: t.made + 1,
                    counts: if self.scope is Module { t.counts } else { t.counts + Seq::new(self.width, |_: int| 0nat) },
                    answer: Event::Publish(self.returned(t.made)),
                    inputs: t.inputs.push(Input::Call(0, atom(Atom::Null)))
                        .push(Input::Run).push(Input::Run).push(Input::Run),
                    ..t
                },
                Command::Call(a, index) if a >= t.made || index >= self.returned(a).len() =>
                    Trace { allowed: false, ..t },
                Command::Call(a, index) => {
                    let i = if index < self.views.len() { index } else { 0nat };
                    let write = self.slot(a, i, 0) as int;
                    let read = self.slot(a, i, self.arity - 1) as int;
                    let counts = t.counts.update(write, t.counts[write] + 1);
                    Trace {
                        counts, answer: Event::Return(atom(number(value(counts[read])))),
                        inputs: t.inputs.push(Input::Invoke(self.returned(a)[index as int]))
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
        &&& s.store.len() == self.size(n)
        &&& s.functions.len() == n * self.views.len()
        &&& forall |f: FunctionId| #[trigger] s.published.contains(f) <==> f.index < s.functions.len()
        &&& forall |a: nat, i: nat| a < n && i < self.views.len() ==>
            #[trigger] self.id(a, i).entry(s.functions) == self.entries(a)[i as int]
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
            self.entries(a)[i as int].env[k].identity == self.slot(a, i, k),
            self.offset(a) <= self.slot(a, i, k) < self.size(a + 1),
            a * self.views.len() <= self.id(a, i).index < (a + 1) * self.views.len()
    {
        assert(self.views[i as int].slots[k] < self.width);
        assert((a + 1) * self.width == a * self.width + self.width) by(nonlinear_arith);
        assert((a + 1) * self.views.len() == a * self.views.len() + self.views.len()) by(nonlinear_arith);
    }
}

proof fn registration(d: Factory, n: nat, s: State, u: State)
    requires d.valid(), d.issued(s, n), status(u) == Status::Idle, u.store.len() == d.size(n + 1),
        u.functions == s.functions + d.entries(n),
        u.published == s.published.union(d.returned(n).to_set())
    ensures d.issued(u, n + 1)
{
    let base = s.functions.len();
    let ids = d.returned(n);
    let entries = d.entries(n);
    assert((n + 1) * d.views.len() == n * d.views.len() + d.views.len()) by(nonlinear_arith);
    assert forall |g: FunctionId| #[trigger] u.published.contains(g) <==> g.index < u.functions.len() by {
        assert(u.published.contains(g) == (s.published.contains(g) || ids.contains(g)));
        if base <= g.index < u.functions.len() {
            assert(ids[g.index - base] == g);
        }
        if ids.contains(g) {
            let i = choose |i: int| 0 <= i < ids.len() && ids[i] == g;
            if i < entries.len() { assert(ids[i].index == base + i); }
            else { assert(ids[i].index == base); }
        }
    }
    assert forall |m: nat, i: nat| m < n + 1 && i < d.views.len() implies
        #[trigger] d.id(m, i).entry(u.functions) == d.entries(m)[i as int] by {
        if m < n {
            d.bounds(m, i, 0);
            assert((m + 1) * d.views.len() <= n * d.views.len()) by(nonlinear_arith) requires m < n;
            assert(d.id(m, i).entry(s.functions) == d.entries(m)[i as int]);
        } else { assert(u.functions[base + i as int] == entries[i as int]); }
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
    let entries = d.entries(n);
    let ids = d.returned(n);
    initializers(d.width);
    assert(h.exports[0] == if d.scope is Module { at(1) } else { outer(1) });
    last_step(h, r, xs, call, (t.answer, s));
    let a = source(p, s, call);
    assert(a.1.ready[0].call == h.exports[0]);
    names_become_slots(a.1.ready[0], s.heap);
    last_step(h, r, xs.push(call), Input::Run, a);
    let b = source(p, a.1, Input::Run);
    if d.scope is Activation {
        activation(a.1, locals(d.width), Seq::empty(), tuple(zeros(d.width), 0), 2);
    }
    let f = b.1.ready[0].call;
    assert(f.pc == 2 && f.env.len() == d.width);
    let pre = xs.push(call).push(Input::Run);
    last_step(h, r, pre, Input::Run, b);
    let c = source(p, b.1, Input::Run);
    crate::functions::creation(b.1, f.env, d.views, Dest::Local(5), atom(Atom::Null));
    let j = c.1.ready[0];
    assert(j.call.pc == 5);
    let base = s.functions.len();
    assert forall |i: int| 0 <= i < entries.len() implies
        c.1.functions[base + i] == #[trigger] entries[i] by {
        let v = d.views[i];
        assert(c.1.functions[base + i] == v.close(f.env));
        assert(v.close(f.env).env =~= entries[i].env) by {
            assert forall |k: int| 0 <= k < d.arity implies
                v.close(f.env).env[k] == #[trigger] entries[i].env[k] by {
                d.bounds(n, i as nat, k);
                assert(f.env[v.slots[k] as int].identity == d.offset(n) + v.slots[k]);
            }
        }
    }
    let slots = d.outputs();
    assert forall |i: int| #![trigger ids[i]] 0 <= i < slots.len() implies ids[i].live(c.1.functions)
        && j.arg.lookup(slots[i]) == atom(Atom::Function(ids[i])) by {
        let k = slots[i] as int;
        assert(0 <= k < d.views.len());
        assert(ids[i].index == base + k);
        assert(d.views[k].close(f.env) == entries[k]);
    }
    names_become_slots(j, c.1.heap);
    crate::functions::publication(c.1, j.call.env, j.arg, slots, ids);
    last_step(h, r, pre.push(Input::Run), Input::Run, c);
    let (e, u) = source(p, c.1, Input::Run);
    assert(e == Event::Publish(ids));
    assert(u.ready.len() == 0 && u.pending.dom().is_empty());
    assert(u.functions =~= s.functions + entries);
    if d.scope is Activation {
        assert(d.offset(n + 1) == d.offset(n) + d.width) by(nonlinear_arith) requires d.scope is Activation;
    }
    registration(d, n, s, u);
    let counts = d.trace(cmds).counts;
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

proof fn invoke(d: Factory, cmds: Seq<Command>, a: nat, index: nat)
    requires d.valid(), cmds.len() > 0, cmds.last() == Command::Call(a, index), d.trace(cmds).allowed,
        d.models(cmds.drop_last())
    ensures d.models(cmds)
{
    let t = d.trace(cmds.drop_last());
    let p = d.program();
    let h = p.header;
    let r = guest(p);
    let i = if index < d.views.len() { index } else { 0nat };
    let f = d.entries(a)[i as int];
    let id = d.returned(a)[index as int];
    let call = Input::Invoke(id);
    let xs = t.inputs;
    let s = replay(h, r, xs).unwrap().1;
    d.bounds(a, i, 0);
    d.bounds(a, i, d.arity - 1);
    assert((a + 1) * d.views.len() <= t.made * d.views.len()) by(nonlinear_arith) requires a < t.made;
    assert((a + 1) * d.width <= t.made * d.width) by(nonlinear_arith) requires a < t.made;
    assert(id == d.id(a, i));
    assert(id.entry(s.functions) == f);
    let c = f.env[0];
    let n = t.counts[c.identity as int];
    assert(s.published.contains(id));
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
        let e = source_effect(p, entry.1.ready[0], s.heap, s.issued, s.store, s.functions);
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
        assert(s.ready[0].call == p.header.initial.call);
        let b = source(p, s, Input::Run);
        if d.scope is Module {
            assert(b.1.ready[0].call == at(6));
            last_step(p.header, guest(p), seq![Input::Run], Input::Run, b);
            assert(seq![Input::Run].push(Input::Run) =~= d.trace(cmds).inputs);
            let u = source(p, b.1, Input::Run).1;
            assert(u.ready.len() == 0 && u.pending.dom().is_empty());
            assert(cell().read(u.heap) == number(zero()));
        } else {
            assert(b.1.ready.len() == 0 && b.1.pending.dom().is_empty());
        }
    } else {
        source_model(d, cmds.drop_last());
        match cmds.last() {
            Command::Make => create(d, cmds),
            Command::Call(a, i) => invoke(d, cmds, a, i),
        }
    }
}

spec fn source_state(d: Factory, cmds: Seq<Command>) -> State {
    let p = d.program();
    replay(p.header, guest(p), d.trace(cmds).inputs).unwrap().1
}

spec fn result(d: Factory, cmds: Seq<Command>) -> Option<Step> {
    let p = d.program();
    replay(p.header, compiled(lower(p), layout(p)), d.trace(cmds).inputs)
}

proof fn make_counter(d: Factory, cmds: Seq<Command>)
    requires d.valid(), d.trace(cmds).allowed
    ensures
        typed(d.program()), layout(d.program()).len() == 1,
        result(d, cmds) matches Some((e, s)) && e == d.trace(cmds).answer && observe(s) == observe(source_state(d, cmds)),
        d.issued(source_state(d, cmds), d.trace(cmds).made),
        forall |f: FunctionId| #[trigger] legal(d.program().header, result(d, cmds).unwrap().1, Input::Invoke(f))
            <==> f.index < d.trace(cmds).made * d.views.len()
{
    let p = d.program();
    typed_factory(d);
    source_model(d, cmds);
    module(p);
    assert(agrees(p, layout(p), d.trace(cmds).inputs));
    assert(d.issued(source_state(d, cmds), d.trace(cmds).made));
}

spec fn factories(n: nat) -> Seq<Command> { Seq::new(n, |_: int| Command::Make) }

proof fn arbitrary_activations(d: Factory, n: nat)
    requires d.valid()
    ensures ({
        let t = d.trace(factories(n));
        &&& t.allowed && t.made == n
        &&& t.counts == Seq::new(d.size(n), |_: int| 0nat)
        &&& d.issued(source_state(d, factories(n)), n)
        &&& result(d, factories(n)) matches Some((e, s)) && observe(s) == observe(source_state(d, factories(n)))
            && (n > 0 ==> e == Event::Publish(d.returned((n - 1) as nat)))
    })
    decreases n
{
    let cmds = factories(n);
    if n > 0 {
        let m = (n - 1) as nat;
        arbitrary_activations(d, m);
        assert(cmds.last() == Command::Make && cmds.drop_last() =~= factories(m));
        assert(n * d.width == m * d.width + d.width) by(nonlinear_arith) requires n == m + 1;
    }
    assert(d.trace(cmds).counts =~= Seq::new(d.size(n), |_: int| 0nat));
    make_counter(d, cmds);
}

spec fn comparison(d: Factory, n: nat, a: FunctionId, b: FunctionId, equal: bool) -> bool {
    let p = d.program();
    let xs = d.trace(factories(n)).inputs;
    replay(p.header, compiled(lower(p), layout(p)), xs.push(Input::Same(a, b))) matches Some((e, _))
        && e == Event::Return(atom(Atom::Bool(equal)))
}

proof fn object_identity(d: Factory, n: nat, a: nat, b: nat, i: nat, j: nat, k: int, r: int)
    requires d.valid(), a <= b < n, i < d.views.len(), j < d.views.len(), 0 <= k < d.arity, 0 <= r < d.arity
    ensures ({
        let f = d.id(a, i);
        let g = d.id(b, j);
        let state = result(d, factories(n)).unwrap().1;
        &&& result(d, factories(n)) is Some
        &&& legal(d.program().header, state, Input::Invoke(f))
        &&& comparison(d, n, f, g, a == b && i == j)
        &&& f.entry(source_state(d, factories(n)).functions).env[k]
            == g.entry(source_state(d, factories(n)).functions).env[r] <==>
            (a == b || d.scope is Module) && d.views[i as int].slots[k] == d.views[j as int].slots[r]
    })
{
    let p = d.program();
    let cmds = factories(n);
    arbitrary_activations(d, n);
    typed_factory(d);
    module(p);
    d.bounds(a, i, k);
    d.bounds(b, j, r);
    if a < b {
        assert((a + 1) * d.width <= b * d.width) by(nonlinear_arith) requires a < b;
        assert((a + 1) * d.views.len() <= b * d.views.len()) by(nonlinear_arith) requires a < b;
    }
    assert((b + 1) * d.views.len() <= n * d.views.len()) by(nonlinear_arith) requires b < n;
    let f = d.id(a, i);
    let g = d.id(b, j);
    let state = result(d, cmds).unwrap().1;
    let objects = source_state(d, cmds).functions;
    assert(f.entry(objects) == d.entries(a)[i as int]);
    assert(g.entry(objects) == d.entries(b)[j as int]);
    assert(state.published.contains(f) && state.published.contains(g));
    assert(compares(p.header, compiled(lower(p), layout(p)), d.trace(cmds).inputs, f, g));
}

spec fn neighbors(width: nat) -> Factory {
    Factory { scope: Scope::Activation, width, arity: if width == 1 { 1 } else { 2 },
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
    assert(a * d.width + 2 < n * d.width) by(nonlinear_arith) requires a < n, d.width >= 3;
    assert(d.trace(start).counts[d.offset(a) as int] == 0);
    make_counter(d, x);
    make_counter(d, y);
    make_counter(d, again);
    make_counter(d, z);
}

// Each publication returns the newly created function and a copy of its reference.
spec fn shared_counter() -> Factory { Factory { scope: Scope::Module, ..neighbors(1) } }

spec fn published(a: nat) -> Seq<FunctionId> {
    result(shared_counter(), factories(a + 1)).unwrap().0->Publish_0
}

proof fn same_environment(n: nat, first: nat, second: nat)
    requires first < second < n
    ensures ({
        let d = shared_counter();
        let start = factories(n);
        let a = published(first)[0];
        let b = published(second)[0];
        let c = published(first)[1];
        let x = start.push(Command::Call(first, 0));
        let y = x.push(Command::Call(second, 0));
        let z = y.push(Command::Call(first, 1));
        let s = source_state(d, start);
        &&& s.functions.len() == n && s.store.len() == 1 && a.entry(s.functions) == b.entry(s.functions)
        &&& a != b && a == c
        &&& comparison(d, n, a, b, false) && comparison(d, n, a, c, true)
        &&& returns(d, x, 1) && returns(d, y, 2) && returns(d, z, 3)
    })
{
    let d = shared_counter();
    let start = factories(n);
    let x = start.push(Command::Call(first, 0));
    let y = x.push(Command::Call(second, 0));
    let z = y.push(Command::Call(first, 1));
    assert(x.drop_last() =~= start && x.last() == Command::Call(first, 0));
    assert(y.drop_last() =~= x && y.last() == Command::Call(second, 0));
    assert(z.drop_last() =~= y && z.last() == Command::Call(first, 1));
    arbitrary_activations(d, n);
    arbitrary_activations(d, first + 1);
    arbitrary_activations(d, second + 1);
    object_identity(d, n, first, second, 0, 0, 0, 0);
    object_identity(d, n, first, first, 0, 0, 0, 0);
    let s = source_state(d, start);
    assert(d.id(first, 0).entry(s.functions) == d.entries(first)[0]);
    assert(d.id(second, 0).entry(s.functions) == d.entries(second)[0]);
    assert(d.entries(first)[0].env =~= d.entries(second)[0].env);
    assert(d.trace(start).counts[0] == 0);
    make_counter(d, x);
    make_counter(d, y);
    make_counter(d, z);
}

pub(super) proof fn acceptance() {
    shared_captures(3, 2, 1);
    same_environment(2, 0, 1);
}

}
