use super::*;
use crate::logical::{self, Presence, Sequence};
use crate::numbers::{Float, Numeric, integral_exact};

verus! {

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

spec fn object(v: Atom) -> Data {
    Data::Field(7, Box::new(atom(v)), Box::new(Data::End))
}

proof fn presence()
    ensures ({
        let missing = Data::End;
        let present = object(Atom::Undefined);
        let null = object(Atom::Null);
        let undefined = logical::literal(atom(Atom::Undefined));
        let optional = logical::member(7, undefined, false);
        &&& present.shape() == null.shape()
        &&& optional.contains(missing) && optional.contains(present) && !optional.contains(null)
        &&& !logical::member(7, undefined, true).contains(missing)
        &&& logical::field(missing, 7) == Presence::Absent
        &&& logical::field(present, 7) == Presence::Present(atom(Atom::Undefined))
        &&& logical::field(null, 7) == Presence::Present(atom(Atom::Null))
        &&& undefined.contains(get(7).specialize(present.shape()).run(present))
        &&& !undefined.contains(get(7).specialize(null.shape()).run(null))
    })
{
    let t = logical::literal(atom(Atom::Undefined));
    let v = object(Atom::Undefined);
    let u = object(Atom::Null);
    reveal_with_fuel(Value::<_>::shape, 2);
    reveal_with_fuel(logical::row, 2);
    reveal_with_fuel(Term::<_>::typed, 2);
    reveal_with_fuel(Term::<_>::eval, 2);
    logical::read_member(7, t, false, Data::End);
    logical::read_member(7, t, false, v);
    logical::membership(t, get(7), v);
    logical::membership(t, get(7), u);
}

proof fn classes(v: Atom)
    ensures ({
        let flags = logical::atoms(|a: Atom| a is Bool);
        let integers = logical::atoms(|a: Atom| a matches Atom::Num(Numeric::Big(_)));
        let either = logical::join(flags, integers);
        let test = |x: Data| x matches Data::Atom(Atom::Bool(_));
        &&& atom(Atom::Bool(true)).shape() == atom(big(1)).shape()
        &&& either.contains(atom(Atom::Bool(true))) && either.contains(atom(big(1)))
        &&& logical::refine(either, test).contains(atom(v)) == flags.contains(atom(v))
        &&& !logical::tagged(1, either).contains(Data::Variant(2, Box::new(atom(big(1))), Box::new(Shape::Field(2, Box::new(Shape::Atom), Box::new(Shape::End)))))
    })
{
    let flags = logical::atoms(|a: Atom| a is Bool);
    let integers = logical::atoms(|a: Atom| a matches Atom::Num(Numeric::Big(_)));
    logical::exact(flags, integers, ISet::full(), |x: Data| x matches Data::Atom(Atom::Bool(_)), atom(v));
}

spec fn variadic() -> Sequence<Atom> {
    Sequence {
        prefix: seq![logical::literal(atom(Atom::Bool(true)))],
        optional: seq![logical::literal(atom(Atom::Undefined))],
        rest: Some(logical::atoms(|a: Atom| a matches Atom::Num(Numeric::Big(_)))),
        suffix: seq![logical::literal(atom(Atom::Null))],
    }
}

spec fn values(n: nat) -> Seq<Data> {
    Seq::new(n + 2, |i: int|
        if i == 0 { atom(Atom::Bool(true)) }
        else if i == n + 1 { atom(Atom::Null) }
        else if i == 1 { atom(Atom::Undefined) }
        else { atom(big(i)) })
}

proof fn suffix(n: nat)
    ensures ({
        let t = variadic();
        let xs = values(n);
        &&& t.admits(xs)
        &&& !t.admits(xs.drop_last())
        &&& t.meaning().contains(crate::schemes::tuple(xs, 0))
        &&& crate::schemes::tuple(xs, 0).slot(n + 1) == atom(Atom::Null)
    })
{
    let t = variadic();
    let xs = values(n);
    let last = (n + 1) as int;
    assert(t.prefix[0] == logical::literal(atom(Atom::Bool(true))));
    assert(t.optional[0] == logical::literal(atom(Atom::Undefined)));
    assert(t.suffix[0] == logical::literal(atom(Atom::Null)));
    assert forall |i: int| 0 <= i < xs.len() implies #[trigger] t.at(xs.len(), i).contains(xs[i]) by {}
    t.read(xs, last);
    let short = xs.drop_last();
    assert(short[n as int] == xs[n as int]);
    if n > 0 { assert(!t.at(short.len(), n as int).contains(short[n as int])); }
}

spec fn null_argument() -> Header {
    let h = script(seq![block(get(0), Action::Return)], seq![at(0)]).header;
    Header { host: Host { arguments: |_: nat| logical::literal(atom(Atom::Null)), ..h.host }, ..h }
}

proof fn host_boundary()
    ensures ({
        let h = null_argument();
        let granted = Header { host: Host { aliases: set![cell()], ..h.host }, ..h };
        &&& argument(h, 0, atom(Atom::Null)) && !argument(h, 0, atom(big(1)))
        &&& !completion(h, true, Atom::Alias(cell()))
        &&& completion(granted, true, Atom::Alias(cell()))
        &&& !completion(granted, true, Atom::Alias(Cell { identity: 99 }))
        &&& !completion(granted, false, Atom::Function(FunctionId { index: 0 }))
    })
{
    let h = null_argument();
    assert(h.exports[0] == at(0));
    assert(h.signatures.store[0] == shared());
}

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
    reveal_with_fuel(Term::<_>::output, 2);
    assert(byte().admits(ctx.store, v) == (0 <= i < 256));
    assert(ctx.store[1] == restricted());
    if i < 0 || i >= 256 {
        let j = p.header.initial;
        let h = Heap::empty();
        assert(valid_heap(h, ctx.store));
        assert(j.valid(ctx));
        let b = p.code[0];
        let out = b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), 0, ctx.store, Seq::empty());
        assert(out.writes.contains_key(byte()) && out.writes[byte()] == v);
        assert(!links(out, ctx, 1, Seq::empty()));
        assert(!typed_block(p, 0));
    } else {
        assert(p.header.exports[0] == at(0));
        names_become_slots(p.header.initial, Heap::empty());
        assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
            let b = p.code[k];
            if k != 0 { assert(k == 1); }
            assert(b.operand.typed(ctx.code[k].frame()));
            assert forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions|
                j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(h, live) implies
                links(#[trigger] b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), id, live, objects),
                    ctx.at(live), 1, objects) by {
                if k == 0 { assert(b.operand == e); }
            }
        }
    }
}

spec fn alternatives() -> Shape {
    let row = Shape::Field(3, Box::new(Shape::Atom), Box::new(Shape::End));
    Shape::Field(1, Box::new(Shape::Atom),
        Box::new(Shape::Field(2, Box::new(Shape::Named(7, Box::new(row))), Box::new(Shape::End))))
}

spec fn inject(named: bool) -> Term<Atom> {
    if named {
        let row = Term::Field(3, Box::new(literal(big(42))), Box::new(Term::Literal(Data::End)));
        Term::Tag(2, Box::new(Term::Name(7, Box::new(row))), Box::new(alternatives()))
    } else {
        let tag = Term::Tag(1, Box::new(get(1)), Box::new(alternatives()));
        Term::Let(1, Box::new(literal(big(9))), Box::new(tag))
    }
}

spec fn inspect() -> Term<Atom> {
    let field = Term::Get(3, Box::new(get(2)));
    let scalar = Term::Case(Box::new(Term::Input), 1, Box::new(get(1)), Box::new(literal(Atom::Null)));
    Term::Case(Box::new(Term::Input), 2, Box::new(field), Box::new(scalar))
}

proof fn payloads(named: bool)
    ensures ({
        let v = inject(named).specialize(Shape::End).run(Data::End);
        let shape = Shape::Variant(Box::new(alternatives()));
        &&& v.shape() == shape
        &&& inspect().specialize(shape).check(shape) == Some(Shape::Atom)
        &&& inspect().specialize(shape).run(v) == atom(big(if named { 42 } else { 9 }))
    })
{
    let e = inject(named);
    let shape = Shape::Variant(Box::new(alternatives()));
    reveal_with_fuel(Term::<_>::typed, 4);
    reveal_with_fuel(Term::<_>::output, 3);
    reveal_with_fuel(Term::<_>::eval, 4);
    reveal_with_fuel(Shape::member, 2);
    reveal_with_fuel(Value::<_>::lookup, 2);
    specialize(e, Data::End);
    check_specialization(inspect(), shape);
    specialize(inspect(), e.eval(Data::End));
}

spec fn single(operand: Term<Atom>, action: Action) -> Source {
    script(seq![block(operand, action)], Seq::empty())
}

proof fn malformed_blocks()
    ensures
        !typed(single(Term::Literal(Data::End), Action::Store(0, Dest::Local(0)))),
        !typed(single(Term::Literal(Data::End), Action::Store(0, Dest::Local(99999)))),
        !typed(single(literal(Atom::Null), Action::Compute(0, Arithmetic::Add, Dest::Local(1), None))),
        !typed(single(literal(Atom::Null), Action::Throw(Some(at(1)))))
{
    let end = Term::Literal(Data::End);
    let n = literal(Atom::Null);
    assert(!typed_block(single(end, Action::Store(0, Dest::Local(0))), 0));
    assert(!typed_block(single(end, Action::Store(0, Dest::Local(99999))), 0));
    assert(!typed_block(single(n, Action::Compute(0, Arithmetic::Add, Dest::Local(1), None)), 0));
    assert(!typed_block(single(n, Action::Throw(Some(at(1)))), 0));
}

pub(super) proof fn acceptance() {
    opposite_orders(true, false);
    presence();
    classes(big(1));
    suffix(2);
    payloads(true);
    payloads(false);
    host_boundary();
    static_rejection(255);
    static_rejection(256);
    malformed_blocks();
}

}
