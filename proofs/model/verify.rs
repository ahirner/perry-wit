mod structure;
mod schemes;
mod demand;
mod logical;

use logical::{Presence, field};
use structure::{Shape, Term, Value, specialize};
use vstd::prelude::*;

verus! {

spec fn pair(first: nat, x: bool, second: nat, y: bool) -> Value<bool> {
    Value::Field(first, Box::new(Value::Atom(x)),
        Box::new(Value::Field(second, Box::new(Value::Atom(y)), Box::new(Value::End))))
}

proof fn opposite_orders(x: bool, y: bool) {
    let a = pair(4, x, 5, y);
    let b = pair(5, y, 4, x);
    let get = Term::<bool>::Get(4, Box::new(Term::Input));
    reveal_with_fuel(Value::<_>::shape, 3);
    reveal_with_fuel(Value::<_>::lookup, 2);
    reveal_with_fuel(Shape::member, 2);
    schemes::open_row(4, a, Shape::Atom);
    schemes::open_row(4, b, Shape::Atom);
    assert(get.specialize(a.shape()).run(a) == Value::Atom(x));
    assert(get.specialize(b.shape()).run(b) == Value::Atom(x));
    assert(x != y ==> b.slot(a.shape().index(4)) != b.lookup(4));
}

proof fn empty_field<A>(name: nat) {
    let empty = Value::<A>::End;
    let v = Value::Field(name, Box::new(empty), Box::new(empty));
    let required = logical::member(name, logical::literal(empty), true);
    reveal_with_fuel(Value::<_>::shape, 2);
    reveal_with_fuel(logical::row, 2);
    assert(v.lookup(name) == empty.lookup(name));
    assert(field(v, name) == Presence::Present(empty));
    assert(field(empty, name) == Presence::<Value<A>>::Absent);
    assert(required.contains(v) && !required.contains(empty));
}

proof fn payloads(x: bool) {
    let cases = Shape::Field(1, Box::new(Shape::Atom),
        Box::new(Shape::Field(2, Box::new(Shape::End), Box::new(Shape::End))));
    let a = Value::Variant(1, Box::new(Value::Atom(x)), Box::new(cases));
    let b = Value::Variant(2, Box::new(Value::End), Box::new(cases));
    let read = Term::Get(1, Box::new(Term::Input));
    let fallback = Term::Literal(Value::Atom(!x));
    let e = Term::Case(Box::new(Term::Input), 1, Box::new(read), Box::new(fallback));
    reveal_with_fuel(Value::<_>::shape, 2);
    reveal_with_fuel(Shape::member, 2);
    reveal_with_fuel(Term::<_>::typed, 3);
    reveal_with_fuel(Term::<_>::eval, 3);
    specialize(e, a);
    specialize(e, b);
    assert(e.specialize(a.shape()).run(a) == Value::Atom(x));
    assert(e.specialize(b.shape()).run(b) == Value::Atom(!x));
}

}
