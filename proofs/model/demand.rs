use super::structure::*;
use vstd::prelude::*;

verus! {

// A reuse test for the strategy boundary. Addresses refer to shared computations.
// A single demand returns the given computation's outcome, which may diverge.
pub enum Outcome<A> { Value(A), Raise(nat), Diverge }
pub type Heap<A> = Map<nat, Outcome<A>>;

pub open spec fn force<A>(thunks: Heap<A>, cache: Heap<A>, id: nat) -> (Outcome<A>, Heap<A>) {
    if cache.contains_key(id) { (cache[id], cache) }
    else { (thunks[id], cache.insert(id, thunks[id])) }
}

pub open spec fn demand<A>(record: Value<nat>, label: nat, thunks: Heap<A>, cache: Heap<A>)
    -> (Outcome<A>, Heap<A>)
{
    let projection = Term::Get(label, Box::new(Term::Input));
    match projection.specialize(record.shape()).run(record) {
        Value::Atom(id) => force(thunks, cache, id),
        _ => (Outcome::Raise(label), cache),
    }
}

pub proof fn shared<A>(v: Value<nat>, k: nat, id: nat, thunks: Heap<A>)
    requires v.lookup(k) == Value::<nat>::Atom(id), thunks.contains_key(id)
    ensures ({
        let first = demand(v, k, thunks, Map::empty());
        &&& Term::Get(k, Box::new(Term::Input)).eval(v) == Value::<nat>::Atom(id)
        &&& first.0 == thunks[id]
        &&& first.1.dom() =~= set![id]
        &&& first.0 != Outcome::<A>::Diverge ==>
            demand(v, k, thunks, first.1) == first
    })
{
    let e = Term::Get(k, Box::new(Term::Input));
    projection(v, k);
    reveal_with_fuel(Term::<_>::typed, 2);
    reveal_with_fuel(Term::<_>::eval, 2);
    specialize(e, v);
    assert(Map::<nat, Outcome<A>>::empty().insert(id, thunks[id]).dom() =~= set![id]);
}

pub open spec fn strict_pair<A>(a: Outcome<A>, b: Outcome<A>) -> Outcome<A> {
    match a {
        Outcome::Value(_) => match b {
            Outcome::Value(_) => a,
            _ => b,
        },
        _ => a,
    }
}

pub open spec fn pair() -> Value<nat> {
    Value::Field(4, Box::new(Value::Atom(0)),
        Box::new(Value::Field(5, Box::new(Value::Atom(1)), Box::new(Value::End))))
}

pub proof fn unused_field()
    ensures ({
        let v = pair();
        let t = map![0nat => Outcome::Value(42int), 1nat => Outcome::Diverge];
        &&& demand(v, 4, t, Map::empty()).0 == Outcome::Value(42int)
        &&& !demand(v, 4, t, Map::empty()).1.contains_key(1)
        &&& strict_pair(t[0], t[1]) == Outcome::<int>::Diverge
    })
{
    let t = map![0nat => Outcome::Value(42int), 1nat => Outcome::Diverge];
    shared(pair(), 4, 0, t);
}

}
