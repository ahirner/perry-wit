use crate::structure::{Term, Value, specialize};
use crate::schemes::{position, tuple, open_row};
use vstd::prelude::*;

verus! {

pub type Logical<A> = ISet<Value<A>>;

pub open spec fn atoms<A>(accept: spec_fn(A) -> bool) -> Logical<A> {
    ISet::new(|v: Value<A>| v matches Value::Atom(a) && accept(a))
}

pub open spec fn literal<A>(v: Value<A>) -> Logical<A> { ISet::empty().insert(v) }

pub open spec fn tagged<A>(tag: nat, payload: Logical<A>) -> Logical<A> {
    ISet::new(|v: Value<A>| v matches Value::Variant(k, x, _) && k == tag && payload.contains(*x))
}

pub open spec fn join<A>(a: Logical<A>, b: Logical<A>) -> Logical<A> { a.union(b) }

pub open spec fn refine<A>(a: Logical<A>, p: spec_fn(Value<A>) -> bool) -> Logical<A> {
    a.intersect(ISet::new(p))
}

pub proof fn exact<A>(a: Logical<A>, b: Logical<A>, upper: Logical<A>,
    p: spec_fn(Value<A>) -> bool, v: Value<A>)
    ensures
        join(a, b).contains(v) <==> a.contains(v) || b.contains(v),
        join(a, b).subset_of(upper) <==> a.subset_of(upper) && b.subset_of(upper),
        refine(a, p).contains(v) <==> a.contains(v) && p(v)
{}

pub proof fn membership<A>(t: Logical<A>, e: Term<A>, v: Value<A>)
    requires e.typed(v.shape())
    ensures t.contains(e.eval(v)) <==> t.contains(e.specialize(v.shape()).run(v))
{
    specialize(e, v);
}

pub enum Presence<V> { Absent, Present(V) }

pub open spec fn field<A>(v: Value<A>, name: nat) -> Presence<Value<A>> {
    if v.shape().member(name) is Some { Presence::Present(v.lookup(name)) }
    else { Presence::Absent }
}

pub open spec fn row<A>(v: Value<A>) -> bool
    decreases v
{
    match v {
        Value::End => true,
        Value::Field(_, _, rest) | Value::Named(_, rest) => row(*rest),
        _ => false,
    }
}

// Intersections of field constraints describe open records.
pub open spec fn member<A>(name: nat, payload: Logical<A>, required: bool) -> Logical<A> {
    ISet::new(|v: Value<A>| row(v) && match field(v, name) {
        Presence::Absent => !required,
        Presence::Present(x) => payload.contains(x),
    })
}

pub proof fn read_member<A>(name: nat, payload: Logical<A>, required: bool, v: Value<A>)
    requires member(name, payload, required).contains(v)
    ensures
        field(v, name) is Absent ==> !required,
        v.shape().member(name) is Some ==> payload.contains(v.slot(v.shape().index(name)))
{
    crate::structure::projection(v, name);
}

#[verifier::reject_recursive_types(A)]
pub struct Sequence<A> {
    pub prefix: Seq<Logical<A>>,
    pub optional: Seq<Logical<A>>,
    pub rest: Option<Logical<A>>,
    pub suffix: Seq<Logical<A>>,
}

impl<A> Sequence<A> {
    pub open spec fn at(self, n: nat, i: int) -> Logical<A> {
        let start = self.prefix.len() as int;
        let end = n as int - self.suffix.len();
        if i < start { self.prefix[i] }
        else if i >= end { self.suffix[i - end] }
        else if i < start + self.optional.len() { self.optional[i - start] }
        else { self.rest.unwrap_or(ISet::empty()) }
    }

    pub open spec fn admits(self, xs: Seq<Value<A>>) -> bool {
        let min = self.prefix.len() + self.suffix.len();
        &&& min <= xs.len()
        &&& self.rest is Some || xs.len() <= min + self.optional.len()
        &&& forall |i: int| 0 <= i < xs.len() ==> #[trigger] self.at(xs.len(), i).contains(xs[i])
    }

    pub open spec fn meaning(self) -> Logical<A> {
        ISet::new(|v: Value<A>| exists |xs: Seq<Value<A>>| #[trigger] self.admits(xs) && tuple(xs, 0) == v)
    }

    pub proof fn read(self, xs: Seq<Value<A>>, i: int)
        requires self.admits(xs), 0 <= i < xs.len()
        ensures
            self.meaning().contains(tuple(xs, 0)),
            self.at(xs.len(), i).contains(tuple(xs, 0).slot(i as nat)),
            i >= xs.len() - self.suffix.len() ==>
                self.suffix[i - (xs.len() - self.suffix.len())].contains(tuple(xs, 0).slot(i as nat))
    {
        position(xs, 0, i);
        let v = tuple(xs, 0);
        crate::structure::projection(v, i as nat);
        open_row(i as nat, v, xs[i].shape());
        assert(self.at(xs.len(), i).contains(xs[i]));
        assert(exists |ys: Seq<Value<A>>| #[trigger] self.admits(ys) && tuple(ys, 0) == v);
    }
}

}
