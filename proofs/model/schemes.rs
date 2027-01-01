use crate::structure::*;
use vstd::prelude::*;

verus! {

// Parameters range over logical shapes. Each use supplies its own substitution.
pub enum Pattern {
    Concrete(Shape),
    Parameter(nat),
    Field(nat, Box<Pattern>, Box<Pattern>),
    Named(nat, Box<Pattern>),
}

impl Pattern {
    pub open spec fn bound(self, arity: nat) -> bool
        decreases self
    {
        match self {
            Self::Concrete(_) => true,
            Self::Parameter(i) => i < arity,
            Self::Field(_, x, xs) => x.bound(arity) && xs.bound(arity),
            Self::Named(_, x) => x.bound(arity),
        }
    }

    pub open spec fn apply(self, args: Seq<Shape>) -> Shape
        decreases self
    {
        match self {
            Self::Concrete(t) => t,
            Self::Parameter(i) => args[i as int],
            Self::Field(k, x, xs) => Shape::Field(k, Box::new(x.apply(args)), Box::new(xs.apply(args))),
            Self::Named(n, x) => Shape::Named(n, Box::new(x.apply(args))),
        }
    }
}

pub struct Member { pub label: nat, pub ty: Pattern }
#[verifier::reject_recursive_types(A)]
pub struct Scheme<A> {
    pub arity: nat,
    pub input: Pattern,
    pub requires_fields: Seq<Member>,
    pub result: Pattern,
    pub body: Term<A>,
}

impl<A> Scheme<A> {
    pub open spec fn applicable(self, args: Seq<Shape>) -> bool {
        &&& args.len() == self.arity
        &&& self.input.bound(self.arity)
        &&& self.result.bound(self.arity)
        &&& forall |i: int| 0 <= i < self.requires_fields.len() ==> {
            let req = #[trigger] self.requires_fields[i];
            req.ty.bound(self.arity)
                && self.input.apply(args).member(req.label) == Some(req.ty.apply(args))
        }
    }

    pub open spec fn typed(self) -> bool {
        &&& exists |args: Seq<Shape>| #[trigger] self.applicable(args)
        &&& forall |args: Seq<Shape>| #[trigger] self.applicable(args) ==> {
            let t = self.input.apply(args);
            self.body.typed(t) && self.body.output(t) == self.result.apply(args)
        }
    }

    pub proof fn instantiate(self, args: Seq<Shape>, v: Value<A>)
        requires self.typed(), self.applicable(args), v.shape() == self.input.apply(args)
        ensures
            self.body.specialize(v.shape()).check(v.shape()) == Some(self.result.apply(args)),
            self.body.specialize(v.shape()).run(v) == self.body.eval(v),
            self.body.eval(v).shape() == self.result.apply(args)
    {
        check_specialization(self.body, v.shape());
        specialize(self.body, v);
    }
}

pub open spec fn reader<A>(label: nat) -> Scheme<A> {
    Scheme {
        arity: 2,
        input: Pattern::Parameter(0),
        requires_fields: seq![Member { label, ty: Pattern::Parameter(1) }],
        result: Pattern::Parameter(1),
        body: Term::Get(label, Box::new(Term::Input)),
    }
}

pub proof fn open_row<A>(label: nat, v: Value<A>, result: Shape)
    requires v.shape().member(label) == Some(result)
    ensures
        reader::<A>(label).typed(),
        reader::<A>(label).body.specialize(v.shape()).run(v) == v.lookup(label),
        v.lookup(label).shape() == result
{
    let f = reader::<A>(label);
    let args = seq![v.shape(), result];
    assert(f.requires_fields[0] == (Member { label, ty: Pattern::Parameter(1) }));
    assert(args[0] == v.shape() && args[1] == result);
    assert(f.applicable(args));
    assert forall |a: Seq<Shape>| #[trigger] f.applicable(a) implies
        f.body.typed(f.input.apply(a)) && f.body.output(f.input.apply(a)) == f.result.apply(a) by {
        reveal_with_fuel(Term::<_>::typed, 2);
        reveal_with_fuel(Term::<_>::output, 2);
        assert(a[0].member(label) == Some(a[1]));
    }
    f.instantiate(args, v);
    reveal_with_fuel(Term::<_>::eval, 2);
}

// The index is the next actual argument position, independent of any declared upper bound.
pub open spec fn tuple<A>(xs: Seq<Value<A>>, first: nat) -> Value<A>
    decreases xs.len()
{
    if xs.len() == 0 { Value::End }
    else { Value::Field(first, Box::new(xs[0]), Box::new(tuple(xs.skip(1), first + 1))) }
}

pub proof fn position<A>(xs: Seq<Value<A>>, first: nat, i: int)
    requires 0 <= i < xs.len()
    ensures
        tuple(xs, first).lookup((first + i) as nat) == xs[i],
        tuple(xs, first).shape().member((first + i) as nat) == Some(xs[i].shape()),
        tuple(xs, first).shape().index((first + i) as nat) == i
    decreases xs.len()
{
    if i > 0 {
        position(xs.skip(1), first + 1, i - 1);
        assert(xs.skip(1)[i - 1] == xs[i]);
    }
}

pub proof fn after_spread<A>(xs: Seq<Value<A>>, rest: Seq<Value<A>>, i: int)
    requires 0 <= i < rest.len()
    ensures
        tuple(xs + rest, 0).slot((xs.len() + i) as nat) == rest[i],
        reader::<A>((xs.len() + i) as nat).body.specialize(tuple(xs + rest, 0).shape())
            .run(tuple(xs + rest, 0)) == rest[i]
{
    let k = xs.len() + i;
    let v = tuple(xs + rest, 0);
    position(xs + rest, 0, k);
    projection(v, k as nat);
    open_row(k as nat, v, rest[i].shape());
    assert((xs + rest)[k] == rest[i]);
}

}
