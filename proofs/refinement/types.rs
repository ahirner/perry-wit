use crate::data::{Literal, Operator, Scalar};
use crate::records::Row;
use crate::structure::Shape;
use crate::trace::{self, Event, ill_typed, scalar_shape, signature};
use std::collections::HashMap;
use vstd::laws_eq::group_laws_eq;
use vstd::prelude::*;
use vstd::std_specs::hash::{group_hash_axioms, hash_map_wf};

verus! {

broadcast use {group_hash_axioms, group_laws_eq};

const BIT: usize = 0;
const OPAQUE: usize = 1;
const END: usize = 2;

// The name and type of a field and the type of the fields after it.
type Field = (usize, usize, usize);

// Equal types have one index, so types are compared without visiting them.
// The first three entries stand for the types without fields.
struct Types {
    fields: Vec<Field>,
    index: HashMap<Field, usize>,
}

spec fn field(name: usize, content: Shape, rest: Shape) -> Shape {
    Shape::Field(name as nat, Box::new(Shape::Field(0, Box::new(Shape::Atom),
        Box::new(Shape::Field(1, Box::new(content), Box::new(Shape::End))))), Box::new(rest))
}

spec fn shape(fields: Seq<Field>, t: int) -> Shape
    decreases t
{
    if t == BIT { scalar_shape(Scalar::Bit) }
    else if t == OPAQUE { scalar_shape(Scalar::Opaque) }
    else if END < t < fields.len() && fields[t].1 < t && fields[t].2 < t {
        field(fields[t].0, shape(fields, fields[t].1 as int), shape(fields, fields[t].2 as int))
    } else { Shape::End }
}

spec fn shapes(fields: Seq<Field>, env: Seq<usize>) -> Seq<Shape> {
    env.map_values(|t: usize| shape(fields, t as int))
}

spec fn linked(fields: Seq<Field>) -> bool {
    &&& END < fields.len()
    &&& forall|i: int| END < i < fields.len() ==> (#[trigger] fields[i]).1 < i && fields[i].2 < i
}

spec fn known(env: Seq<usize>, fields: Seq<Field>) -> bool {
    forall|i: int| 0 <= i < env.len() ==> #[trigger] env[i] < fields.len()
}

proof fn stable(a: Seq<Field>, b: Seq<Field>, t: int)
    requires linked(a), a.is_prefix_of(b), 0 <= t < a.len()
    ensures shape(a, t) == shape(b, t)
    decreases t
{
    if END < t {
        stable(a, b, a[t].1 as int);
        stable(a, b, a[t].2 as int);
    }
}

proof fn stable_env(a: Seq<Field>, b: Seq<Field>, env: Seq<usize>)
    requires linked(a), a.is_prefix_of(b), known(env, a)
    ensures shapes(a, env) == shapes(b, env)
{
    assert forall|i: int| 0 <= i < env.len() implies
        shape(a, #[trigger] env[i] as int) == shape(b, env[i] as int) by { stable(a, b, env[i] as int); }
}

fn scalar(kind: Scalar) -> (t: usize)
    ensures t <= OPAQUE, forall|fields: Seq<Field>| #[trigger] shape(fields, t as int) == scalar_shape(kind)
{
    match kind { Scalar::Bit => BIT, Scalar::Opaque => OPAQUE }
}

impl Types {
    spec fn valid(self) -> bool {
        &&& linked(self.fields@) && hash_map_wf(&self.index)
        &&& forall|i: int| END < i < self.fields.len() ==>
            self.index@.contains_key(#[trigger] self.fields[i]) && self.index@[self.fields[i]] == i
        &&& forall|f: Field| #[trigger] self.index@.contains_key(f) ==>
            END < self.index@[f] < self.fields.len() && self.fields[self.index@[f] as int] == f
    }

    spec fn extends(self, old: Self) -> bool {
        self.valid() && old.fields@.is_prefix_of(self.fields@)
    }

    spec fn shape(self, t: usize) -> Shape {
        shape(self.fields@, t as int)
    }

    proof fn unique(self, s: usize, t: usize)
        requires
            self.valid(), s < self.fields.len(), t < self.fields.len(),
            self.shape(s) == self.shape(t),
        ensures s == t
        decreases s
    {
        if END < s && END < t {
            self.unique(self.fields[s as int].1, self.fields[t as int].1);
            self.unique(self.fields[s as int].2, self.fields[t as int].2);
        }
    }

    fn new() -> (types: Self)
        ensures types.valid()
    {
        Self { fields: vec![(0, 0, 0), (0, 0, 0), (0, 0, 0)], index: HashMap::new() }
    }

    fn field(&mut self, f: Field) -> (t: usize)
        requires old(self).valid(), f.1 < old(self).fields.len(), f.2 < old(self).fields.len()
        ensures
            final(self).extends(*old(self)), t < final(self).fields.len(),
            final(self).shape(t) == field(f.0, old(self).shape(f.1), old(self).shape(f.2)),
    {
        if let Some(t) = self.index.get(&f) {
            return *t;
        }
        let t = self.fields.len();
        self.fields.push(f);
        self.index.insert(f, t);
        proof {
            stable(old(self).fields@, self.fields@, f.1 as int);
            stable(old(self).fields@, self.fields@, f.2 as int);
        }
        t
    }

    fn member(&self, t: usize, name: usize) -> (out: Option<usize>)
        requires self.valid(), t < self.fields.len()
        ensures
            out matches Some(x) ==> x < self.fields.len(),
            match out { Some(x) => Some(self.shape(x)), None => None }
                == trace::operand_shape(self.shape(t), name as nat),
        decreases t
    {
        reveal_with_fuel(Shape::member, 3);
        if t <= END { return None; }
        let (k, x, rest) = self.fields[t];
        if k == name { Some(x) } else { self.member(rest, name) }
    }

    fn scalars(&self, t: usize) -> (b: bool)
        requires self.valid(), t < self.fields.len()
        ensures b == trace::scalars(self.shape(t))
        decreases t
    {
        reveal_with_fuel(Shape::member, 3);
        if t <= END { return t == END; }
        let (_, x, rest) = self.fields[t];
        proof {
            if self.shape(x) == scalar_shape(Scalar::Bit) { self.unique(x, BIT); }
            if self.shape(x) == scalar_shape(Scalar::Opaque) { self.unique(x, OPAQUE); }
        }
        x <= OPAQUE && self.scalars(rest)
    }

    fn record(&mut self, row: &Row, env: &Vec<usize>) -> (out: Option<usize>)
        requires old(self).valid(), known(env@, old(self).fields@)
        ensures
            final(self).extends(*old(self)),
            match out {
                Some(t) => t < final(self).fields.len()
                    && row.infer(shapes(old(self).fields@, env@)) == Some(final(self).shape(t)),
                None => row.infer(shapes(old(self).fields@, env@)) is None,
            },
        decreases row
    {
        match row {
            Row::End => Some(END),
            Row::Cons(f, rest) => {
                let others = self.record(rest, env)?;
                if f.value >= env.len() { return None; }
                proof { stable_env(old(self).fields@, self.fields@, env@); }
                Some(self.field((f.name, env[f.value], others)))
            },
        }
    }

    fn event(&self, event: &Event, env: &Vec<usize>, arity: usize) -> (out: Option<usize>)
        requires self.valid(), known(env@, self.fields@), !(event is Allocate)
        ensures match out {
            Some(t) => t < self.fields.len()
                && event.infer(shapes(self.fields@, env@), arity) == Some(self.shape(t)),
            None => event.infer(shapes(self.fields@, env@), arity) is None,
        },
    {
        match event {
            Event::Argument(i, kind) if *i < arity => Some(scalar(*kind)),
            Event::Literal(Literal::Bit(_)) => Some(BIT),
            Event::Literal(_) => Some(OPAQUE),
            Event::Project(i, name) if *i < env.len() => self.member(env[*i], *name),
            Event::View(i) if *i < env.len() => Some(env[*i]),
            Event::Join(c, a, b) if *c < env.len() && *a < env.len() && *b < env.len() => {
                let (x, y) = (env[*a], env[*b]);
                proof { if self.shape(x) == self.shape(y) { self.unique(x, y); } }
                if env[*c] == BIT && x == y { Some(x) } else { None }
            },
            Event::Operate(guard, operator, x) if *guard < env.len() && *x < env.len() =>
                if env[*guard] == BIT && self.scalars(env[*x]) {
                    Some(match operator { Operator::Named(_, kind) => scalar(*kind), _ => BIT })
                } else { None },
            _ => None,
        }
    }
}

pub fn typed(code: &Vec<Event>, arity: usize) -> (ok: bool)
    ensures ok == signature(code@, arity) is Some
{
    let mut types = Types::new();
    let mut env: Vec<usize> = Vec::new();
    for i in 0..code.len()
        invariant
            types.valid(), known(env@, types.fields@),
            signature(code@.take(i as int), arity) == Some(shapes(types.fields@, env@)),
    {
        assert(code@.take(i + 1).drop_last() =~= code@.take(i as int));
        let ghost (before, seen) = (types.fields@, env@);
        let inferred = match &code[i] {
            Event::Allocate(row) => types.record(row, &env),
            event => types.event(event, &env, arity),
        };
        let Some(t) = inferred else {
            proof { ill_typed(code@, arity, i + 1); }
            return false;
        };
        env.push(t);
        proof { stable_env(before, types.fields@, seen); }
    }
    assert(code@.take(code.len() as int) =~= code@);
    true
}

}
