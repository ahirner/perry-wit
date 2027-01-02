use vstd::prelude::*;
use crate::structure::{Shape, Value, projection};

verus! {

#[derive(Clone, Copy)]
pub enum Leaf {
    Bit(bool),
    Rank(usize),
}

pub type Data = Value<Leaf>;

// Enumeration observes insertion order, so a property holds its rank and its content.
pub open spec fn property(rank: Leaf, content: Data) -> Data {
    Value::Field(0, Box::new(Value::Atom(rank)),
        Box::new(Value::Field(1, Box::new(content), Box::new(Value::End))))
}

pub broadcast proof fn property_content(rank: Leaf, content: Data)
    ensures #[trigger] property(rank, content).lookup(1) == content
{
    reveal_with_fuel(Value::lookup, 2);
}

pub open spec fn read(record: Data, name: nat) -> Data {
    record.lookup(name).lookup(1)
}

pub open spec fn load(record: Data, slot: nat) -> Data {
    record.slot(slot).slot(1)
}

pub enum Ty {
    Bit,
    End,
    Field(usize, Box<Ty>, Box<Ty>),
}

impl Ty {
    pub open spec fn property(content: Shape) -> Shape {
        Shape::Field(0, Box::new(Shape::Atom),
            Box::new(Shape::Field(1, Box::new(content), Box::new(Shape::End))))
    }

    pub open spec fn shape(self) -> Shape
        decreases self
    {
        match self {
            Self::Bit => Shape::Atom,
            Self::End => Shape::End,
            Self::Field(k, t, rest) =>
                Shape::Field(k as nat, Box::new(Self::property(t.shape())), Box::new(rest.shape())),
        }
    }

    pub fn same(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other)
        decreases self
    {
        match (self, other) {
            (Self::Bit, Self::Bit) | (Self::End, Self::End) => true,
            (Self::Field(k, t, r), Self::Field(l, u, s)) =>
                *k == *l && t.same(u) && r.same(s),
            _ => false,
        }
    }

    pub fn copy(&self) -> (t: Self)
        ensures t == *self
        decreases self
    {
        match self {
            Self::Bit => Self::Bit,
            Self::End => Self::End,
            Self::Field(k, t, r) => Self::Field(*k, Box::new(t.copy()), Box::new(r.copy())),
        }
    }

    pub open spec fn find(self, name: usize) -> Option<Ty>
        decreases self
    {
        match self {
            Self::Field(k, t, r) => if k == name { Some(*t) } else { r.find(name) },
            _ => None,
        }
    }

    pub fn member(&self, name: usize) -> (result: Option<Ty>)
        ensures result == self.find(name)
        decreases self
    {
        match self {
            Self::Field(k, t, r) => if *k == name { Some(t.copy()) } else { r.member(name) },
            _ => None,
        }
    }

    pub proof fn content(self, property: Data)
        requires property.shape() == Self::property(self.shape())
        ensures
            property.lookup(1) == property.slot(1),
            property.lookup(1).shape() == self.shape(),
    {
        reveal_with_fuel(Shape::index, 2);
        reveal_with_fuel(Shape::member, 2);
        projection(property, 1);
    }

    pub proof fn lookup(self, name: usize)
        ensures self.shape().member(name as nat) == match self.find(name) { Some(t) => Some(Self::property(t.shape())), None => None }
        decreases self
    {
        match self {
            Self::Field(k, _, r) if k != name => r.lookup(name),
            _ => (),
        }
    }
}

#[derive(Clone, Copy)]
pub struct Field {
    pub name: usize,
    pub value: usize,
    pub rank: usize,
}

pub enum Row {
    End,
    Cons(Field, Box<Row>),
}

impl Row {
    pub fn same(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other)
        decreases self
    {
        match (self, other) {
            (Self::End, Self::End) => true,
            (Self::Cons(a, r), Self::Cons(b, s)) => a.name == b.name && a.value == b.value
                && a.rank == b.rank && r.same(s),
            _ => false,
        }
    }

    pub open spec fn infer(self, env: Seq<Ty>) -> Option<Ty>
        decreases self
    {
        match self {
            Self::End => Some(Ty::End),
            Self::Cons(f, r) => match r.infer(env) {
                Some(t) if f.value < env.len() =>
                    Some(Ty::Field(f.name, Box::new(env[f.value as int]), Box::new(t))),
                _ => None,
            },
        }
    }

    pub fn check(&self, env: &Vec<Ty>) -> (ty: Option<Ty>)
        ensures ty == self.infer(env@)
        decreases self
    {
        match self {
            Self::End => Some(Ty::End),
            Self::Cons(f, r) => match r.check(env) {
                Some(t) if f.value < env.len() =>
                    Some(Ty::Field(f.name, Box::new(env[f.value].copy()), Box::new(t))),
                _ => None,
            },
        }
    }

    pub open spec fn make(self, env: Seq<Data>) -> Data
        decreases self
    {
        match self {
            Self::End => Value::End,
            Self::Cons(f, r) => Value::Field(f.name as nat,
                Box::new(property(Leaf::Rank(f.rank), env[f.value as int])), Box::new(r.make(env))),
        }
    }

    pub proof fn allocation(self, env: Seq<Data>, types: Seq<Ty>)
        requires
            typed(env, types),
            self.infer(types) is Some,
        ensures self.make(env).shape() == self.infer(types).unwrap().shape()
        decreases self
    {
        if let Self::Cons(f, r) = self {
            r.allocation(env, types);
            assert(env[f.value as int].shape() == types[f.value as int].shape());
            reveal_with_fuel(Value::shape, 3);
        }
    }
}

pub open spec fn typed(env: Seq<Data>, types: Seq<Ty>) -> bool {
    env.len() == types.len() &&
    forall|i: int| 0 <= i < env.len() ==> #[trigger] env[i].shape() == types[i].shape()
}

}
