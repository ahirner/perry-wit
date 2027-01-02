use vstd::prelude::*;
use crate::structure::{Shape, Value};

verus! {

pub enum Ty {
    Bit,
    End,
    Field(usize, Box<Ty>, Box<Ty>),
}

impl Ty {
    pub open spec fn shape(self) -> Shape
        decreases self
    {
        match self {
            Self::Bit => Shape::Atom,
            Self::End => Shape::End,
            Self::Field(k, t, rest) =>
                Shape::Field(k as nat, Box::new(t.shape()), Box::new(rest.shape())),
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

    pub proof fn lookup(self, name: usize)
        ensures self.shape().member(name as nat) == match self.find(name) { Some(t) => Some(t.shape()), None => None }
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

    pub open spec fn make(self, env: Seq<Value<bool>>) -> Value<bool>
        decreases self
    {
        match self {
            Self::End => Value::End,
            Self::Cons(f, r) => Value::Field(f.name as nat, Box::new(env[f.value as int]),
                                             Box::new(r.make(env))),
        }
    }

    pub proof fn allocation(self, env: Seq<Value<bool>>, types: Seq<Ty>)
        requires
            typed(env, types),
            self.infer(types) is Some,
        ensures self.make(env).shape() == self.infer(types).unwrap().shape()
        decreases self
    {
        if let Self::Cons(f, r) = self {
            r.allocation(env, types);
            assert(env[f.value as int].shape() == types[f.value as int].shape());
        }
    }
}

pub open spec fn typed(env: Seq<Value<bool>>, types: Seq<Ty>) -> bool {
    env.len() == types.len() &&
    forall|i: int| 0 <= i < env.len() ==> #[trigger] env[i].shape() == types[i].shape()
}

}
