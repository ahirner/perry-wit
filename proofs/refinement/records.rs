use vstd::prelude::*;
use crate::structure::{Shape, Value};

verus! {

#[derive(Clone, Copy)]
pub enum Leaf {
    Bit(bool),
    Rank(usize),
    Number(u64),
    Constant(usize),
    Input(usize),
    // The answer of an operation that never ran.
    Nothing,
}

pub type Data = Value<Leaf>;

// Enumeration observes insertion order, so a property holds its rank and its content.
pub open spec fn property(rank: Leaf, content: Data) -> Data {
    Value::Field(0, Box::new(Value::Atom(rank)),
        Box::new(Value::Field(1, Box::new(content), Box::new(Value::End))))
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

// Fields are sorted by name, so the order of slots is invisible.
impl Row {
    pub open spec fn insert(self, f: Field) -> Option<Row>
        decreases self
    {
        match self {
            Self::End => Some(Self::Cons(f, Box::new(Self::End))),
            Self::Cons(g, tail) => {
                if f.name == g.name { None }
                else if f.name < g.name { Some(Self::Cons(f, Box::new(self))) }
                else {
                    match tail.insert(f) {
                        Some(r) => Some(Self::Cons(g, Box::new(r))),
                        None => None,
                    }
                }
            },
        }
    }

    pub fn put(self, f: Field) -> (row: Option<Row>)
        ensures row == self.insert(f)
        decreases self
    {
        match self {
            Self::End => Some(Self::Cons(f, Box::new(Self::End))),
            Self::Cons(g, tail) => {
                if f.name == g.name { None }
                else if f.name < g.name {
                    Some(Self::Cons(f, Box::new(Self::Cons(g, tail))))
                } else {
                    match tail.put(f) {
                        Some(r) => Some(Self::Cons(g, Box::new(r))),
                        None => None,
                    }
                }
            },
        }
    }

    pub open spec fn infer(self, env: Seq<Shape>) -> Option<Shape>
        decreases self
    {
        match self {
            Self::End => Some(Shape::End),
            Self::Cons(f, r) => match r.infer(env) {
                Some(t) if f.value < env.len() =>
                    Some(Shape::Field(f.name as nat, Box::new(Shape::Field(0, Box::new(Shape::Atom),
                        Box::new(Shape::Field(1, Box::new(env[f.value as int]), Box::new(Shape::End))))),
                        Box::new(t))),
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

    pub proof fn allocation(self, env: Seq<Data>)
        requires self.infer(shapes(env)) is Some
        ensures self.make(env).shape() == self.infer(shapes(env)).unwrap()
        decreases self
    {
        if let Self::Cons(f, r) = self {
            r.allocation(env);
            reveal_with_fuel(Value::shape, 3);
        }
    }
}

pub open spec fn shapes(env: Seq<Data>) -> Seq<Shape> {
    env.map_values(|v: Data| v.shape())
}

}
