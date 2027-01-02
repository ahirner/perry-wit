use crate::records::{Data, Leaf, Row, shapes};
use crate::structure::{Shape, Value, projection};
use vstd::prelude::*;

verus! {

// A node names earlier results by ordinal. Both arms are terms. Only the
// selected value reaches a join in this pure, total fragment.
pub enum Event {
    Argument(usize),
    Literal(bool),
    Allocate(Row),
    Project(usize, usize),
    View(usize),
    Join(usize, usize, usize),
}

impl Event {
    pub open spec fn infer(self, env: Seq<Shape>, arity: usize) -> Option<Shape> {
        match self {
            Self::Argument(i) => if i < arity { Some(Shape::Atom) } else { None },
            Self::Literal(_) => Some(Shape::Atom),
            Self::Allocate(r) => r.infer(env),
            Self::Project(i, k) => if i < env.len() {
                match env[i as int].member(k as nat) {
                    Some(property) => property.member(1),
                    None => None,
                }
            } else { None },
            Self::View(i) => if i < env.len() { Some(env[i as int]) } else { None },
            Self::Join(c, a, b) => if c < env.len() && a < env.len() && b < env.len()
                && env[c as int] == Shape::Atom && env[a as int] == env[b as int] {
                Some(env[a as int])
            } else { None },
        }
    }

    pub open spec fn eval(self, env: Seq<Data>, input: Seq<bool>) -> Data {
        match self {
            Self::Argument(i) => Value::Atom(Leaf::Bit(input[i as int])),
            Self::Literal(b) => Value::Atom(Leaf::Bit(b)),
            Self::Allocate(r) => r.make(env),
            Self::Project(i, k) => env[i as int].lookup(k as nat).lookup(1),
            Self::View(i) => env[i as int],
            Self::Join(c, a, b) => if env[c as int] == Value::Atom(Leaf::Bit(true)) {
                env[a as int]
            } else { env[b as int] },
        }
    }

    proof fn preserve(self, env: Seq<Data>, input: Seq<bool>, arity: usize)
        requires self.infer(shapes(env), arity) is Some
        ensures
            self.eval(env, input).shape() == self.infer(shapes(env), arity).unwrap(),
    {
        match self {
            Self::Allocate(r) => r.allocation(env),
            Self::Project(i, k) => {
                projection(env[i as int], k as nat);
                projection(env[i as int].lookup(k as nat), 1);
            },
            _ => (),
        }
    }
}

pub open spec fn signature(code: Seq<Event>, arity: usize) -> Option<Seq<Shape>>
    decreases code.len()
{
    if code.len() == 0 { Some(Seq::empty()) }
    else {
        match signature(code.drop_last(), arity) {
            Some(env) => match code.last().infer(env, arity) {
                Some(t) => Some(env.push(t)),
                None => None,
            },
            None => None,
        }
    }
}

pub proof fn ill_typed(code: Seq<Event>, arity: usize, n: int)
    requires 0 <= n <= code.len(), signature(code.take(n), arity) is None
    ensures signature(code, arity) is None
    decreases code.len() - n
{
    if n < code.len() {
        assert(code.drop_last().take(n) =~= code.take(n));
        ill_typed(code.drop_last(), arity, n);
    } else {
        assert(code.take(n) =~= code);
    }
}

pub open spec fn evaluate(code: Seq<Event>, input: Seq<bool>) -> Seq<Data>
    decreases code.len()
{
    if code.len() == 0 { Seq::empty() }
    else {
        let env = evaluate(code.drop_last(), input);
        env.push(code.last().eval(env, input))
    }
}

pub proof fn preservation(code: Seq<Event>, input: Seq<bool>, arity: usize)
    requires signature(code, arity) is Some
    ensures
        signature(code, arity) == Some(shapes(evaluate(code, input))),
        evaluate(code, input).len() == code.len(),
    decreases code.len()
{
    if code.len() == 0 { assert(shapes(Seq::empty()) =~= Seq::empty()); }
    else {
        preservation(code.drop_last(), input, arity);
        let env = evaluate(code.drop_last(), input);
        code.last().preserve(env, input, arity);
    }
}

}
