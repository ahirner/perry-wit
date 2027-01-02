use crate::data::{Literal, Operator, Scalar};
use crate::known;
use crate::records::{Data, Leaf, Row, shapes};
use crate::structure::{Shape, Value, projection};
use vstd::prelude::*;

verus! {

// An argument or an answer. Its static kind selects the part a program reads.
// An opaque value is a token, so a program learns about it only by operations.
pub struct Unknown {
    pub bit: bool,
    pub token: Option<usize>,
}

impl Unknown {
    pub open spec fn value(self) -> Leaf {
        match self.token { Some(t) => Leaf::Input(t), None => Leaf::Nothing }
    }
}

pub type Inputs = spec_fn(int) -> Unknown;

pub struct Call {
    pub operator: Operator,
    pub operand: Data,
}

// An operation may depend on every earlier operation. Operations are opaque,
// so a program is correct only if it is correct in every world.
pub type World = spec_fn(Seq<Call>) -> Unknown;

pub open spec fn scalar(kind: Scalar, x: Unknown) -> Data {
    match kind {
        Scalar::Bit => Value::Atom(Leaf::Bit(x.bit)),
        Scalar::Opaque => Value::Named(0, Box::new(Value::Atom(x.value()))),
    }
}

pub open spec fn scalar_shape(kind: Scalar) -> Shape {
    match kind {
        Scalar::Bit => Shape::Atom,
        Scalar::Opaque => Shape::Named(0, Box::new(Shape::Atom)),
    }
}

pub open spec fn literal(x: Literal) -> Data {
    match x {
        Literal::Bit(b) => Value::Atom(Leaf::Bit(b)),
        Literal::Number(bits) => Value::Named(0, Box::new(Value::Atom(Leaf::Number(bits)))),
        Literal::Named(n) => Value::Named(0, Box::new(Value::Atom(Leaf::Constant(n)))),
    }
}

pub open spec fn literal_kind(x: Literal) -> Scalar {
    if x is Bit { Scalar::Bit } else { Scalar::Opaque }
}

pub open spec fn kind(operator: Operator) -> Scalar {
    match operator { Operator::Named(_, kind) => kind, _ => Scalar::Bit }
}

pub open spec fn silent() -> Unknown {
    Unknown { bit: false, token: None }
}

pub open spec fn operand_shape(operand: Shape, i: nat) -> Option<Shape> {
    match operand.member(i) { Some(property) => property.member(1), None => None }
}

// Operations receive no record, so none of them can change one.
pub open spec fn scalars(operand: Shape) -> bool
    decreases operand
{
    match operand {
        Shape::End => true,
        Shape::Field(_, property, rest) => scalars(*rest) && (
            property.member(1) == Some(scalar_shape(Scalar::Bit))
            || property.member(1) == Some(scalar_shape(Scalar::Opaque))
        ),
        _ => false,
    }
}

pub open spec fn operand(x: Data, i: nat) -> Leaf {
    match x.lookup(i).lookup(1) {
        Value::Atom(leaf) => leaf,
        Value::Named(_, value) => match *value { Value::Atom(leaf) => leaf, _ => Leaf::Nothing },
        _ => Leaf::Nothing,
    }
}

// The answer of an operation that depends on no world.
pub open spec fn decision(operator: Operator, x: Data) -> Option<bool> {
    match operator {
        Operator::Compare(relation) => known::compare(relation, operand(x, 0), operand(x, 1)),
        Operator::Truthy => known::truth(operand(x, 0)),
        Operator::Named(_, _) => None,
    }
}

// A node names earlier results by ordinal. Both arms of a join are evaluated,
// and the guard of an operation tells whether control reaches it.
pub enum Event {
    Argument(usize, Scalar),
    Literal(Literal),
    Allocate(Row),
    Project(usize, usize),
    View(usize),
    Join(usize, usize, usize),
    Operate(usize, Operator, usize),
}

pub struct Run {
    pub env: Seq<Data>,
    pub calls: Seq<Call>,
}

impl Run {
    pub open spec fn perform(self, guard: usize, operator: Operator, operand: usize, world: World)
        -> Run
    {
        let x = self.env[operand as int];
        if let Some(b) = decision(operator, x) {
            Run { env: self.env.push(Value::Atom(Leaf::Bit(b))), ..self }
        } else if self.env[guard as int] == Value::Atom(Leaf::Bit(true)) {
            let calls = self.calls.push(Call { operator, operand: x });
            Run { env: self.env.push(scalar(kind(operator), world(calls))), calls }
        } else {
            Run { env: self.env.push(scalar(kind(operator), silent())), ..self }
        }
    }
}

impl Event {
    pub open spec fn infer(self, env: Seq<Shape>, arity: usize) -> Option<Shape> {
        match self {
            Self::Argument(i, kind) => if i < arity { Some(scalar_shape(kind)) } else { None },
            Self::Literal(x) => Some(scalar_shape(literal_kind(x))),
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
            Self::Operate(guard, operator, x) => if guard < env.len() && x < env.len()
                && env[guard as int] == Shape::Atom && scalars(env[x as int]) {
                Some(scalar_shape(kind(operator)))
            } else { None },
        }
    }

    pub open spec fn eval(self, env: Seq<Data>, inputs: Inputs) -> Data {
        match self {
            Self::Argument(i, kind) => scalar(kind, inputs(i as int)),
            Self::Literal(x) => literal(x),
            Self::Allocate(r) => r.make(env),
            Self::Project(i, k) => env[i as int].lookup(k as nat).lookup(1),
            Self::View(i) => env[i as int],
            Self::Join(c, a, b) => if env[c as int] == Value::Atom(Leaf::Bit(true)) {
                env[a as int]
            } else { env[b as int] },
            Self::Operate(_, _, _) => Value::End,
        }
    }

    pub open spec fn step(self, run: Run, inputs: Inputs, world: World) -> Run {
        match self {
            Self::Operate(guard, operator, operand) => run.perform(guard, operator, operand, world),
            _ => Run { env: run.env.push(self.eval(run.env, inputs)), ..run },
        }
    }

    proof fn preserve(self, run: Run, inputs: Inputs, world: World, arity: usize)
        requires self.infer(shapes(run.env), arity) is Some
        ensures
            shapes(self.step(run, inputs, world).env)
                == shapes(run.env).push(self.infer(shapes(run.env), arity).unwrap()),
    {
        reveal_with_fuel(Value::shape, 2);
        match self {
            Self::Allocate(r) => r.allocation(run.env),
            Self::Project(i, k) => {
                projection(run.env[i as int], k as nat);
                projection(run.env[i as int].lookup(k as nat), 1);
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

pub open spec fn evaluate(code: Seq<Event>, inputs: Inputs, world: World) -> Run
    decreases code.len()
{
    if code.len() == 0 { Run { env: Seq::empty(), calls: Seq::empty() } }
    else { code.last().step(evaluate(code.drop_last(), inputs, world), inputs, world) }
}

pub proof fn preservation(code: Seq<Event>, inputs: Inputs, world: World, arity: usize)
    requires signature(code, arity) is Some
    ensures
        signature(code, arity) == Some(shapes(evaluate(code, inputs, world).env)),
        evaluate(code, inputs, world).env.len() == code.len(),
    decreases code.len()
{
    if code.len() == 0 { assert(shapes(Seq::empty()) =~= Seq::empty()); }
    else {
        preservation(code.drop_last(), inputs, world, arity);
        code.last().preserve(evaluate(code.drop_last(), inputs, world), inputs, world, arity);
    }
}

}
