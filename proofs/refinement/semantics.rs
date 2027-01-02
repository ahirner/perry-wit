use crate::data::{Kind, Leaf, Operator, Relation};
use crate::structure::Value;
use vstd::prelude::*;

verus! {

// A program value is an atom or a function, which is `Named(code, { identity, environment })`.
// Operands and environments are rows of program values.
pub type Data = Value<Leaf>;

pub struct Call {
    pub operator: Operator,
    pub operand: Data,
}

pub type History = Seq<Call>;

// An answer can depend on all earlier public operations and the accessible
// state on entry. Confined slots never enter the query history.
pub struct World {
    pub answer: spec_fn(History) -> Data,
    // Whether a text has characters or a BigInt differs from zero.
    pub filled: spec_fn(Leaf) -> bool,
}

pub struct Context {
    pub inputs: spec_fn(int) -> Data,
    pub world: World,
}

pub struct Store {
    pub values: Seq<Data>,
    pub history: History,
}

impl Store {
    pub open spec fn push(self, x: Data) -> Self {
        Self { values: self.values.push(x), ..self }
    }

    pub open spec fn set(self, i: int, x: Data) -> Self {
        Self { values: self.values.update(i, x), ..self }
    }

    pub open spec fn pop(self) -> Self {
        Self { values: self.values.drop_last(), ..self }
    }
}

pub open spec fn bit(b: bool) -> Data {
    Value::Atom(Leaf::Bit(b))
}

pub open spec fn field(name: usize, x: Data, rest: Data) -> Data {
    Value::Field(name as nat, Box::new(x), Box::new(rest))
}

pub open spec fn pair(a: Data, b: Data) -> Data {
    field(0, a, field(1, b, Value::End))
}

pub open spec fn function(code: usize, identity: Data, environment: Data) -> Data {
    Value::Named(code as nat, Box::new(field(0, identity, field(1, environment, Value::End))))
}

// A function that captures nothing.
pub open spec fn bare(code: usize, identity: Leaf) -> Data {
    function(code, Value::Atom(identity), Value::End)
}

pub open spec fn environment(f: Data) -> Data {
    match f { Value::Named(_, parts) => parts.lookup(1), _ => Value::End }
}

pub open spec fn leaf_kind(leaf: Leaf) -> Option<Kind> {
    match leaf {
        Leaf::Uninitialized => Some(Kind::Uninitialized),
        Leaf::Undefined => Some(Kind::Undefined),
        Leaf::Null => Some(Kind::Null),
        Leaf::Bit(_) => Some(Kind::Boolean),
        Leaf::Number(_) => Some(Kind::Number),
        Leaf::Text(_) => Some(Kind::Text),
        Leaf::BigInt(_) => Some(Kind::BigInt),
        Leaf::Record(layout, _) => Some(Kind::Record(layout)),
        Leaf::Object(_) | Leaf::Function(_) | Leaf::Anonymous => None,
    }
}

pub open spec fn fits(kind: Option<Kind>, x: Data) -> bool {
    match (kind, x) {
        (None, _) => true,
        (Some(Kind::AnyRecord), Value::Atom(leaf)) => leaf is Record,
        (Some(Kind::Function(code)), Value::Named(n, _)) => n == code,
        (Some(Kind::Bare(code, identity)), _) => x == bare(code, identity),
        (_, Value::Atom(leaf)) => leaf_kind(leaf) == kind,
        _ => false,
    }
}

pub fn callable(kind: Option<Kind>) -> (may: bool)
    ensures !may ==> forall|x: Data| #[trigger] fits(kind, x) ==> !(x is Named)
{
    matches!(kind, None | Some(Kind::Function(_) | Kind::Bare(_, _)))
}

// Whether values of two kinds always differ.
pub fn apart(a: Option<Kind>, b: Option<Kind>) -> (apart: bool)
    ensures apart ==> forall|x: Data, y: Data| #[trigger] fits(a, x) && #[trigger] fits(b, y)
        ==> !strictly_equal(x, y)
{
    match (a, b) {
        (None, _) | (_, None) | (Some(Kind::AnyRecord), Some(Kind::Record(_)))
        | (Some(Kind::Record(_)), Some(Kind::AnyRecord))
        | (Some(Kind::Function(_) | Kind::Bare(_, _)), Some(Kind::Function(_) | Kind::Bare(_, _))) => false,
        (Some(a), Some(b)) => a != b,
    }
}

pub const SIGN: u64 = 0x8000_0000_0000_0000;
pub const INFINITY: u64 = 0x7ff0_0000_0000_0000;

// The IEEE 754 order of a double, or none for a NaN. Both zeros are equal.
pub open spec fn order(bits: u64) -> Option<int> {
    let magnitude = if bits < SIGN { bits as int } else { bits - SIGN };
    if magnitude > INFINITY { None }
    else if bits < SIGN { Some(magnitude) }
    else { Some(-magnitude) }
}

pub fn rank(bits: u64) -> (rank: Option<i64>)
    ensures match rank { Some(r) => order(bits) == Some(r as int), None => order(bits) is None }
{
    let magnitude = if bits < SIGN { bits } else { bits - SIGN };
    if magnitude > INFINITY { None }
    else if bits < SIGN { Some(magnitude as i64) }
    else { Some(-(magnitude as i64)) }
}

pub open spec fn relates(relation: Relation, x: u64, y: u64) -> bool {
    match (order(x), order(y)) {
        (Some(a), Some(b)) => match relation {
            Relation::Less => a < b,
            Relation::LessEqual => a <= b,
            Relation::Greater => a > b,
            Relation::GreaterEqual => a >= b,
        },
        _ => false,
    }
}

pub fn related(relation: Relation, x: u64, y: u64) -> (b: bool)
    ensures b == relates(relation, x, y)
{
    let (Some(a), Some(b)) = (rank(x), rank(y)) else { return false; };
    match relation {
        Relation::Less => a < b,
        Relation::LessEqual => a <= b,
        Relation::Greater => a > b,
        Relation::GreaterEqual => a >= b,
    }
}

pub open spec fn strictly_equal(a: Data, b: Data) -> bool {
    match (a, b) {
        (Value::Atom(Leaf::Number(x)), Value::Atom(Leaf::Number(y))) =>
            order(x) is Some && order(x) == order(y),
        (Value::Atom(x), Value::Atom(y)) => x == y,
        (Value::Named(_, f), Value::Named(_, g)) => f.lookup(0) == g.lookup(0),
        _ => false,
    }
}

// Whether two values are functions without an identity.
pub open spec fn anonymous(a: Data, b: Data) -> bool {
    match (a, b) {
        (Value::Named(_, f), Value::Named(_, g)) =>
            f.lookup(0) == Value::Atom(Leaf::Anonymous) && g.lookup(0) == Value::Atom(Leaf::Anonymous),
        _ => false,
    }
}

pub open spec fn nullish(a: Data) -> bool {
    a == Value::Atom(Leaf::Null) || a == Value::Atom(Leaf::Undefined)
}

pub open spec fn truth(a: Data, world: World) -> bool {
    match a {
        Value::Atom(leaf) => match leaf {
            Leaf::Bit(b) => b,
            Leaf::Number(x) => order(x) is Some && order(x) != Some(0int),
            Leaf::Text(_) | Leaf::BigInt(_) => (world.filled)(leaf),
            Leaf::Record(_, _) | Leaf::Object(_) => true,
            _ => false,
        },
        Value::Named(_, _) => true,
        _ => false,
    }
}

pub open spec fn number(a: Data) -> Option<u64> {
    match a { Value::Atom(Leaf::Number(x)) => Some(x), _ => None }
}

pub open spec fn compare(relation: Relation, a: Data, b: Data) -> bool {
    match (number(a), number(b)) { (Some(x), Some(y)) => relates(relation, x, y), _ => false }
}

// The world chooses which object an allocation returns.
pub open spec fn reference(answer: Data) -> Data {
    match answer {
        Value::Atom(Leaf::Record(_, _) | Leaf::Object(_)) => answer,
        _ => Value::Atom(Leaf::Object(0)),
    }
}

// A missing argument is `undefined`.
pub open spec fn present(args: Data) -> Data
    decreases args
{
    match args {
        Value::Field(name, x, rest) =>
            if *x == Value::Atom(Leaf::Undefined) { present(*rest) }
            else { Value::Field(name, x, Box::new(present(*rest))) },
        _ => args,
    }
}

pub proof fn keeps_present(args: Data, name: nat)
    requires args.lookup(name) != Value::Atom(Leaf::Undefined)
    ensures present(args).lookup(name) == args.lookup(name)
    decreases args
{
    if let Value::Field(other, _, rest) = args {
        if other != name { keeps_present(*rest, name); }
    }
}

// A call of a known function names its code and passes its environment.
pub open spec fn called(operator: Operator, x: Data) -> Call {
    match x {
        Value::Field(slot, f, args) if (operator is Apply || operator is Call) && slot == 0 => match (operator, *f) {
            (Operator::Apply, Value::Named(code, _)) if code <= usize::MAX => Call {
                operator: Operator::Call(code as usize),
                operand: field(0, environment(*f), present(*args)),
            },
            _ => Call { operator, operand: field(0, *f, present(*args)) },
        },
        _ => Call { operator, operand: x },
    }
}

pub open spec fn decided(operator: Operator, x: Data, world: World) -> Option<bool> {
    let (a, b) = (x.lookup(0), x.lookup(1));
    match operator {
        Operator::Truthy => Some(truth(a, world)),
        Operator::Not => Some(!truth(a, world)),
        Operator::Nullish => Some(nullish(a)),
        Operator::Equal if !anonymous(a, b) => Some(strictly_equal(a, b)),
        Operator::Compare(relation) if number(a) is Some && number(b) is Some =>
            Some(compare(relation, a, b)),
        _ => None,
    }
}

// Whether an operation reads a module variable or a property of a record. Its result depends
// on the history, but it has no effect.
pub open spec fn plain(operator: Operator, x: Data) -> bool {
    operator is Get && (x == Value::<Leaf>::End || x.lookup(0) matches Value::Atom(Leaf::Record(_, _)))
}

pub open spec fn perform(operator: Operator, x: Data, history: History, world: World)
    -> (History, Data)
{
    let calls = history.push(called(operator, x));
    match (decided(operator, x, world), operator) {
        (Some(b), _) => (history, bit(b)),
        (None, Operator::Closure(code)) if x == Value::<Leaf>::End => (history, bare(code, Leaf::Anonymous)),
        (None, Operator::Get(_)) if plain(operator, x) => (history, (world.answer)(calls)),
        (None, _) => (calls, match operator {
            Operator::New(_) | Operator::Cell => reference((world.answer)(calls)),
            Operator::Equal | Operator::Compare(_) => bit((world.answer)(calls) == bit(true)),
            Operator::Closure(code) => function(code, reference((world.answer)(calls)), x),
            _ => (world.answer)(calls),
        }),
    }
}

#[derive(Clone, Copy)]
pub enum Exit {
    Return,
    Throw,
}

// What a function returned or threw, with its history.
pub open spec fn leave(exit: Exit, x: Data, history: History) -> Store {
    Store { values: seq![bit(exit is Throw), x], history }
}

}
