use crate::data::{Header, Kind, Leaf, Operator, Relation};
use crate::structure::{Shape, Value};
use vstd::prelude::*;

verus! {

// A program value is an atom or a function, which is `Named(code, { identity, environment })`.
// Operands and environments are rows of program values. A `Variant` refers to a private cell.
pub type Data = Value<Leaf>;

pub struct Call {
    pub operator: Operator,
    pub operand: Data,
}

pub type History = Seq<Call>;

pub(super) struct Control {
    pub(super) resuming: bool,
    pub(super) values: spec_fn(int) -> Data,
}

pub(super) open spec fn header(input: Header, control: Control) -> Data {
    match input {
        Header::Resuming => bit(control.resuming),
        Header::Slot(i) => (control.values)(i as int),
    }
}

// An answer may depend on every earlier operation.
pub struct World {
    pub(super) control: Control,
    // Length of this activation's history before the current segment.
    pub(super) base: nat,
    pub answer: spec_fn(History) -> Data,
    // At a throwing call only the exception is observed. Return facts constrain the other channel.
    pub exception: spec_fn(History) -> Option<Data>,
    // Whether a text has characters or a BigInt differs from zero.
    pub filled: spec_fn(Leaf) -> bool,
}

pub struct Context {
    pub inputs: spec_fn(int) -> Data,
    pub world: World,
}

// The private cells come first in `values`.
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

pub open spec fn private(slot: usize) -> Data {
    Value::Variant(slot as nat, Box::new(Value::End), Box::new(Shape::End))
}

// Whether other code can receive a value without learning about a private cell.
pub open spec fn public(x: Data) -> bool
    decreases x
{
    match x {
        Value::Atom(_) | Value::End => true,
        Value::Field(_, x, rest) => public(*x) && public(*rest),
        Value::Named(_, x) => public(*x),
        Value::Variant(_, _, _) => false,
    }
}

pub broadcast proof fn public_part(x: Data, name: nat)
    requires public(x)
    ensures public(#[trigger] x.lookup(name))
    decreases x
{
    match x {
        Value::Field(_, _, rest) => public_part(*rest, name),
        Value::Named(_, parts) => public_part(*parts, name),
        _ => {},
    }
}

// Opaque code cannot name a private cell.
pub(super) open spec fn closed(c: Context) -> bool {
    &&& forall|i: int| public(#[trigger] (c.world.control.values)(i))
    &&& forall|i: int| public(#[trigger] (c.inputs)(i))
    &&& forall|h: History| public(#[trigger] (c.world.answer)(h))
}

pub open spec fn environment(f: Data) -> Data {
    match f { Value::Named(_, parts) => parts.lookup(1), _ => Value::End }
}

pub open spec fn leaf_kind(leaf: Leaf) -> Option<Kind> {
    match leaf {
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
        (Some(Kind::AnyRecord), Value::Field(stamp, inner, _)) =>
            stamp > usize::MAX && *inner is Atom && inner->Atom_0 is Record,
        (Some(Kind::Record(layout)), Value::Field(stamp, inner, _)) =>
            stamp > usize::MAX && (*inner matches Value::Atom(Leaf::Record(k, _)) && k == layout),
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
        (Value::Field(k, _, _), Value::Field(_, _, _)) => k > usize::MAX && a == b,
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

pub(super) open spec fn truth(a: Data, world: World) -> bool {
    match a {
        Value::Atom(leaf) => match leaf {
            Leaf::Bit(b) => b,
            Leaf::Number(x) => order(x) is Some && order(x) != Some(0int),
            Leaf::Text(_) | Leaf::BigInt(_) => (world.filled)(leaf),
            Leaf::Record(_, _) | Leaf::Object(_) => true,
            _ => false,
        },
        Value::Field(stamp, _, _) => stamp > usize::MAX,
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
        Value::Field(_, inner, _) if *inner is Atom && inner->Atom_0 is Record => *inner,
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

// A call of a known function names its code and passes its environment. Creating a function
// does not read what it captures, so only an operation that receives it shows its environment.
pub open spec fn called(operator: Operator, x: Data) -> Call {
    match x {
        _ if operator is Closure => Call { operator, operand: Value::End },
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

pub(super) open spec fn exception(w: World, h: History) -> Option<Data> {
    match (w.exception)(h) { Some(x) if public(x) => Some(x), _ => None }
}

pub(super) open spec fn dispatch(op: Operator, row: Data, s: Store, w: World) -> Option<(Store, Result<Data, Data>)> {
    let history = s.history.push(called(op, row));
    if public(row) {
        Some((Store { history, ..s }, match exception(w, history) {
            Some(x) => Err(x),
            None => Ok((w.answer)(history)),
        }))
    } else { None }
}

pub(super) open spec fn decided(operator: Operator, x: Data, world: World) -> Option<bool> {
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

// Whether an operation reads a binding or a property of a record. Its result depends on the
// history, but it has no effect.
pub open spec fn plain(operator: Operator, x: Data) -> bool {
    operator is Ready || operator is Read
        || operator is Get && (x == Value::<Leaf>::End || fits(Some(Kind::AnyRecord), x.lookup(0)))
}

// A name above the range of row labels stamps the allocation event. A retained
// reference keeps this stamp even when the same declaration executes again.
pub(super) open spec fn fresh(base: nat, index: nat, answer: Data) -> Data {
    Value::Field(usize::MAX as nat + 1 + base + index, Box::new(reference(answer)), Box::new(Value::End))
}

pub(super) open spec fn perform(operator: Operator, x: Data, history: History, world: World)
    -> (History, Data)
{
    let calls = history.push(called(operator, x));
    match (decided(operator, x, world), operator) {
        (Some(b), _) => (history, bit(b)),
        (None, Operator::Closure(code)) if x == Value::<Leaf>::End => (history, bare(code, Leaf::Anonymous)),
        (None, Operator::Ready) => (history, bit((world.answer)(calls) == bit(true))),
        (None, _) if plain(operator, x) => (history, (world.answer)(calls)),
        (None, _) => (calls, match operator {
            Operator::New(_) => reference((world.answer)(calls)),
            Operator::Cell(_) => fresh(world.base, history.len(), (world.answer)(calls)),
            Operator::Equal | Operator::Compare(_) => bit((world.answer)(calls) == bit(true)),
            Operator::Closure(code) => function(code, reference((world.answer)(calls)), x),
            _ => (world.answer)(calls),
        }),
    }
}

#[derive(Structural, PartialEq, Eq, Clone, Copy)]
pub enum Name {
    Local(usize),
    // The private cell of a variable.
    Cell(usize),
}

// The innermost binding of a name.
pub open spec fn position(scope: Seq<Name>, name: Name) -> Option<int>
    decreases scope.len()
{
    if scope.len() == 0 { None }
    else if scope.last() == name { Some(scope.len() - 1) }
    else { position(scope.drop_last(), name) }
}

pub fn find(scope: &Vec<Name>, name: Name) -> (out: Option<usize>)
    ensures match out {
        Some(i) => i < scope.len() && position(scope@, name) == Some(i as int),
        None => position(scope@, name) is None,
    }
{
    let mut i = scope.len();
    assert(scope@.take(i as int) =~= scope@);
    while i != 0
        invariant i <= scope.len(), position(scope@.take(i as int), name) == position(scope@, name)
        decreases i
    {
        assert(scope@.take(i as int).drop_last() =~= scope@.take(i - 1));
        i -= 1;
        if scope[i] == name { return Some(i); }
    }
    None
}

pub open spec fn cells(private: Seq<usize>) -> Seq<Name> {
    private.map_values(|id: usize| Name::Cell(id))
}

// Whether a cell is initialized, and a row with its value. The row is empty until the first write.
pub open spec fn cell(initial: Data) -> Data {
    pair(bit(initial != Value::<Leaf>::End), initial)
}

pub open spec fn reserved(private: Seq<usize>) -> Seq<Data> {
    Seq::new(private.len(), |i: int| Value::End)
}

// The history records a cell only if other code can receive it. A slot holds one cell. If the
// declaration runs again, the references to the first cell must keep their meaning.
pub(super) open spec fn create(variable: usize, slot: Option<int>, initial: Data, s: Store, world: World)
    -> Option<(Store, Data)>
{
    match slot {
        Some(i) => if 0 <= i <= usize::MAX && s.values[i] == Value::<Leaf>::End {
            Some((s.set(i, cell(initial)), private(i as usize)))
        } else { None },
        None => operate(Operator::Cell(variable), initial, s, world),
    }
}

pub open spec fn access(operator: Operator, slot: int, x: Data, s: Store) -> Option<(Store, Data)> {
    let (ready, written) = (s.values[slot].lookup(0), s.values[slot].lookup(1));
    if slot >= s.values.len() { None } else {
        match operator {
            Operator::Ready => Some((s, ready)),
            Operator::Read if ready == bit(true) && written is Field => Some((s, written.lookup(0))),
            Operator::Write => Some((s.set(slot, pair(ready, field(0, x, Value::End))), Value::End)),
            Operator::Initialize if written is Field => Some((s.set(slot, pair(bit(true), written)), Value::End)),
            _ => None,
        }
    }
}

// A write changes the cell of its own variable and no other.
proof fn separate(private: Seq<usize>, a: usize, b: usize, x: Data, s: Store)
    requires a != b, private.contains(a), private.contains(b), s.values.len() >= private.len()
    ensures
        ({
            let slot = |id: usize| position(cells(private), Name::Cell(id))->0;
            let (after, _) = access(Operator::Write, slot(a), x, s)->0;
            after.values[slot(a)].lookup(1).lookup(0) == x && after.values[slot(b)] == s.values[slot(b)]
        }),
{
    reveal_with_fuel(Value::lookup, 3);
    found(cells(private), Name::Cell(a), private.index_of(a));
    found(cells(private), Name::Cell(b), private.index_of(b));
}

proof fn found(scope: Seq<Name>, name: Name, i: int)
    requires 0 <= i < scope.len(), scope[i] == name
    ensures position(scope, name) matches Some(j) && 0 <= j < scope.len() && scope[j] == name
    decreases scope.len()
{
    if scope.last() != name { found(scope.drop_last(), name, i); }
}

// No world can know what happens to a private cell, so execution stops if an operation would
// pass it on.
pub(super) open spec fn operate(operator: Operator, x: Data, s: Store, world: World) -> Option<(Store, Data)> {
    match x.lookup(0) {
        Value::Variant(slot, _, _) if !(operator is Closure) => access(operator, slot as int, x.lookup(1), s),
        _ => if operator is Closure || public(x) {
            let (history, result) = perform(operator, x, s.history, world);
            Some((Store { history, ..s }, result))
        } else { None },
    }
}

#[derive(Clone, Copy)]
pub enum Exit {
    Repeat,
    Return,
    Throw,
}

// A transfer row, return value or exception, with its history.
pub open spec fn leave(exit: Exit, x: Data, history: History) -> Option<Store> {
    let tag = if exit is Repeat { Value::End } else { bit(exit is Throw) };
    if public(x) { Some(Store { values: seq![tag, x], history }) } else { None }
}

}
