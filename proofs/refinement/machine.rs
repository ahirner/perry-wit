//! The target machine. Blocks are in reverse postorder, so one pass over the body runs every
//! forward jump. A jump backwards ends the pass, and another pass carries on from there.
use crate::data::{Argument, Edge, Held, Leaf, Linkage, Mir, MirOp, Operator, Slot};
use crate::semantics::*;
use crate::structure::Value;
use vstd::prelude::*;

verus! {

pub type Values = Map<usize, Data>;

pub enum At {
    // The store holds the private cells.
    Running(Store),
    // Control is on its way to the block with this label. Its arguments follow the cells.
    Jump(usize, Store),
    Left(Store),
    Stuck,
}

pub struct Machine {
    pub cells: Seq<Name>,
    pub values: Values,
    pub at: At,
}

pub open spec fn all(ids: Seq<usize>, values: Values) -> Option<Seq<Data>> {
    if forall|i: int| 0 <= i < ids.len() ==> values.contains_key(#[trigger] ids[i]) {
        Some(ids.map_values(|id: usize| values[id]))
    } else { None }
}

pub open spec fn jump(edge: Edge, values: Values, s: Store) -> At {
    match all(edge.args@, values) {
        Some(args) => At::Jump(edge.label, Store { values: s.values + args, ..s }),
        None => At::Stuck,
    }
}

// The fields from position `i` on.
pub open spec fn slots(slots: Seq<Slot>, i: int, values: Values) -> Option<Data>
    decreases slots.len() - i
{
    if i >= slots.len() { Some(Value::End) }
    else if !values.contains_key(slots[i].value) { None }
    else {
        match self::slots(slots, i + 1, values) {
            Some(rest) => Some(field(slots[i].name, values[slots[i].value], rest)),
            None => None,
        }
    }
}

// The step checks that there is an argument for every parameter.
pub open spec fn bind(values: Values, params: Seq<usize>, args: Seq<Data>) -> Values
    decreases params.len()
{
    if params.len() == 0 { values }
    else { bind(values, params.drop_last(), args).insert(params.last(), args[params.len() - 1]) }
}

pub open spec fn unwind(handler: Option<usize>, s: Store, error: Data) -> At {
    match handler {
        Some(label) => At::Jump(label, s.push(error)),
        None => match leave(Exit::Throw, error, s.history) {
            Some(exit) => At::Left(exit),
            None => At::Stuck,
        },
    }
}

impl Machine {
    pub open spec fn define(self, id: usize, x: Data) -> Self {
        Self { values: self.values.insert(id, x), ..self }
    }

    pub open spec fn go(self, at: At) -> Self {
        Self { at, ..self }
    }

    // `f` computes a value from the one with this name.
    pub open spec fn derive(self, id: usize, from: usize, f: spec_fn(Data) -> Data) -> Self {
        if self.values.contains_key(from) { self.define(id, f(self.values[from])) } else { self.go(At::Stuck) }
    }

    pub open spec fn effect(self, op: MirOp, s: Store, world: World) -> Option<(Store, Data)> {
        match op {
            MirOp::Operate(_, operator, x) if self.values.contains_key(x) =>
                operate(operator, self.values[x], s, world),
            MirOp::Cell(_, id, x) if self.values.contains_key(x) =>
                create(id, position(self.cells, Name::Cell(id)), self.values[x], s, world),
            _ => None,
        }
    }

    pub open spec fn instruction(self, op: MirOp, s: Store, world: World) -> Self {
        match op {
            MirOp::Atom(id, leaf) => self.define(id, Value::Atom(leaf)),
            MirOp::Function(id, code) => self.define(id, bare(code, Leaf::Function(code))),
            MirOp::Copy(id, x) => self.derive(id, x, |x: Data| x),
            MirOp::Row(id, fields) => match slots(fields@, 0, self.values) {
                Some(row) => self.define(id, row),
                None => self.go(At::Stuck),
            },
            MirOp::Project(id, x, name) => self.derive(id, x, |x: Data| x.lookup(name as nat)),
            MirOp::Environment(id, x) => self.derive(id, x, |x: Data| environment(x)),
            MirOp::Operate(id, _, _) | MirOp::Cell(id, _, _) => match self.effect(op, s, world) {
                Some((s, result)) => self.go(At::Running(s)).define(id, result),
                None => self.go(At::Stuck),
            },
            MirOp::Invoke(id, code, x, _, handler) => self.call(id, code, x, handler, world),
            MirOp::CondBr(test, yes, no) => self.go(if !self.values.contains_key(test) { At::Stuck }
                else if truth(self.values[test], world) { jump(yes, self.values, s) }
                else { jump(no, self.values, s) }),
            MirOp::Br(edge) => self.go(jump(edge, self.values, s)),
            MirOp::Return(x) => self.leave(Exit::Return, x, s),
            MirOp::Throw(x) => self.leave(Exit::Throw, x, s),
            MirOp::Block(_, _) | MirOp::Unsupported => self.go(At::Stuck),
        }
    }

    pub open spec fn call(self, id: usize, code: usize, x: usize, handler: Option<usize>, w: World) -> Self {
        match self.at {
            At::Running(s) if self.values.contains_key(x) =>
                self.resume(id, handler, dispatch(Operator::Call(code), self.values[x], s, w)),
            At::Running(_) => self.go(At::Stuck),
            _ => self,
        }
    }

    pub open spec fn resume(self, id: usize, handler: Option<usize>, result: Option<(Store, Result<Data, Data>)>) -> Self {
        match result {
            Some((s, Ok(value))) => self.go(At::Running(s)).define(id, value),
            Some((s, Err(error))) => self.go(unwind(handler, s, error)),
            None => self.go(At::Stuck),
        }
    }

    pub open spec fn leave(self, exit: Exit, x: usize, s: Store) -> Self {
        match leave(exit, self.values[x], s.history) {
            Some(s) if self.values.contains_key(x) => self.go(At::Left(s)),
            _ => self.go(At::Stuck),
        }
    }

    // Only control that is on its way to a block can go on with another pass.
    pub open spec fn again(self) -> Self {
        match self.at { At::Running(_) => self.go(At::Stuck), _ => self }
    }

    // Bind these parameters when control is on its way to the block.
    pub open spec fn entering(self, label: usize, params: Seq<usize>) -> Self {
        match self.at {
            At::Jump(to, s) if to == label => Self {
                values: bind(self.values, params, s.values.skip(self.cells.len() as int)),
                at: At::Running(Store { values: s.values.take(self.cells.len() as int), ..s }),
                ..self
            },
            At::Running(_) => self.go(At::Stuck),
            _ => self,
        }
    }

    pub proof fn enters(self, label: usize, params: Seq<usize>, i: int)
        requires 0 <= i < params.len()
        ensures self.entering(label, params.take(i + 1)) == match self.at {
            At::Jump(to, s) if to == label => self.entering(label, params.take(i))
                .define(params[i], s.values.skip(self.cells.len() as int)[i]),
            _ => self.entering(label, params.take(i)),
        }
    {
        assert(params.take(i + 1).drop_last() =~= params.take(i));
    }

    // Blocks are in topological order, so a jump skips everything before its target.
    pub open spec fn step(self, op: MirOp, world: World) -> Self {
        match (self.at, op) {
            (At::Running(s), _) => self.instruction(op, s, world),
            (At::Jump(to, s), MirOp::Block(label, params)) => if to != label
                || self.cells.len() + params.len() == s.values.len() {
                self.entering(label, params@)
            } else { self.entering(label, params@).go(At::Stuck) },
            _ => self,
        }
    }
}

// The environment of a function holds its captured values by position.
pub open spec fn captured(i: int, captures: int, c: Context) -> Data
    decreases captures - i
{
    if i >= captures { Value::End } else { field(i as usize, (c.inputs)(i), captured(i + 1, captures, c)) }
}

pub open spec fn held(held: Held, captures: int, c: Context) -> Data {
    match held {
        Held::Environment => captured(0, captures, c),
        Held::Parameter(p) => (c.inputs)(captures + p),
    }
}

pub open spec fn entry(args: Seq<Argument>, captures: int, c: Context) -> Values
    decreases args.len()
{
    if args.len() == 0 { Map::empty() }
    else { entry(args.drop_last(), captures, c).insert(args.last().id, held(args.last().held, captures, c)) }
}

// An export holds every source parameter at its own position.
pub open spec fn bound(m: Mir, arity: int) -> bool {
    &&& forall|i: int| 0 <= i < m.args.len() ==> ((#[trigger] m.args@[i]).held matches Held::Parameter(p) ==> p < arity)
    &&& m.linkage is Export ==> m.args.len() == arity
        && forall|i: int| 0 <= i < arity ==> (#[trigger] m.args@[i]).held == Held::Parameter(i as usize)
}

// One pass over the body.
pub open spec fn run(body: Seq<MirOp>, start: Machine, world: World) -> Machine
    decreases body.len()
{
    if body.len() == 0 { start } else { run(body.drop_last(), start, world).step(body.last(), world) }
}

// Control on its way to a later block skips the first `n` instructions.
pub open spec fn waits(body: Seq<MirOp>, start: Machine, world: World, n: int) -> bool {
    &&& n > 0 ==> !(start.at is Running)
    &&& forall|i: int| 0 <= i <= n ==> run(#[trigger] body.take(i), start, world) == start
}

pub open spec fn begin(args: Seq<Argument>, private: Seq<usize>, captures: int, c: Context) -> Machine {
    let s = Store { values: reserved(private), history: c.before };
    Machine { cells: cells(private), values: entry(args, captures, c), at: At::Running(s) }
}

// The machine after a number of passes that each ended with a jump backwards, and one more pass.
pub open spec fn turn(m: Mir, captures: int, c: Context, n: nat) -> Machine
    decreases n
{
    run(m.body@, if n == 0 { begin(m.args@, m.private@, captures, c) }
        else { turn(m, captures, c, (n - 1) as nat).again() }, c.world)
}

pub proof fn rests(body: Seq<MirOp>, start: Machine, world: World)
    ensures
        run(body, start, world).cells == start.cells,
        start.at is Left ==> run(body, start, world) == start,
    decreases body.len()
{
    if body.len() > 0 { rests(body.drop_last(), start, world); }
}

}
