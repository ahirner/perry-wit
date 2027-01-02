use crate::data::{Argument, Edge, Facts, Held, Leaf, Linkage, Mir, MirOp, Operator, Slot};
use crate::semantics::*;
use crate::state::State;
use crate::structure::Value;
use crate::facts::{admits, consistent};
use crate::links::{called_in, callee, prefix, safe, site};
use crate::terms::*;
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::{group_hash_axioms, hash_map_wf};

verus! {

broadcast use {
    group_hash_axioms, Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants,
    State::lasts, State::keeps,
};

pub(super) open spec fn resume(row: Data) -> Control {
    Control { resuming: true, values: |i: int| row.lookup(i as nat) }
}

pub(super) open spec fn valid_exit(kinds: Seq<Option<crate::data::Kind>>, s: Store) -> bool {
    &&& s.values.len() == 2 && public(s.values[1])
    &&& if s.values[0] == Value::<Leaf>::End {
        crate::facts::header_invariant(kinds, resume(s.values[1]))
    } else { s.values[0] == bit(true) || s.values[0] == bit(false) }
}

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

    pub(super) open spec fn effect(self, op: MirOp, s: Store, world: World) -> Option<(Store, Data)> {
        match op {
            MirOp::Operate(_, operator, x) if self.values.contains_key(x) =>
                operate(operator, self.values[x], s, world),
            MirOp::Cell(_, id, x) if self.values.contains_key(x) =>
                create(id, position(self.cells, Name::Cell(id)), self.values[x], s, world),
            _ => None,
        }
    }

    pub(super) open spec fn instruction(self, op: MirOp, s: Store, world: World) -> Self {
        match op {
            MirOp::Header(id, input) => self.define(id, header(input, world.control)),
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
            MirOp::Backedge(x) => self.leave(Exit::Repeat, x, s),
            MirOp::Return(x) => self.leave(Exit::Return, x, s),
            MirOp::Throw(x) => self.leave(Exit::Throw, x, s),
            MirOp::Block(_, _) | MirOp::Unsupported => self.go(At::Stuck),
        }
    }

    pub(super) open spec fn call(self, id: usize, code: usize, x: usize, handler: Option<usize>, w: World) -> Self {
        match self.at {
            At::Running(s) if self.values.contains_key(x) =>
                self.resume(id, handler, dispatch(Operator::Call(code), self.values[x], s, w)),
            At::Running(_) => self.go(At::Stuck),
            _ => self,
        }
    }

    pub(super) open spec fn resume(self, id: usize, handler: Option<usize>, result: Option<(Store, Result<Data, Data>)>) -> Self {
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

    proof fn enters(self, label: usize, params: Seq<usize>, i: int)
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
    pub(super) open spec fn step(self, op: MirOp, world: World) -> Self {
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

pub(super) open spec fn run(body: Seq<MirOp>, start: Machine, world: World) -> Machine
    decreases body.len()
{
    if body.len() == 0 { start } else { run(body.drop_last(), start, world).step(body.last(), world) }
}

pub open spec fn begin(args: Seq<Argument>, private: Seq<usize>, captures: int, c: Context) -> Machine {
    let s = Store { values: reserved(private), history: Seq::empty() };
    Machine { cells: cells(private), values: entry(args, captures, c), at: At::Running(s) }
}

pub(super) open spec fn behavior(m: Mir, captures: int, arity: int, c: Context) -> Option<Store> {
    match run(m.body@, begin(m.args@, m.private@, captures, c), c.world).at {
        At::Left(s) if bound(m, arity) => Some(s),
        _ => None,
    }
}

// A value is defined on the paths where its condition holds.
struct Definition {
    on: Term,
    value: Term,
}

struct Target {
    cells: Vec<Name>,
    here: State,
    defined: HashMap<usize, Definition>,
    jumps: Vec<(usize, State)>,
    left: State,
}

impl Target {
    spec fn known(self, g: Terms) -> bool {
        &&& g.valid() && hash_map_wf(&self.defined)
        &&& self.here.known(g) && self.here.values.len() == self.cells.len()
        &&& self.left.known(g) && self.left.values.len() == 2
        &&& forall|i: int| 0 <= i < self.jumps.len() ==> (#[trigger] self.jumps@[i]).1.known(g)
        &&& forall|id: usize| #[trigger] self.defined@.contains_key(id) ==>
            self.defined@[id].on < g.count() && self.defined@[id].value < g.count()
    }

    // The symbolic state describes the machine on every path that it claims to know.
    spec fn tracks(self, g: Terms, m: Machine, c: Context) -> bool {
        &&& m.cells == self.cells@
        &&& self.here.reached(g, c) ==> m.at == At::Running(self.here.at(g, c))
        &&& self.left.reached(g, c) ==> m.at == At::Left(self.left.at(g, c))
        &&& forall|i: int| 0 <= i < self.jumps.len() && (#[trigger] self.jumps@[i]).1.reached(g, c) ==>
            m.at == At::Jump(self.jumps@[i].0, self.jumps@[i].1.at(g, c))
        &&& forall|id: usize| #[trigger] self.defined@.contains_key(id) && g.holds(self.defined@[id].on, c) ==>
            m.values.contains_key(id) && m.values[id] == g.value(self.defined@[id].value, c)
    }

    proof fn persists(self, g: Terms, old: Terms)
        requires g.extends(old), self.known(old)
        ensures
            self.known(g),
            forall|m: Machine, c: Context| #[trigger] self.tracks(old, m, c) ==> self.tracks(g, m, c),
    {
    }

    fn lookup(&self, g: &mut Terms, id: usize) -> (out: Result<Term, Stop>)
        requires self.known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(v) ==> v < final(g).count() && forall|m: Machine, c: Context|
                #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c) ==>
                    m.values.contains_key(id) && m.values[id] == final(g).value(v, c),
    {
        let Some(found) = self.defined.get(&id) else { return Err(Stop::Unsupported); };
        if found.on != self.here.live {
            let covers = g.choose(self.here.live, found.on, TRUE)?;
            if covers != TRUE { return Err(Stop::Unsupported); }
            assert forall|c: Context| #[trigger] self.here.reached(*old(g), c) implies old(g).holds(found.on, c) by {
                assert(g.at(covers, c) == g.at(TRUE, c));
            }
        }
        Ok(found.value)
    }

    // Where control does not reach this point, only values defined elsewhere matter.
    fn define(&mut self, Ghost(g): Ghost<Terms>, id: usize, v: Term)
        requires old(self).known(g), v < g.count()
        ensures
            final(self).known(g), final(self).here == old(self).here, final(self).cells == old(self).cells,
            forall|m: Machine, x: Data, c: Context|
                #![trigger old(self).tracks(g, m, c), m.define(id, x)]
                old(self).tracks(g, m, c) && (old(self).here.reached(g, c) ==> x == g.value(v, c))
                    ==> final(self).tracks(g, m.define(id, x), c),
            forall|m: Machine, c: Context|
                #[trigger] old(self).tracks(g, m, c) && !old(self).here.reached(g, c) ==> final(self).tracks(g, m, c)
                    && (m.at is Running ==> final(self).tracks(g, m.go(At::Stuck), c)),
    {
        self.defined.insert(id, Definition { on: self.here.live, value: v });
    }

    fn row(&self, g: &mut Terms, fields: &Vec<Slot>) -> (out: Result<Term, Stop>)
        requires self.known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(v) ==> v < final(g).count() && forall|m: Machine, c: Context|
                #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c) ==>
                    slots(fields@, 0, m.values) == Some(final(g).value(v, c)),
    {
        let mut row = END;
        let mut i = fields.len();
        while i != 0
            invariant
                i <= fields.len(), self.known(*old(g)), self.known(*g), g.extends(*old(g)), row < g.count(),
                forall|m: Machine, c: Context|
                    #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c) ==>
                        slots(fields@, i as int, m.values) == Some(g.value(row, c)),
            decreases i
        {
            i -= 1;
            proof { self.persists(*g, *old(g)); }
            let x = self.lookup(g, fields[i].value)?;
            let x = g.restrict(x, self.here.live)?;
            row = g.field(fields[i].name, x, row)?;
        }
        Ok(row)
    }

    fn edge(&self, g: &mut Terms, edge: &Edge, live: Term) -> (out: Result<State, Stop>)
        requires self.known(*old(g)), live < old(g).count()
        ensures
            final(g).extends(*old(g)),
            out matches Ok(s) ==> s.known(*final(g)) && s.live == live && forall|m: Machine, c: Context|
                #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c) ==>
                    jump(*edge, m.values, self.here.at(*old(g), c)) == At::Jump(edge.label, s.at(*final(g), c)),
    {
        let mut values = self.here.values.clone();
        let ghost n = values.len();
        for i in 0..edge.args.len()
            invariant
                self.known(*old(g)), g.extends(*old(g)), n == self.here.values.len(), values.len() == n + i,
                values@.take(n as int) == self.here.values@,
                forall|k: int| 0 <= k < n + i ==> #[trigger] values@[k] < g.count(),
                forall|k: int, m: Machine, c: Context|
                    0 <= k < i && #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c) ==>
                        m.values.contains_key(edge.args@[k])
                            && m.values[edge.args@[k]] == g.value(#[trigger] values@[n + k], c),
        {
            proof { self.persists(*g, *old(g)); }
            let x = self.lookup(g, edge.args[i])?;
            values.push(x);
            assert(values@.take(n as int) =~= self.here.values@);
        }
        let s = State { live, history: self.here.history, values };
        proof {
            assert forall|m: Machine, c: Context|
                #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c) implies
                    jump(*edge, m.values, self.here.at(*old(g), c)) == At::Jump(edge.label, s.at(*g, c)) by {
                let args = edge.args@.map_values(|id: usize| m.values[id]);
                let held = self.here.at(*old(g), c).values;
                assert forall|i: int| 0 <= i < edge.args.len() implies
                    m.values.contains_key(#[trigger] edge.args@[i]) by { assert(values@[n + i] < g.count()); }
                assert(held + args =~= s.at(*g, c).values) by {
                    assert forall|i: int| 0 <= i < n + args.len() implies
                        (held + args)[i] == #[trigger] s.at(*g, c).values[i] by {
                        assert(values@[i] < g.count());
                        if i < n { assert(values@.take(n as int)[i] == self.here.values@[i]); }
                        else { assert(values@[n + (i - n)] == values@[i]); }
                    }
                }
            }
        }
        Ok(s)
    }

    fn leave(&mut self, g: &mut Terms, exit: Exit, x: usize) -> (out: Result<(), Stop>)
        requires old(self).known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(_) ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c) ==> final(self).tracks(*final(g),
                    match m.at { At::Running(s) => m.leave(exit, x, s), _ => m }, c),
    {
        hide(leave);
        let x = self.lookup(g, x)?;
        proof { self.persists(*g, *old(g)); }
        self.left = self.here.leave(g, exit, x)?.join(g, &self.left)?;
        self.here.live = FALSE;
        Ok(())
    }

    fn compute(&mut self, g: &mut Terms, op: &MirOp) -> (out: Result<(), Stop>)
        requires old(self).known(*old(g)), !(op is Operate || op is Cell)
        ensures
            final(g).extends(*old(g)),
            out matches Ok(_) ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c) ==>
                    final(self).tracks(*final(g), m.step(*op, c.world), c),
    {
        hide(slots);
        let (id, v) = match op {
            MirOp::Header(id, input) => (*id, g.header(*input)?),
            MirOp::Atom(id, leaf) => (*id, g.atom(*leaf)?),
            MirOp::Function(id, code) => (*id, g.bare(*code, Leaf::Function(*code))?),
            MirOp::Copy(id, x) => (*id, self.lookup(g, *x)?),
            MirOp::Row(id, fields) => (*id, self.row(g, fields)?),
            MirOp::Project(id, x, name) => {
                let x = self.lookup(g, *x)?;
                (*id, g.part(x, *name)?)
            },
            MirOp::Environment(id, x) => {
                let x = self.lookup(g, *x)?;
                (*id, g.environment(x)?)
            },
            _ => return Err(Stop::Unsupported),
        };
        proof { self.persists(*g, *old(g)); }
        let ghost before = *self;
        self.define(Ghost(*g), id, v);
        proof {
            assert forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c)
                implies self.tracks(*g, m.step(*op, c.world), c) by {
                assert(before.tracks(*g, m, c));
                match m.at {
                    At::Running(s) => assert(m.step(*op, c.world) == m.instruction(*op, s, c.world)),
                    _ => assert(m.step(*op, c.world) == m),
                }
            }
        }
        Ok(())
    }

    fn effect(&mut self, g: &mut Terms, op: &MirOp) -> (out: Result<(), Stop>)
        requires old(self).known(*old(g)), op is Operate || op is Cell
        ensures
            final(g).extends(*old(g)),
            out matches Ok(_) ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c) ==>
                    final(self).tracks(*final(g), m.step(*op, c.world), c),
    {
        hide(operate);
        hide(create);
        let (id, x) = match op {
            MirOp::Operate(id, _, x) | MirOp::Cell(id, _, x) => (*id, self.lookup(g, *x)?),
            _ => return Err(Stop::Unsupported),
        };
        proof { self.persists(*g, *old(g)); }
        let ghost (table, before) = (*g, *self);
        let v = match op {
            MirOp::Operate(_, operator, _) => self.here.operate(g, *operator, x)?,
            MirOp::Cell(_, variable, _) =>
                self.here.create(g, *variable, find(&self.cells, Name::Cell(*variable)), x)?,
            _ => return Err(Stop::Unsupported),
        };
        proof { before.persists(*g, table); }
        let ghost middle = *self;
        self.define(Ghost(*g), id, v);
        proof {
            assert forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c)
                implies self.tracks(*g, m.step(*op, c.world), c) by {
                assert(before.tracks(table, m, c));
                assert(before.tracks(*g, m, c));
                if !before.here.reached(*g, c) { assert(middle.tracks(*g, m, c)); }
                if let At::Running(s) = m.at {
                    if let Some((after, result)) = m.effect(*op, s, c.world) {
                        let moved = m.go(At::Running(after));
                        assert(middle.tracks(*g, moved, c));
                        assert(moved.define(id, result).at == At::Running(after));
                    }
                }
            }
        }
        Ok(())
    }

    fn route(&mut self, g: &mut Terms, handler: Option<usize>, mut caught: State, error: Term)
        -> (out: Result<(), Stop>)
        requires old(self).known(*old(g)), caught.known(*old(g)), error < old(g).count()
        ensures
            final(g).extends(*old(g)),
            out is Ok ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c)
                && (caught.reached(*old(g), c) ==> m.at == unwind(handler, caught.at(*old(g), c), old(g).value(error, c)))
                ==> final(self).tracks(*final(g), m, c),
    {
        hide(leave);
        match handler {
            Some(label) => {
                caught.push(error);
                self.jumps.push((label, caught));
            },
            None => { self.left = caught.leave(g, Exit::Throw, error)?.join(g, &self.left)?; },
        }
        Ok(())
    }

    fn invoke(&mut self, g: &mut Terms, id: usize, code: usize, x: usize, handler: Option<usize>)
        -> (out: Result<(), Stop>)
        requires old(self).known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out is Ok ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c) ==>
                    final(self).tracks(*final(g), m.call(id, code, x, handler, c.world), c),
    {
        hide(dispatch);
        hide(unwind);
        let row = self.lookup(g, x)?;
        proof { self.persists(*g, *old(g)); }
        let ghost (before, table) = (*self, *g);
        let (value, caught, error) = self.here.invoke(g, Operator::Call(code), row)?;
        proof { before.persists(*g, table); }
        let ghost middle = *self;
        self.define(Ghost(*g), id, value);
        let ghost (ready, routed) = (*self, *g);
        self.route(g, handler, caught, error)?;
        assert forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c)
            implies self.tracks(*g, m.call(id, code, x, handler, c.world), c) by {
            assert(before.tracks(table, m, c));
            assert(before.tracks(routed, m, c));
            let next = m.call(id, code, x, handler, c.world);
            if let At::Running(s) = m.at {
                let result = dispatch(Operator::Call(code), m.values[x], s, c.world);
                if m.values.contains_key(x) && result matches Some((_, Ok(_))) {
                    let (after, value) = result->0;
                    let moved = m.go(At::Running(after));
                    assert(middle.tracks(routed, moved, c));
                    assert(next == moved.define(id, value->Ok_0));
                    assert(ready.tracks(routed, next, c));
                } else {
                    assert(!middle.here.reached(routed, c));
                    assert(middle.tracks(routed, next, c));
                    assert(ready.tracks(routed, next, c));
                }
            } else {
                assert(!middle.here.reached(routed, c));
                assert(middle.tracks(routed, m, c));
            }
            if caught.reached(routed, c) {
                assert(before.here.reached(table, c));
                assert(next.at == unwind(handler, caught.at(routed, c), routed.value(error, c)));
            }
            assert(ready.tracks(routed, next, c));
        }
        Ok(())
    }

    fn branch(&mut self, g: &mut Terms, test: usize, yes: &Edge, no: &Edge) -> (out: Result<(), Stop>)
        requires old(self).known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(_) ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c) ==>
                    final(self).tracks(*final(g), match m.at {
                        At::Running(s) => m.go(if !m.values.contains_key(test) { At::Stuck }
                            else if truth(m.values[test], c.world) { jump(*yes, m.values, s) }
                            else { jump(*no, m.values, s) }),
                        _ => m,
                    }, c),
    {
        hide(truth);
        hide(jump);
        let test = self.lookup(g, test)?;
        proof { self.persists(*g, *old(g)); }
        let (to_yes, to_no) = self.here.fork(g, test)?;
        proof { self.persists(*g, *old(g)); }
        let to_yes = self.edge(g, yes, to_yes.live)?;
        proof { self.persists(*g, *old(g)); }
        let to_no = self.edge(g, no, to_no.live)?;
        proof { self.persists(*g, *old(g)); }
        self.jumps.push((yes.label, to_yes));
        self.jumps.push((no.label, to_no));
        self.here.live = FALSE;
        Ok(())
    }

    fn follow(&mut self, g: &mut Terms, edge: &Edge) -> (out: Result<(), Stop>)
        requires old(self).known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(_) ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                #[trigger] old(self).tracks(*old(g), m, c) ==>
                    final(self).tracks(*final(g), match m.at {
                        At::Running(s) => m.go(jump(*edge, m.values, s)),
                        _ => m,
                    }, c),
    {
        hide(jump);
        let next = self.edge(g, edge, self.here.live)?;
        proof { self.persists(*g, *old(g)); }
        self.jumps.push((edge.label, next));
        self.here.live = FALSE;
        Ok(())
    }

    // Take the paths that jump to this block.
    fn arrive(&mut self, g: &mut Terms, label: usize, width: usize) -> (out: Result<State, Stop>)
        requires old(self).known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(s) ==> {
                &&& final(self).known(*final(g)) && final(self).here == old(self).here && final(self).cells == old(self).cells
                &&& s.known(*final(g)) && s.values.len() == width
                &&& forall|m: Machine, c: Context| #[trigger] old(self).tracks(*old(g), m, c) ==>
                    final(self).tracks(*final(g), m, c)
                    && (s.reached(*final(g), c) ==> m.at == At::Jump(label, s.at(*final(g), c)))
                &&& forall|i: int| 0 <= i < final(self).jumps.len() ==> (#[trigger] final(self).jumps@[i]).0 != label
            },
    {
        let mut arrived = State::nowhere(width);
        let mut others: Vec<(usize, State)> = Vec::new();
        let ghost (before, table) = (*self, *g);
        while let Some((to, s)) = self.jumps.pop()
            invariant
                self.known(*g), self.here == before.here, self.cells == before.cells, before.known(table),
                table == *old(g), g.extends(table),
                arrived.known(*g), arrived.values.len() == width,
                forall|k: int| 0 <= k < others.len() ==> (#[trigger] others@[k]).1.known(*g) && others@[k].0 != label,
                forall|m: Machine, c: Context| #[trigger] before.tracks(table, m, c) ==> self.tracks(*g, m, c)
                    && (arrived.reached(*g, c) ==> m.at == At::Jump(label, arrived.at(*g, c)))
                    && forall|k: int| 0 <= k < others.len() && (#[trigger] others@[k]).1.reached(*g, c) ==>
                        m.at == At::Jump(others@[k].0, others@[k].1.at(*g, c)),
            ensures self.jumps.len() == 0
            decreases self.jumps.len()
        {
            if to != label {
                others.push((to, s));
            } else if s.values.len() == width {
                let ghost earlier = *g;
                arrived = arrived.join(g, &s)?;
                proof { self.persists(*g, earlier); }
            } else {
                return Err(Stop::Unsupported);
            }
        }
        self.jumps = others;
        Ok(arrived)
    }

    fn enter(&mut self, g: &mut Terms, label: usize, params: &Vec<usize>) -> (out: Result<(), Stop>)
        requires old(self).known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(_) ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                #[trigger] old(self).tracks(*old(g), m, c) ==>
                    final(self).tracks(*final(g), m.step(MirOp::Block(label, *params), c.world), c),
    {
        if self.here.live != FALSE { return Err(Stop::Unsupported); }
        let Some(width) = self.cells.len().checked_add(params.len()) else { return Err(Stop::Unsupported); };
        let mut here = self.arrive(g, label, width)?;
        let ghost (arrived, n) = (here, self.cells.len() as int);
        let values = here.values.split_off(self.cells.len());
        self.here = here;
        proof {
            assert forall|m: Machine, c: Context| #[trigger] old(self).tracks(*old(g), m, c) implies
                self.tracks(*g, m.entering(label, params@.take(0)), c) by {
                if arrived.reached(*g, c) {
                    assert(here.at(*g, c).values =~= arrived.at(*g, c).values.take(n));
                }
            }
        }
        for i in 0..params.len()
            invariant
                self.known(*g), g.extends(*old(g)), values.len() == params.len(), self.here == here,
                n == self.cells.len(), self.cells == old(self).cells,
                forall|k: int| 0 <= k < values.len() ==> #[trigger] values@[k] < g.count(),
                forall|m: Machine, c: Context| #[trigger] old(self).tracks(*old(g), m, c) ==>
                    self.tracks(*g, m.entering(label, params@.take(i as int)), c)
                    && (self.here.reached(*g, c) ==> (m.at matches At::Jump(to, s) && to == label
                        && s.values.len() == n + values.len()
                        && forall|k: int| 0 <= k < values.len() ==>
                            s.values.skip(n)[k] == g.value(#[trigger] values@[k], c))),
        {
            let ghost before = *self;
            self.define(Ghost(*g), params[i], values[i]);
            proof {
                assert forall|m: Machine, c: Context| #[trigger] old(self).tracks(*old(g), m, c) implies
                    self.tracks(*g, m.entering(label, params@.take(i + 1)), c) by {
                    assert(before.tracks(*g, m.entering(label, params@.take(i as int)), c));
                    m.enters(label, params@, i as int);
                }
            }
        }
        proof {
            assert(params@.take(params.len() as int) =~= params@);
            assert forall|m: Machine, c: Context| #[trigger] old(self).tracks(*old(g), m, c) implies
                self.tracks(*g, m.step(MirOp::Block(label, *params), c.world), c) by {
                assert(self.tracks(*g, m.entering(label, params@), c));
            }
        }
        Ok(())
    }

    fn step(&mut self, g: &mut Terms, op: &MirOp) -> (out: Result<(), Stop>)
        requires old(self).known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(_) ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c) ==>
                    final(self).tracks(*final(g), m.step(*op, c.world), c),
    {
        hide(operate);
        hide(create);
        hide(leave);
        hide(truth);
        hide(jump);
        match op {
            MirOp::Operate(_, _, _) | MirOp::Cell(_, _, _) => self.effect(g, op),
            MirOp::Invoke(id, code, x, _, handler) => self.invoke(g, *id, *code, *x, *handler),
            MirOp::CondBr(test, yes, no) => self.branch(g, *test, yes, no),
            MirOp::Br(edge) => self.follow(g, edge),
            MirOp::Backedge(x) => self.leave(g, Exit::Repeat, *x),
            MirOp::Return(x) => self.leave(g, Exit::Return, *x),
            MirOp::Throw(x) => self.leave(g, Exit::Throw, *x),
            MirOp::Block(label, params) => self.enter(g, *label, params),
            _ => self.compute(g, op),
        }
    }

    fn start(g: &mut Terms, args: &Vec<Argument>, private: &Vec<usize>, captures: usize) -> (out: Result<Self, Stop>)
        requires old(g).valid()
        ensures
            final(g).extends(*old(g)),
            out matches Ok(s) ==> s.known(*final(g)) && forall|c: Context| #[trigger] admits(old(g).facts, c) ==>
                s.tracks(*final(g), begin(args@, private@, captures as int, c), c),
    {
        let mut environment = END;
        let mut i = captures;
        while i != 0
            invariant
                i <= captures, g.valid(), g.extends(*old(g)), environment < g.count(),
                forall|c: Context| admits(old(g).facts, c) ==>
                    #[trigger] g.value(environment, c) == captured(i as int, captures as int, c),
            decreases i
        {
            i -= 1;
            let x = g.input(i)?;
            environment = g.field(i, x, environment)?;
        }
        let (cells, here) = State::enter(g, private)?;
        let mut s = Self { cells, here, defined: HashMap::new(), jumps: Vec::new(), left: State::nowhere(2) };
        for i in 0..args.len()
            invariant
                s.known(*g), g.extends(*old(g)), environment < g.count(), s.here.live == TRUE,
                forall|c: Context| admits(old(g).facts, c) ==>
                    #[trigger] g.value(environment, c) == captured(0, captures as int, c),
                forall|c: Context| #[trigger] admits(old(g).facts, c) ==>
                    s.tracks(*g, begin(args@.take(i as int), private@, captures as int, c), c),
        {
            let ghost (before, table) = (s, *g);
            let x = match args[i].held {
                Held::Environment => environment,
                Held::Parameter(p) => {
                    let Some(k) = captures.checked_add(p) else { return Err(Stop::Unsupported); };
                    g.input(k)?
                },
            };
            proof { s.persists(*g, table); }
            s.define(Ghost(*g), args[i].id, x);
            proof {
                let (fewer, more) = (args@.take(i as int), args@.take(i + 1));
                assert(more.drop_last() =~= fewer);
                assert forall|c: Context| #[trigger] admits(old(g).facts, c) implies
                    s.tracks(*g, begin(more, private@, captures as int, c), c) by {
                    assert(begin(more, private@, captures as int, c) == begin(fewer, private@, captures as int, c)
                        .define(args@[i as int].id, held(args@[i as int].held, captures as int, c)));
                }
            }
        }
        proof { assert(args@.take(args.len() as int) =~= args@); }
        Ok(s)
    }
}

fn binds(m: &Mir, arity: usize) -> (b: bool)
    ensures b == bound(*m, arity as int)
{
    let exports = matches!(m.linkage, Linkage::Export);
    if exports && m.args.len() != arity { return false; }
    for i in 0..m.args.len()
        invariant
            exports == (m.linkage is Export), exports ==> m.args.len() == arity,
            forall|k: int| 0 <= k < i ==> ((#[trigger] m.args@[k]).held matches Held::Parameter(p) ==> p < arity)
                && (exports ==> m.args@[k].held == Held::Parameter(k as usize)),
    {
        match m.args[i].held {
            Held::Parameter(p) => if p >= arity || exports && p != i { return false; },
            Held::Environment => if exports { return false; },
        }
    }
    true
}

pub(super) fn execute(m: &Mir, captures: usize, arity: usize, g: &mut Terms) -> (out: Result<State, Stop>)
    requires old(g).valid()
    ensures
        final(g).extends(*old(g)),
        out matches Ok(left) ==> {
            &&& left.known(*final(g)) && left.values.len() == 2
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] left.reached(*final(g), c) ==>
                behavior(*m, captures as int, arity as int, c) == Some(left.at(*final(g), c))
                    && valid_exit(old(g).facts.carried@, left.at(*final(g), c))
        },
{
    hide(Target::tracks);
    hide(valid_exit);
    hide(Machine::instruction);
    hide(Target::known);
    if !binds(m, arity) { return Err(Stop::Unsupported); }
    let mut s = Target::start(g, &m.args, &m.private, captures)?;
    let ghost start = |c: Context| begin(m.args@, m.private@, captures as int, c);
    for i in 0..m.body.len()
        invariant
            s.known(*g), g.extends(*old(g)),
            forall|c: Context| #[trigger] admits(old(g).facts, c) ==> s.tracks(*g,
                run(m.body@.take(i as int), start(c), c.world), c),
            forall|c: Context| #[trigger] admits(old(g).facts, c) && !transfer::established(old(g).facts.carried@,
                run(m.body@.take(i as int), start(c), c.world)) ==>
                    exists|stuck: Machine| stuck.at is Stuck && #[trigger] s.tracks(*g, stuck, c),
    {
        let ghost (table, before) = (*g, s);
        s.advance(g, &m.body[i])?;
        proof {
            let (fewer, more) = (m.body@.take(i as int), m.body@.take(i + 1));
            assert(more.drop_last() =~= fewer);
            assert forall|c: Context| #[trigger] admits(old(g).facts, c) && !transfer::established(old(g).facts.carried@,
                run(more, start(c), c.world)) implies
                    exists|stuck: Machine| stuck.at is Stuck && #[trigger] s.tracks(*g, stuck, c) by {
                let prev = run(fewer, start(c), c.world);
                assert(before.tracks(table, prev, c));
                assert(run(more, start(c), c.world) == prev.step(m.body[i as int], c.world));
                assert(s.tracks(*g, prev.step(m.body[i as int], c.world), c));
                if !transfer::established(old(g).facts.carried@, prev) {
                    let stuck = choose|x: Machine| x.at is Stuck && #[trigger] before.tracks(table, x, c);
                    assert(s.tracks(*g, stuck, c));
                }
            }
        }
    }
    proof {
        reveal(Target::tracks);
        reveal(Target::known);
        assert(m.body@.take(m.body.len() as int) =~= m.body@);
    }
    assert forall|c: Context| admits(old(g).facts, c) && #[trigger] s.left.reached(*g, c) implies
        valid_exit(old(g).facts.carried@, s.left.at(*g, c)) by {
        if !transfer::established(old(g).facts.carried@, run(m.body@, start(c), c.world)) {
            let stuck = choose|x: Machine| x.at is Stuck && #[trigger] s.tracks(*g, x, c);
        }
    }
    Ok(s.left)
}

// The slot of a cell that cannot be private.
pub fn shared(m: &Mir, budget: usize) -> Option<usize> {
    let none = Facts { carried: Vec::new(), inputs: Vec::new(), answers: Vec::new() };
    let arity = m.facts.inputs.len().saturating_sub(m.captures);
    match execute(m, m.captures, arity, &mut Terms::new(&none, budget)) {
        Err(Stop::Shared(slot)) => Some(slot),
        _ => None,
    }
}

// If a site is missed, a stuck machine also satisfies the symbolic invariant.
// A total exit rules that out, including on paths through joins.
pub(super) fn audit(module: &Vec<Mir>, f: &Mir, budget: usize) -> (out: Result<(), Stop>)
    ensures out is Ok ==> safe(module@, *f) && exists|c: Context| admits(&f.facts, c)
{
    hide(site);
    hide(operate);
    hide(create);
    hide(leave);
    if !consistent(&f.facts) { return Err(Stop::Unsupported); }
    let check_result = called_in(module, f);
    let mut g = Terms::new(&f.facts, budget);
    let mut s = Target::start(&mut g, &f.args, &f.private, f.captures)?;
    for i in 0..f.body.len()
        invariant
            s.known(g), g.facts == &f.facts, callee(module@, *f) ==> check_result,
            forall|c: Context| #[trigger] admits(&f.facts, c) ==> s.tracks(g,
                run(f.body@.take(i as int), begin(f.args@, f.private@, f.captures as int, c), c.world), c),
            forall|c: Context| #[trigger] admits(&f.facts, c) && !prefix(module@, *f, c, i as int)
                ==> exists|m: Machine| m.at is Stuck && #[trigger] s.tracks(g, m, c),
    {
        let ghost (before, table) = (s, g);
        s.check_site(&mut g, module, f, &f.body[i], check_result)?;
        proof { s.persists(g, table); }
        let ghost middle = g;
        s.advance(&mut g, &f.body[i])?;
        proof {
            let (fewer, more) = (f.body@.take(i as int), f.body@.take(i + 1));
            assert(more.drop_last() =~= fewer);
            assert forall|c: Context| #[trigger] admits(&f.facts, c) && !prefix(module@, *f, c, i + 1)
                implies exists|m: Machine| m.at is Stuck && #[trigger] s.tracks(g, m, c) by {
                let state = run(fewer, begin(f.args@, f.private@, f.captures as int, c), c.world);
                let stuck = if !prefix(module@, *f, c, i as int) {
                    choose|m: Machine| m.at is Stuck && #[trigger] before.tracks(table, m, c)
                } else {
                    assert(before.tracks(table, state, c));
                    assert(state.at is Running && !site(module@, *f, f.body[i as int], state.values));
                    assert(!before.here.reached(table, c));
                    state.go(At::Stuck)
                };
                assert(before.tracks(table, stuck, c));
                assert(before.tracks(middle, stuck, c));
                assert(stuck.step(f.body[i as int], c.world) == stuck);
                assert(s.tracks(g, stuck, c));
            }
        }
    }
    if s.left.live != TRUE { return Err(Stop::Unsupported); }
    assert forall|c: Context| #[trigger] admits(&f.facts, c) implies prefix(module@, *f, c, f.body.len() as int) by {
        if !prefix(module@, *f, c, f.body.len() as int) {
            let m = choose|m: Machine| m.at is Stuck && #[trigger] s.tracks(g, m, c);
            assert(s.left.reached(g, c));
        }
    }
    Ok(())
}

}

#[path = "transfer.rs"]
mod transfer;
