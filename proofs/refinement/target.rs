use crate::cuts::{Cut, Guess, drawn, fill, fills, listed, stays_drawn};
use crate::data::{Argument, Edge, Held, Leaf, Linkage, Mir, MirOp, Operator, Slot};
use crate::facts::admits;
use crate::machine::*;
use crate::semantics::*;
use crate::state::State;
use crate::structure::Value;
use crate::terms::*;
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::{group_hash_axioms, hash_map_wf};

verus! {

broadcast use {
    group_hash_axioms, Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants,
    State::lasts, State::keeps, Guess::lasts,
};

// A value is defined on the paths where its condition holds.
pub struct Definition {
    on: Term,
    value: Term,
}

// Whether the values that a jump carries satisfy the contracts of a cut and make up what the
// machine holds, and the source too.
pub open spec fn landed(cut: Cut, source: Option<&State>, g: Terms, m: Machine, c: Context) -> bool {
    exists|next: Context| #[trigger] cut.lands(m.cells, m, next) && next.world == c.world
        && admits(cut.premises(g.facts.answers), next)
        && (source matches Some(s) ==> s.at(g, c) == fills(cut.store@, next))
}

pub struct Target {
    cells: Vec<Name>,
    here: State,
    defined: HashMap<usize, Definition>,
    jumps: Vec<(usize, State)>,
    left: State,
}

impl Target {
    pub closed spec fn known(self, g: Terms) -> bool {
        &&& g.valid() && hash_map_wf(&self.defined)
        &&& self.here.known(g) && self.here.values.len() == self.cells.len()
        &&& self.left.known(g) && self.left.values.len() == 2
        &&& forall|i: int| 0 <= i < self.jumps.len() ==> (#[trigger] self.jumps@[i]).1.known(g)
        &&& forall|id: usize| #[trigger] self.defined@.contains_key(id) ==>
            self.defined@[id].on < g.count() && self.defined@[id].value < g.count()
    }

    // The symbolic state describes the machine on every path that it claims to know.
    pub closed spec fn tracks(self, g: Terms, m: Machine, c: Context) -> bool {
        &&& m.cells == self.cells@
        &&& self.here.reached(g, c) ==> m.at == At::Running(self.here.at(g, c))
        &&& self.left.reached(g, c) ==> m.at == At::Left(self.left.at(g, c))
        &&& forall|i: int| 0 <= i < self.jumps.len() && (#[trigger] self.jumps@[i]).1.reached(g, c) ==>
            m.at == At::Jump(self.jumps@[i].0, self.jumps@[i].1.at(g, c))
        &&& forall|id: usize| #[trigger] self.defined@.contains_key(id) && g.holds(self.defined@[id].on, c) ==>
            m.values.contains_key(id) && m.values[id] == g.value(self.defined@[id].value, c)
    }

    pub proof fn persists(self, g: Terms, old: Terms)
        requires g.extends(old), self.known(old)
        ensures
            self.known(g),
            forall|m: Machine, c: Context| #[trigger] self.tracks(old, m, c) ==> self.tracks(g, m, c),
    {
    }

    // The value with this name on the paths where a condition holds.
    pub fn find(&self, g: &mut Terms, id: usize, live: Term) -> (out: Result<Term, Stop>)
        requires self.known(*old(g)), live < old(g).count()
        ensures
            final(g).extends(*old(g)),
            out matches Ok(v) ==> v < final(g).count() && forall|m: Machine, c: Context|
                #[trigger] self.tracks(*old(g), m, c) && old(g).holds(live, c) ==>
                    m.values.contains_key(id) && m.values[id] == final(g).value(v, c),
    {
        let Some(found) = self.defined.get(&id) else { return Err(Stop::Unsupported); };
        if !g.implies(live, found.on)? { return Err(Stop::Unsupported); }
        Ok(found.value)
    }

    fn lookup(&self, g: &mut Terms, id: usize) -> (out: Result<Term, Stop>)
        requires self.known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(v) ==> v < final(g).count() && forall|m: Machine, c: Context|
                #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c) ==>
                    m.values.contains_key(id) && m.values[id] == final(g).value(v, c),
    {
        self.find(g, id, self.here.live)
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
                let x = g.restrict(x, self.here.live)?;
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
            MirOp::Return(x) => self.leave(g, Exit::Return, *x),
            MirOp::Throw(x) => self.leave(g, Exit::Throw, *x),
            MirOp::Block(label, params) => self.enter(g, *label, params),
            MirOp::Unsupported if self.here.live == FALSE => Ok(()),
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

    // What the machine holds when a loop runs again.
    fn resume(g: &mut Terms, cut: &Cut, private: &Vec<usize>) -> (out: Result<Self, Stop>)
        requires old(g).valid()
        ensures
            final(g).extends(*old(g)),
            out matches Ok(s) ==> s.known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] cut.lands(cells(private@), m, c) ==> s.tracks(*final(g), m, c),
    {
        broadcast use stays_drawn;
        let row = g.carried(cut.carried.len())?;
        let (names, _) = State::enter(g, private)?;
        let ghost table = *g;
        let arrived = State::fill(g, &cut.args, &row)?;
        let width = names.len();
        let mut s = Self {
            cells: names, here: State::nowhere(width), defined: HashMap::new(), jumps: vec![(cut.block, arrived)],
            left: State::nowhere(2),
        };
        assert forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] cut.lands(cells(private@), m, c) implies
            s.tracks(*g, m, c) by { assert(drawn(table, row@, c, c)); }
        for i in 0..cut.live.len()
            invariant
                s.known(*g), g.extends(table), table.extends(*old(g)), listed(table, row@), s.cells@ == cells(private@),
                forall|c: Context| #[trigger] admits(old(g).facts, c) ==> drawn(table, row@, c, c),
                forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] cut.lands(cells(private@), m, c) ==>
                    s.tracks(*g, m, c),
        {
            let ghost (before, earlier) = (s, *g);
            let x = g.fill(&cut.live[i].value, &row)?;
            proof { s.persists(*g, earlier); }
            s.defined.insert(cut.live[i].id, Definition { on: TRUE, value: x });
            assert forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] cut.lands(cells(private@), m, c) implies
                s.tracks(*g, m, c) by {
                assert(before.tracks(*g, m, c));
                assert(drawn(table, row@, c, c));
                assert(drawn(earlier, row@, c, c));
                assert(m.values.contains_key(cut.live@[i as int].id));
            }
        }
        Ok(s)
    }

    fn open(m: &Mir, from: Option<&Cut>, captures: usize, g: &mut Terms) -> (out: Result<Self, Stop>)
        requires old(g).valid()
        ensures
            final(g).extends(*old(g)),
            out matches Ok(s) ==> s.known(*final(g)) && forall|start: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] opens(*m, from, captures as int, start, c) ==> s.tracks(*final(g), start, c),
    {
        match from {
            Some(cut) => Self::resume(g, cut, &m.private),
            None => Self::start(g, &m.args, &m.private, captures),
        }
    }

    // Whether the machine meets a cut wherever this condition holds.
    fn meets(&self, g: &mut Terms, cut: &Cut, arrived: &State, row: &Vec<Term>, live: Term) -> (out: Result<bool, Stop>)
        requires
            self.known(*old(g)), arrived.known(*old(g)), listed(*old(g), row@), live < old(g).count(),
        ensures
            final(g).extends(*old(g)),
            out matches Ok(yes) && yes ==> forall|m: Machine, c: Context, next: Context|
                #![trigger self.tracks(*old(g), m, c), drawn(*old(g), row@, c, next)]
                self.tracks(*old(g), m, c) && old(g).holds(live, c) && drawn(*old(g), row@, c, next)
                    && (arrived.reached(*old(g), c) ==> m.at == At::Jump(cut.block, arrived.at(*old(g), c)))
                    && next.before == arrived.at(*old(g), c).history ==> cut.lands(self.cells@, m, next),
    {
        broadcast use stays_drawn;
        if !g.implies(live, arrived.live)? || !arrived.meets(g, &cut.args, row, live)? { return Ok(false); }
        for i in 0..cut.live.len()
            invariant
                self.known(*old(g)), g.extends(*old(g)), listed(*old(g), row@), live < old(g).count(),
                forall|k: int, m: Machine, c: Context, next: Context| 0 <= k < i
                    && #[trigger] self.tracks(*old(g), m, c) && old(g).holds(live, c) && #[trigger] drawn(*old(g), row@, c, next) ==>
                        m.values.contains_key((#[trigger] cut.live@[k]).id)
                            && m.values[cut.live@[k].id] == fill(cut.live@[k].value, next.inputs),
        {
            let ghost earlier = *g;
            proof { self.persists(*g, *old(g)); }
            let held = self.find(g, cut.live[i].id, live)?;
            let ghost middle = *g;
            let wanted = g.fill(&cut.live[i].value, row)?;
            let ghost table = *g;
            if !g.agree(held, wanted, live)? { return Ok(false); }
            assert forall|m: Machine, c: Context, next: Context|
                #[trigger] self.tracks(*old(g), m, c) && old(g).holds(live, c) && #[trigger] drawn(*old(g), row@, c, next) implies
                    m.values.contains_key(cut.live@[i as int].id)
                        && m.values[cut.live@[i as int].id] == fill(cut.live@[i as int].value, next.inputs) by {
                assert(self.tracks(earlier, m, c) && earlier.holds(live, c));
                assert(drawn(middle, row@, c, next));
                assert(table.holds(live, c));
                assert(table.at(held, c) == table.at(wanted, c));
            }
        }
        Ok(true)
    }

    // Check the paths that jump back to a loop against its cut, on the paths where the source
    // does the same. Without a source, every path that arrives is checked.
    pub fn land(&mut self, g: &mut Terms, cut: &Cut, source: Option<&State>) -> (out: Result<Option<Term>, Stop>)
        requires old(self).known(*old(g)), source matches Some(s) ==> s.known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out matches Ok(Some(live)) ==> {
                &&& final(self).known(*final(g)) && live < final(g).count()
                &&& source matches Some(s) ==> live == s.live
                &&& forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c) ==> {
                    &&& final(self).tracks(*final(g), m, c)
                    &&& final(g).holds(live, c) ==> landed(*cut, source, *old(g), m, c)
                }
            },
    {
        hide(landed);
        let arrived = self.arrive(g, cut.block, cut.args.len())?;
        let ghost table = *g;
        let (live, history) = match source { Some(s) => (s.live, s.history), None => (arrived.live, arrived.history) };
        if live == FALSE { return Ok(Some(FALSE)); }
        let row = self.guess(g, cut, source, &arrived, live)?;
        proof { self.persists(*g, table); }
        let ghost middle = *g;
        if !self.checks(g, cut, source, &arrived, &row, live, history)? { return Ok(None); }
        proof { self.persists(*g, middle); }
        assert forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c)
            && g.holds(live, c) implies landed(*cut, source, *old(g), m, c) by {
            assert(self.tracks(table, m, c));
            assert(self.tracks(middle, m, c));
            assert(landed(*cut, source, middle, m, c));
            reveal(landed);
        }
        Ok(Some(live))
    }

    fn guess(&self, g: &mut Terms, cut: &Cut, source: Option<&State>, arrived: &State, live: Term)
        -> (out: Result<Vec<Term>, Stop>)
        requires
            self.known(*old(g)), arrived.known(*old(g)), live < old(g).count(),
            source matches Some(s) ==> s.known(*old(g)),
        ensures final(g).extends(*old(g)), out matches Ok(row) ==> listed(*final(g), row@)
    {
        let mut guess = Guess::new(cut.carried.len());
        if let Some(s) = source { guess.draw(g, &cut.store, &s.values, live)?; }
        guess.draw(g, &cut.args, &arrived.values, live)?;
        for i in 0..cut.live.len()
            invariant self.known(*old(g)), g.extends(*old(g)), live < old(g).count(), guess.listed(*g),
        {
            proof { self.persists(*g, *old(g)); }
            let x = self.find(g, cut.live[i].id, live)?;
            guess.take(g, &cut.live[i].value, x, live)?;
        }
        guess.complete(g, &cut.carried)
    }

    fn checks(&self, g: &mut Terms, cut: &Cut, source: Option<&State>, arrived: &State, row: &Vec<Term>, live: Term,
        history: Term) -> (out: Result<bool, Stop>)
        requires
            self.known(*old(g)), arrived.known(*old(g)), listed(*old(g), row@),
            live < old(g).count(), history < old(g).count(),
            source matches Some(s) ==> s.known(*old(g)) && s.live == live && s.history == history,
        ensures
            final(g).extends(*old(g)),
            out matches Ok(yes) && yes ==> forall|m: Machine, c: Context| admits(old(g).facts, c)
                && #[trigger] self.tracks(*old(g), m, c) && old(g).holds(live, c)
                && (arrived.reached(*old(g), c) ==> m.at == At::Jump(cut.block, arrived.at(*old(g), c))) ==>
                    landed(*cut, source, *old(g), m, c),
    {
        broadcast use stays_drawn;
        if let Some(s) = source {
            if !s.meets(g, &cut.store, row, live)? { return Ok(false); }
        }
        let ghost first = *g;
        if !g.agree(arrived.history, history, live)? { return Ok(false); }
        let ghost second = *g;
        proof { self.persists(second, *old(g)); }
        if !self.meets(g, cut, arrived, row, live)? || !g.supplies(&cut.carried, row)? { return Ok(false); }
        assert forall|m: Machine, c: Context| admits(old(g).facts, c) && #[trigger] self.tracks(*old(g), m, c)
            && old(g).holds(live, c) && (arrived.reached(*old(g), c) ==> m.at == At::Jump(cut.block, arrived.at(*old(g), c)))
            implies landed(*cut, source, *old(g), m, c) by {
            let next = Context {
                inputs: |k: int| if 0 <= k < row.len() { old(g).value(row[k], c) } else { Value::End },
                before: old(g).at(history, c).calls(),
                world: c.world,
            };
            assert(drawn(*old(g), row@, c, next));
            assert(drawn(second, row@, c, next));
            assert(drawn(*g, row@, c, next));
            assert(self.tracks(second, m, c));
            assert(first.holds(live, c) && second.holds(live, c));
            assert(first.at(arrived.history, c) == first.at(history, c));
            assert(cut.lands(self.cells@, m, next));
            if let Some(s) = source { assert(s.at(*old(g), c) == fills(cut.store@, next)); }
        }
        Ok(true)
    }

    // Whether the function leaves like the source on these paths.
    pub fn leaves(&self, g: &mut Terms, source: &State) -> (out: Result<bool, Stop>)
        requires self.known(*old(g)), source.known(*old(g)), source.values.len() == 2
        ensures
            final(g).extends(*old(g)), self.known(*final(g)),
            forall|m: Machine, c: Context| #[trigger] self.tracks(*old(g), m, c) ==> self.tracks(*final(g), m, c),
            out matches Ok(same) && same ==> forall|m: Machine, c: Context|
                #[trigger] self.tracks(*old(g), m, c) && source.reached(*old(g), c) ==> m.at == At::Left(source.at(*old(g), c)),
    {
        let live = source.live;
        let same = g.implies(live, self.left.live)? && g.agree(source.history, self.left.history, live)?
            && g.agree(source.values[0], self.left.values[0], live)? && g.agree(source.values[1], self.left.values[1], live)?;
        proof { self.persists(*g, *old(g)); }
        assert forall|m: Machine, c: Context| same && #[trigger] self.tracks(*old(g), m, c) && source.reached(*old(g), c) implies
            m.at == At::Left(source.at(*old(g), c)) by {
            assert(source.at(*old(g), c).values =~= self.left.at(*old(g), c).values);
        }
        Ok(same)
    }

    pub fn left(&self) -> (live: Term)
        ensures
            forall|g: Terms| #[trigger] self.known(g) ==> live < g.count(),
            forall|g: Terms, m: Machine, c: Context| #[trigger] self.tracks(g, m, c) && g.holds(live, c) ==> m.at is Left,
    {
        self.left.live
    }
}

pub fn binds(m: &Mir, arity: usize) -> (b: bool)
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

// Whether a round can start with this machine, either at the entry or at a loop.
pub open spec fn opens(m: Mir, from: Option<&Cut>, captures: int, start: Machine, c: Context) -> bool {
    match from {
        Some(cut) => cut.lands(cells(m.private@), start, c),
        None => start == begin(m.args@, m.private@, captures, c),
    }
}

// Where a round that starts at a loop finds its first instruction.
fn first(m: &Mir, from: Option<&Cut>) -> (first: usize)
    ensures
        first <= m.body.len(),
        forall|captures: int, start: Machine, c: Context| #[trigger] opens(*m, from, captures, start, c) ==>
            waits(m.body@, start, c.world, first as int),
{
    let Some(cut) = from else { return 0; };
    let mut i = 0;
    while i < m.body.len() && !matches!(&m.body[i], MirOp::Block(label, _) if *label == cut.block)
        invariant
            i <= m.body.len(), from == Some(cut),
            forall|captures: int, start: Machine, c: Context| #[trigger] opens(*m, from, captures, start, c) ==>
                waits(m.body@, start, c.world, i as int),
        decreases m.body.len() - i
    {
        assert(m.body@.take(i + 1).drop_last() =~= m.body@.take(i as int));
        i += 1;
    }
    i
}

// The machine after one pass over the body.
pub fn execute(m: &Mir, from: Option<&Cut>, captures: usize, g: &mut Terms) -> (out: Result<Target, Stop>)
    requires old(g).valid()
    ensures
        final(g).extends(*old(g)),
        out matches Ok(s) ==> s.known(*final(g)) && forall|start: Machine, c: Context|
            admits(old(g).facts, c) && #[trigger] opens(*m, from, captures as int, start, c) ==>
                s.tracks(*final(g), run(m.body@, start, c.world), c),
{
    let mut s = Target::open(m, from, captures, g)?;
    for i in first(m, from)..m.body.len()
        invariant
            s.known(*g), g.extends(*old(g)),
            forall|start: Machine, c: Context| admits(old(g).facts, c) && #[trigger] opens(*m, from, captures as int, start, c) ==>
                s.tracks(*g, run(m.body@.take(i as int), start, c.world), c),
    {
        s.step(g, &m.body[i])?;
        proof {
            let (fewer, more) = (m.body@.take(i as int), m.body@.take(i + 1));
            assert(more.drop_last() =~= fewer);
        }
    }
    proof { assert(m.body@.take(m.body.len() as int) =~= m.body@); }
    Ok(s)
}

}

impl Target {
    // Take all jumps to one block. Only the unverified search for cuts asks for this.
    pub fn next_arrival(&mut self, g: &mut Terms) -> Result<Option<(usize, State)>, Stop> {
        let Some((block, width)) = self.jumps.last().map(|(block, state)| (*block, state.values.len())) else {
            return Ok(None);
        };
        Ok(Some((block, self.arrive(g, block, width)?)))
    }
}

#[path = "links.rs"]
pub mod links;
