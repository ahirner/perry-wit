use crate::cuts::{Cut, drawn, fills};
use crate::data::{Block, Expr, Facts, Fields, Hir, Leaf, Operator};
use crate::facts::admits;
use crate::semantics::*;
use crate::state::State;
use crate::structure::Value;
use crate::terms::*;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants, State::lasts, State::keeps};

pub enum Completion<T> {
    Next(T),
    // The values tell whether the function threw and what it returned or threw.
    Left(Store),
    // Go on after the block with this label.
    Broke(usize, Store),
    // Run the loop with this label again.
    Again(usize, Store),
    Stuck,
}

pub open spec fn abrupt<T, U>(done: Completion<T>) -> Completion<U> {
    match done {
        Completion::Left(s) => Completion::Left(s),
        Completion::Broke(label, s) => Completion::Broke(label, s),
        Completion::Again(label, s) => Completion::Again(label, s),
        Completion::Next(_) | Completion::Stuck => Completion::Stuck,
    }
}

pub open spec fn resume(done: Option<(Store, Data)>) -> Completion<(Store, Data)> {
    match done { Some(next) => Completion::Next(next), None => Completion::Stuck }
}

pub open spec fn finish<T>(exit: Exit, done: Completion<(Store, Data)>) -> Completion<T> {
    match done {
        Completion::Next((s, x)) => match leave(exit, x, s.history) {
            Some(s) => Completion::Left(s),
            None => Completion::Stuck,
        },
        done => abrupt(done),
    }
}

// `values` holds the value of each binding in `scope`.
pub open spec fn eval(e: Expr, scope: Seq<Name>, s: Store, world: World) -> Completion<(Store, Data)>
    decreases e
{
    match e {
        Expr::Local(id) => match position(scope, Name::Local(id)) {
            Some(i) => Completion::Next((s, s.values[i])),
            None => Completion::Stuck,
        },
        Expr::Atom(leaf) => Completion::Next((s, Value::Atom(leaf))),
        Expr::Function(code) => Completion::Next((s, bare(code, Leaf::Function(code)))),
        Expr::Operate(Operator::Call(_) | Operator::Apply, _) => Completion::Stuck,
        Expr::Invoke(fields, handler) => match row(*fields, scope, s, world) {
            Completion::Next((before, args)) => match dispatch(Operator::Apply, args, before, world) {
                Some((after, Ok(value))) => Completion::Next((after, value)),
                Some((after, Err(error))) => match handler {
                    None => finish(Exit::Throw, Completion::Next((after, error))),
                    Some(catch) => match eval(*catch.body, scope.push(Name::Local(catch.binding)), after.push(error), world) {
                        Completion::Next((s, result)) => Completion::Next((s.pop(), result)),
                        done => done,
                    },
                },
                None => Completion::Stuck,
            },
            done => done,
        },
        Expr::Operate(operator, fields) => match row(*fields, scope, s, world) {
            Completion::Next((s, x)) => resume(operate(operator, x, s, world)),
            done => done,
        },
        Expr::Cell(id, fields) => match row(*fields, scope, s, world) {
            Completion::Next((s, x)) => resume(create(id, position(scope, Name::Cell(id)), x, s, world)),
            done => done,
        },
        Expr::Assign(id, e) => match (position(scope, Name::Local(id)), eval(*e, scope, s, world)) {
            (Some(i), Completion::Next((s, x))) => Completion::Next((s.set(i, x), x)),
            (Some(_), done) => done,
            _ => Completion::Stuck,
        },
        Expr::Let(id, e, body) => match eval(*e, scope, s, world) {
            Completion::Next((s, x)) => match eval(*body, scope.push(Name::Local(id)), s.push(x), world) {
                Completion::Next((s, result)) => Completion::Next((s.pop(), result)),
                done => done,
            },
            done => done,
        },
        Expr::Conditional(test, a, b) => match eval(*test, scope, s, world) {
            Completion::Next((s, x)) =>
                if truth(x, world) { eval(*a, scope, s, world) } else { eval(*b, scope, s, world) },
            done => done,
        },
        Expr::Throw(e) => finish(Exit::Throw, eval(*e, scope, s, world)),
        Expr::Unsupported => Completion::Stuck,
    }
}

// Operands are evaluated from left to right.
pub open spec fn row(fields: Fields, scope: Seq<Name>, s: Store, world: World) -> Completion<(Store, Data)>
    decreases fields
{
    match fields {
        Fields::End => Completion::Next((s, Value::End)),
        Fields::Field(name, e, rest) => match eval(*e, scope, s, world) {
            Completion::Next((s, x)) => match row(*rest, scope, s, world) {
                Completion::Next((s, others)) => Completion::Next((s, field(name, x, others))),
                done => done,
            },
            done => done,
        },
    }
}

// Whether a loop with this label starts in the block.
pub open spec fn contains(block: Block, label: usize) -> bool
    decreases block
{
    match block {
        Block::End | Block::Return(_) | Block::Break(_) | Block::Unsupported => false,
        Block::Let(_, _, rest) | Block::Evaluate(_, rest) => contains(*rest, label),
        Block::If(_, a, b, rest) => contains(*a, label) || contains(*b, label) || contains(*rest, label),
        Block::Labeled(_, body, rest) => contains(*body, label) || contains(*rest, label),
        Block::Repeat(other, body) => other == label || contains(*body, label),
    }
}

// The binding of a declaration ends with the block, but a loop that runs again keeps it.
pub open spec fn close(done: Completion<Store>) -> Completion<Store> {
    match done {
        Completion::Next(s) => Completion::Next(s.pop()),
        Completion::Broke(label, s) => Completion::Broke(label, s.pop()),
        done => done,
    }
}

// A jump out of the block with this name goes on after it.
pub open spec fn caught(name: usize, done: Completion<Store>) -> Completion<Store> {
    match done { Completion::Broke(label, s) if label == name => Completion::Next(s), done => done }
}

// Run a block from its start, or from the start of a loop in it. The store then holds the
// bindings of every block around that loop. An execution stops when a loop runs again.
pub open spec fn exec(block: Block, from: Option<usize>, scope: Seq<Name>, s: Store, world: World) -> Completion<Store>
    decreases block
{
    match (block, from) {
        (Block::Let(id, e, rest), None) => match eval(*e, scope, s, world) {
            Completion::Next((s, x)) => close(exec(*rest, None, scope.push(Name::Local(id)), s.push(x), world)),
            done => abrupt(done),
        },
        (Block::Let(id, _, rest), Some(_)) => close(exec(*rest, from, scope.push(Name::Local(id)), s, world)),
        (Block::Evaluate(e, rest), None) => match eval(*e, scope, s, world) {
            Completion::Next((s, _)) => exec(*rest, None, scope, s, world),
            done => abrupt(done),
        },
        (Block::Evaluate(_, rest), Some(_)) => exec(*rest, from, scope, s, world),
        (Block::If(test, a, b, rest), None) => match eval(*test, scope, s, world) {
            Completion::Next((s, x)) => match if truth(x, world) { exec(*a, None, scope, s, world) }
                else { exec(*b, None, scope, s, world) } {
                Completion::Next(s) => exec(*rest, None, scope, s, world),
                done => done,
            },
            done => abrupt(done),
        },
        (Block::If(_, a, b, rest), Some(label)) => if !contains(*a, label) && !contains(*b, label) {
            exec(*rest, from, scope, s, world)
        } else {
            match if contains(*a, label) { exec(*a, from, scope, s, world) } else { exec(*b, from, scope, s, world) } {
                Completion::Next(s) => exec(*rest, None, scope, s, world),
                done => done,
            }
        },
        (Block::Labeled(name, body, rest), _) => if from matches Some(label) && !contains(*body, label) {
            exec(*rest, from, scope, s, world)
        } else {
            match caught(name, exec(*body, from, scope, s, world)) {
                Completion::Next(s) => exec(*rest, None, scope, s, world),
                done => done,
            }
        },
        (Block::Repeat(label, body), _) => match exec(*body, if from == Some(label) { None } else { from }, scope, s, world) {
            Completion::Next(s) => Completion::Again(label, s),
            done => done,
        },
        (Block::End, None) => Completion::Next(s),
        (Block::Return(e), None) => finish(Exit::Return, eval(*e, scope, s, world)),
        (Block::Break(label), None) => Completion::Broke(label, s),
        (Block::End | Block::Return(_) | Block::Break(_), Some(_)) | (Block::Unsupported, _) => Completion::Stuck,
    }
}

pub open spec fn locals(ids: Seq<usize>) -> Seq<Name> {
    ids.map_values(|id: usize| Name::Local(id))
}

pub open spec fn scope(h: Hir) -> Seq<Name> {
    cells(h.private@) + locals(h.captures@ + h.params@)
}

pub open spec fn entry(h: Hir, c: Context) -> Store {
    let inputs = Seq::new((h.captures.len() + h.params.len()) as nat, |i: int| (c.inputs)(i));
    Store { values: reserved(h.private@) + inputs, history: c.before }
}

// The function after a number of rounds that each ended with a loop that runs again, and one
// more round. A function that never leaves runs a loop again after every number of rounds.
pub open spec fn turn(h: Hir, c: Context, n: nat) -> Completion<Store>
    decreases n
{
    if n == 0 { exec(h.body, None, scope(h), entry(h, c), c.world) } else {
        match turn(h, c, (n - 1) as nat) {
            Completion::Again(label, s) => exec(h.body, Some(label), scope(h), s, c.world),
            done => done,
        }
    }
}

// The paths in `left` returned or threw, either earlier or in this step.
spec fn leaves<T>(done: Completion<T>, here: bool, left: State, g: Terms, earlier: State, old: Terms, c: Context) -> bool {
    left.reached(g, c) ==> earlier.reached(old, c) && left.at(g, c) == earlier.at(old, c)
        || here && done == Completion::<T>::Left(left.at(g, c))
}

// The symbolic states follow the semantics on every path that reaches them.
fn evaluate(e: &Expr, scope: &mut Vec<Name>, s: &mut State, left: &mut State, g: &mut Terms) -> (out: Result<Term, Stop>)
    requires
        old(g).valid(), old(s).known(*old(g)), old(left).known(*old(g)),
        old(scope).len() == old(s).values.len(), old(left).values.len() == 2,
    ensures
        final(g).extends(*old(g)),
        out matches Ok(v) ==> {
            &&& final(s).known(*final(g)) && v < final(g).count()
            &&& final(left).known(*final(g)) && final(left).values.len() == 2
            &&& final(scope)@ == old(scope)@ && final(s).values.len() == old(s).values.len()
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(s).reached(*final(g), c) ==>
                old(s).reached(*old(g), c) && eval(*e, old(scope)@, old(s).at(*old(g), c), c.world)
                    == Completion::Next((final(s).at(*final(g), c), final(g).value(v, c)))
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(left).reached(*final(g), c) ==>
                leaves(eval(*e, old(scope)@, old(s).at(*old(g), c), c.world), old(s).reached(*old(g), c),
                    *final(left), *final(g), *old(left), *old(g), c)
        },
    decreases e, 1int
{
    hide(operate);
    hide(dispatch);
    hide(create);
    hide(leave);
    hide(truth);
    match e {
        Expr::Local(id) => {
            let i = find(scope, Name::Local(*id)).ok_or(Stop::Unsupported)?;
            Ok(s.values[i])
        },
        Expr::Atom(leaf) => g.atom(*leaf),
        Expr::Function(code) => g.bare(*code, Leaf::Function(*code)),
        Expr::Operate(Operator::Call(_) | Operator::Apply, _) => Err(Stop::Unsupported),
        Expr::Invoke(..) => invoke(e, scope, s, left, g),
        Expr::Operate(operator, fields) => {
            let x = operands(fields, scope, s, left, g)?;
            s.operate(g, *operator, x)
        },
        Expr::Cell(id, fields) => {
            let x = operands(fields, scope, s, left, g)?;
            s.create(g, *id, find(scope, Name::Cell(*id)), x)
        },
        Expr::Assign(id, e) => {
            let i = find(scope, Name::Local(*id)).ok_or(Stop::Unsupported)?;
            let x = evaluate(e, scope, s, left, g)?;
            s.set(i, x);
            Ok(x)
        },
        Expr::Let(id, e, body) => {
            let x = evaluate(e, scope, s, left, g)?;
            scope.push(Name::Local(*id));
            s.push(x);
            let result = evaluate(body, scope, s, left, g)?;
            scope.pop();
            s.pop();
            Ok(result)
        },
        Expr::Conditional(test, a, b) => {
            let x = evaluate(test, scope, s, left, g)?;
            let ghost (tested, before) = (*g, *s);
            let (mut yes, mut no) = s.fork(g, x)?;
            let a = evaluate(a, scope, &mut yes, left, g)?;
            let ghost middle = *g;
            let b = evaluate(b, scope, &mut no, left, g)?;
            let ghost table = *g;
            let (joined, result) = yes.select(g, a, no, b)?;
            *s = joined;
            proof {
                assert forall|c: Context| admits(old(g).facts, c) && #[trigger] s.reached(*g, c) implies
                    before.reached(tested, c) by {
                    assert(yes.reached(table, c) || no.reached(table, c));
                    assert(yes.reached(middle, c) == yes.reached(table, c));
                }
            }
            Ok(result)
        },
        Expr::Throw(e) => {
            let x = evaluate(e, scope, s, left, g)?;
            depart(Exit::Throw, x, s, left, g)?;
            Ok(END)
        },
        Expr::Unsupported => Err(Stop::Unsupported),
    }
}

fn invoke(e: &Expr, scope: &mut Vec<Name>, s: &mut State, left: &mut State, g: &mut Terms) -> (out: Result<Term, Stop>)
    requires
        old(g).valid(), old(s).known(*old(g)), old(left).known(*old(g)),
        old(scope).len() == old(s).values.len(), old(left).values.len() == 2,
    ensures
        final(g).extends(*old(g)),
        out matches Ok(v) ==> {
            &&& final(s).known(*final(g)) && v < final(g).count()
            &&& final(left).known(*final(g)) && final(left).values.len() == 2
            &&& final(scope)@ == old(scope)@ && final(s).values.len() == old(s).values.len()
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(s).reached(*final(g), c) ==>
                old(s).reached(*old(g), c) && eval(*e, old(scope)@, old(s).at(*old(g), c), c.world)
                    == Completion::Next((final(s).at(*final(g), c), final(g).value(v, c)))
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(left).reached(*final(g), c) ==>
                leaves(eval(*e, old(scope)@, old(s).at(*old(g), c), c.world), old(s).reached(*old(g), c),
                    *final(left), *final(g), *old(left), *old(g), c)
        },
    decreases e, 0int
{
    hide(dispatch);
    hide(leave);
    let Expr::Invoke(fields, handler) = e else { return Err(Stop::Unsupported); };
    let args = operands(fields, scope, s, left, g)?;
    let ghost (ready, prior, table) = (*s, *left, *g);
    let (value, mut caught, error) = s.invoke(g, Operator::Apply, args)?;
    if let Some(catch) = handler {
        let ghost (thrown, fork) = (caught, *g);
        scope.push(Name::Local(catch.binding));
        caught.push(error);
        let ghost entered = caught;
        let fallback = evaluate(&catch.body, scope, &mut caught, left, g)?;
        let ghost handled = caught;
        scope.pop();
        caught.pop();
        let ghost middle = *g;
        assert forall|c: Context| admits(old(g).facts, c) && #[trigger] left.reached(middle, c) implies
            leaves(eval(*e, old(scope)@, old(s).at(*old(g), c), c.world), old(s).reached(*old(g), c),
                    *left, middle, *old(left), *old(g), c) by {
            if prior.reached(fork, c) {
                assert(prior.reached(table, c));
                assert(prior.at(table, c) == prior.at(fork, c));
            }
            if entered.reached(fork, c) {
                assert(thrown.reached(fork, c));
                assert(ready.reached(table, c));
                assert(entered.at(fork, c) == thrown.at(fork, c).push(fork.value(error, c)));
            }
        }
        let mut normal = State::nowhere(0);
        std::mem::swap(s, &mut normal);
        let (joined, result) = normal.select(g, value, caught, fallback)?;
        *s = joined;
        assert forall|c: Context| admits(old(g).facts, c) && #[trigger] s.reached(*g, c) implies
            ready.reached(table, c) && eval(*e, old(scope)@, old(s).at(*old(g), c), c.world)
                == Completion::Next((s.at(*g, c), g.value(result, c))) by {
            assert(normal.reached(middle, c) || caught.reached(middle, c));
            if normal.reached(middle, c) {
                assert(normal.reached(fork, c));
            } else {
                assert(handled.reached(middle, c));
                assert(entered.reached(fork, c));
                assert(thrown.reached(fork, c));
                assert(entered.at(fork, c) == thrown.at(fork, c).push(fork.value(error, c)));
                assert(caught.at(middle, c) == handled.at(middle, c).pop());
            }
        }
        Ok(result)
    } else {
        depart(Exit::Throw, error, &mut caught, left, g)?;
        Ok(value)
    }
}

fn operands(fields: &Fields, scope: &mut Vec<Name>, s: &mut State, left: &mut State, g: &mut Terms)
    -> (out: Result<Term, Stop>)
    requires
        old(g).valid(), old(s).known(*old(g)), old(left).known(*old(g)),
        old(scope).len() == old(s).values.len(), old(left).values.len() == 2,
    ensures
        final(g).extends(*old(g)),
        out matches Ok(v) ==> {
            &&& final(s).known(*final(g)) && v < final(g).count()
            &&& final(left).known(*final(g)) && final(left).values.len() == 2
            &&& final(scope)@ == old(scope)@ && final(s).values.len() == old(s).values.len()
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(s).reached(*final(g), c) ==>
                old(s).reached(*old(g), c) && row(*fields, old(scope)@, old(s).at(*old(g), c), c.world)
                    == Completion::Next((final(s).at(*final(g), c), final(g).value(v, c)))
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(left).reached(*final(g), c) ==>
                leaves(row(*fields, old(scope)@, old(s).at(*old(g), c), c.world), old(s).reached(*old(g), c),
                    *final(left), *final(g), *old(left), *old(g), c)
        },
    decreases fields
{
    match fields {
        Fields::End => Ok(END),
        Fields::Field(name, e, rest) => {
            let x = evaluate(e, scope, s, left, g)?;
            let x = g.restrict(x, s.live)?;
            let others = operands(rest, scope, s, left, g)?;
            g.field(*name, x, others)
        },
    }
}

#[derive(Clone, Copy)]
pub enum Way {
    Broke(usize),
    Again(usize),
}

// The paths on which control jumps to another part of the function.
pub struct Path {
    pub way: Way,
    pub state: State,
}

impl Path {
    pub open spec fn completion(self, g: Terms, c: Context) -> Completion<Store> {
        match self.way {
            Way::Broke(label) => Completion::Broke(label, self.state.at(g, c)),
            Way::Again(label) => Completion::Again(label, self.state.at(g, c)),
        }
    }
}

pub open spec fn mapped(paths: Seq<Path>, g: Terms) -> bool {
    forall|i: int| 0 <= i < paths.len() ==> (#[trigger] paths[i]).state.known(g)
}

// Whether every `Broke` leaves as many values as the block has names.
spec fn leveled(paths: Seq<Path>, width: int) -> bool {
    forall|i: int| 0 <= i < paths.len() && (#[trigger] paths[i]).way is Broke ==> paths[i].state.values.len() == width
}

// Whether the paths that are reached tell how an execution completes.
pub open spec fn tells(paths: Seq<Path>, g: Terms, c: Context, here: bool, done: Completion<Store>) -> bool {
    forall|i: int| 0 <= i < paths.len() && (#[trigger] paths[i]).state.reached(g, c) ==>
        here && done == paths[i].completion(g, c)
}

pub proof fn still_tells(paths: Seq<Path>, g: Terms, old: Terms)
    requires g.extends(old), mapped(paths, old)
    ensures
        mapped(paths, g),
        forall|c: Context, here: bool, done: Completion<Store>|
            #[trigger] tells(paths, old, c, here, done) ==> tells(paths, g, c, here, done),
{
    assert forall|c: Context, here: bool, done: Completion<Store>| #[trigger] tells(paths, old, c, here, done) implies
        tells(paths, g, c, here, done) by {
        assert forall|i: int| 0 <= i < paths.len() && (#[trigger] paths[i]).state.reached(g, c) implies
            here && done == paths[i].completion(g, c) by {
            assert(paths[i].state.reached(old, c));
        }
    }
}

// Close a declaration on the paths that leave its block.
fn close_paths(paths: Vec<Path>, Ghost(g): Ghost<Terms>, width: usize) -> (out: Vec<Path>)
    requires g.valid(), mapped(paths@, g), leveled(paths@, width as int), width > 0
    ensures
        mapped(out@, g), leveled(out@, width - 1),
        forall|c: Context, here: bool, done: Completion<Store>|
            #[trigger] tells(paths@, g, c, here, done) ==> tells(out@, g, c, here, close(done)),
{
    let ghost all = paths@;
    let mut paths = paths;
    let mut out: Vec<Path> = Vec::new();
    while let Some(mut path) = paths.pop()
        invariant
            g.valid(), width > 0, mapped(all, g), leveled(all, width as int), mapped(out@, g), leveled(out@, width - 1),
            paths.len() <= all.len(), paths@ == all.take(paths.len() as int),
            forall|c: Context, here: bool, done: Completion<Store>|
                #[trigger] tells(all, g, c, here, done) ==> tells(out@, g, c, here, close(done)),
        ensures paths.len() == 0
        decreases paths.len()
    {
        let ghost (k, closed) = (paths.len() as int, out@);
        assert(path == all[k]);
        assert(paths@ =~= all.take(k));
        if let Way::Broke(_) = path.way { path.state.pop(); }
        let ghost last = path;
        out.push(path);
        assert forall|c: Context, here: bool, done: Completion<Store>| #[trigger] tells(all, g, c, here, done) implies
            tells(out@, g, c, here, close(done)) by {
            assert forall|i: int| 0 <= i < out.len() && (#[trigger] out[i]).state.reached(g, c) implies
                here && close(done) == out[i].completion(g, c) by {
                if i < closed.len() { assert(out[i] == closed[i]); }
                else {
                    assert(all[k].state.reached(g, c));
                    assert(all[k].completion(g, c) == done);
                    assert(last.state.at(g, c) == (if last.way is Broke { all[k].state.at(g, c).pop() } else { all[k].state.at(g, c) }));
                }
            }
        }
    }
    out
}

// Join the paths that leave this block with those that reach its end.
fn catch(name: usize, next: State, paths: Vec<Path>, g: &mut Terms) -> (out: Result<(State, Vec<Path>), Stop>)
    requires old(g).valid(), next.known(*old(g)), mapped(paths@, *old(g)), leveled(paths@, next.values.len() as int)
    ensures
        final(g).extends(*old(g)),
        out matches Ok((joined, others)) ==> {
            &&& joined.known(*final(g)) && joined.values.len() == next.values.len()
            &&& mapped(others@, *final(g)) && leveled(others@, next.values.len() as int)
            &&& forall|c: Context, here: bool, done: Completion<Store>| #[trigger] tells(paths@, *old(g), c, here, done)
                && (next.reached(*old(g), c) ==> here && done == Completion::Next(next.at(*old(g), c))) ==> {
                    &&& joined.reached(*final(g), c) ==> here && caught(name, done) == Completion::Next(joined.at(*final(g), c))
                    &&& tells(others@, *final(g), c, here, caught(name, done))
                }
        },
{
    let ghost (all, table, first) = (paths@, *g, next);
    let mut joined = next;
    let mut others: Vec<Path> = Vec::new();
    let mut paths = paths;
    while let Some(path) = paths.pop()
        invariant
            table == *old(g), g.extends(table), first == next, joined.known(*g), joined.values.len() == first.values.len(),
            mapped(all, table), leveled(all, first.values.len() as int), first.known(table),
            paths.len() <= all.len(), paths@ == all.take(paths.len() as int),
            mapped(others@, *g), leveled(others@, first.values.len() as int),
            forall|c: Context, here: bool, done: Completion<Store>| #[trigger] tells(all, table, c, here, done)
                && (first.reached(table, c) ==> here && done == Completion::Next(first.at(table, c))) ==> {
                    &&& joined.reached(*g, c) ==> here && caught(name, done) == Completion::Next(joined.at(*g, c))
                    &&& tells(others@, *g, c, here, caught(name, done))
                },
        ensures paths.len() == 0
        decreases paths.len()
    {
        let ghost (earlier, before, k) = (*g, joined, paths.len() as int);
        assert(path == all[k]);
        assert(paths@ =~= all.take(k));
        let ends = match path.way { Way::Broke(label) => label == name, Way::Again(_) => false };
        if ends {
            joined = joined.join(g, &path.state)?;
            proof { still_tells(others@, *g, earlier); }
            assert forall|c: Context, here: bool, done: Completion<Store>| #[trigger] tells(all, table, c, here, done)
                && (first.reached(table, c) ==> here && done == Completion::Next(first.at(table, c)))
                && joined.reached(*g, c) implies here && caught(name, done) == Completion::Next(joined.at(*g, c)) by {
                if all[k].state.reached(table, c) { assert(done == all[k].completion(table, c)); }
                assert(joined.reached(*g, c) == (before.reached(earlier, c) || path.state.reached(earlier, c)));
            }
        } else {
            let ghost kept = others@;
            others.push(path);
            assert forall|c: Context, here: bool, done: Completion<Store>| #[trigger] tells(all, table, c, here, done)
                && tells(kept, *g, c, here, caught(name, done)) implies tells(others@, *g, c, here, caught(name, done)) by {
                assert forall|i: int| 0 <= i < others.len() && (#[trigger] others[i]).state.reached(*g, c) implies
                    here && caught(name, done) == others[i].completion(*g, c) by {
                    if i < kept.len() { assert(others[i] == kept[i]); }
                    else { assert(all[k].state.reached(table, c)); }
                }
            }
        }
    }
    Ok((joined, others))
}

fn holds_loop(block: &Block, label: usize) -> (yes: bool)
    ensures yes == contains(*block, label)
    decreases block
{
    match block {
        Block::End | Block::Return(_) | Block::Break(_) | Block::Unsupported => false,
        Block::Let(_, _, rest) | Block::Evaluate(_, rest) => holds_loop(rest, label),
        Block::If(_, a, b, rest) => holds_loop(a, label) || holds_loop(b, label) || holds_loop(rest, label),
        Block::Labeled(_, body, rest) => holds_loop(body, label) || holds_loop(rest, label),
        Block::Repeat(other, body) => *other == label || holds_loop(body, label),
    }
}

// Run what follows a block on the paths that reach its end.
fn proceed(rest: &Block, scope: &mut Vec<Name>, s: State, mut paths: Vec<Path>, left: &mut State, g: &mut Terms)
    -> (out: Result<(State, Vec<Path>), Stop>)
    requires
        old(g).valid(), s.known(*old(g)), old(left).known(*old(g)), old(left).values.len() == 2,
        old(scope).len() == s.values.len(), mapped(paths@, *old(g)), leveled(paths@, old(scope).len() as int),
    ensures
        final(g).extends(*old(g)),
        out matches Ok((next, all)) ==> {
            &&& next.known(*final(g)) && next.values.len() == old(scope).len()
            &&& mapped(all@, *final(g)) && leveled(all@, old(scope).len() as int)
            &&& final(left).known(*final(g)) && final(left).values.len() == 2
            &&& final(scope)@ == old(scope)@
            &&& forall|c: Context, here: bool, done: Completion<Store>| admits(old(g).facts, c)
                && #[trigger] tells(paths@, *old(g), c, here, done)
                && (s.reached(*old(g), c) ==> here && done == Completion::Next(s.at(*old(g), c))) ==> {
                    let after = then(done, *rest, old(scope)@, c.world);
                    &&& next.reached(*final(g), c) ==> here && after == Completion::Next(next.at(*final(g), c))
                    &&& tells(all@, *final(g), c, here, after)
                    &&& leaves(after, here, *final(left), *final(g), *old(left), *old(g), c)
                }
        },
    decreases rest, 3int
{
    let ghost (before, table) = (paths@, *g);
    let (next, mut more) = follow(rest, None, scope, s, left, g)?;
    let ghost added = more@;
    paths.append(&mut more);
    proof { still_tells(before, *g, table); }
    assert forall|i: int| 0 <= i < paths.len() implies #[trigger] paths[i] == (if i < before.len() { before[i] }
        else { added[i - before.len()] }) by {}
    Ok((next, paths))
}

spec fn then(done: Completion<Store>, rest: Block, scope: Seq<Name>, world: World) -> Completion<Store> {
    match done { Completion::Next(s) => exec(rest, None, scope, s, world), done => done }
}

// What `follow` is given, and what it tells about a block.
spec fn ready(from: Option<usize>, scope: Seq<Name>, s: State, left: State, g: Terms) -> bool {
    &&& g.valid() && s.known(g) && left.known(g) && left.values.len() == 2
    &&& from is None ==> scope.len() == s.values.len()
}

spec fn followed(block: Block, from: Option<usize>, scope: Seq<Name>, s: State, earlier: State, old: Terms,
    next: State, paths: Seq<Path>, left: State, g: Terms) -> bool {
    &&& next.known(g) && next.values.len() == scope.len()
    &&& mapped(paths, g) && leveled(paths, scope.len() as int)
    &&& left.known(g) && left.values.len() == 2
    &&& forall|c: Context| #[trigger] admits(old.facts, c) ==> {
        let done = exec(block, from, scope, s.at(old, c), c.world);
        &&& next.reached(g, c) ==> s.reached(old, c) && done == Completion::Next(next.at(g, c))
        &&& tells(paths, g, c, s.reached(old, c), done)
        &&& leaves(done, s.reached(old, c), left, g, earlier, old, c)
    }
}

fn follow(block: &Block, from: Option<usize>, scope: &mut Vec<Name>, mut s: State, left: &mut State, g: &mut Terms)
    -> (out: Result<(State, Vec<Path>), Stop>)
    requires ready(from, old(scope)@, s, *old(left), *old(g))
    ensures
        final(g).extends(*old(g)), final(scope)@ == old(scope)@ || out is Err,
        out matches Ok((next, paths)) ==> followed(*block, from, old(scope)@, s, *old(left), *old(g),
            next, paths@, *final(left), *final(g)),
    decreases block, 2int
{
    hide(eval);
    hide(leave);
    if s.live == FALSE { return Ok((State::nowhere(scope.len()), Vec::new())); }
    match block {
        Block::Let(..) => declare(block, from, scope, s, left, g),
        Block::Evaluate(e, rest) => {
            if from.is_none() { evaluate(e, scope, &mut s, left, g)?; }
            follow(rest, from, scope, s, left, g)
        },
        Block::If(..) => branch(block, from, scope, s, left, g),
        Block::Labeled(name, body, rest) => {
            if let Some(label) = from {
                if !holds_loop(body, label) { return follow(rest, from, scope, s, left, g); }
            }
            let (next, paths) = follow(body, from, scope, s, left, g)?;
            let (next, paths) = catch(*name, next, paths, g)?;
            proceed(rest, scope, next, paths, left, g)
        },
        Block::Repeat(label, body) => {
            let inner = if from == Some(*label) { None } else { from };
            if inner.is_none() && scope.len() != s.values.len() { return Err(Stop::Unsupported); }
            let (next, mut paths) = follow(body, inner, scope, s, left, g)?;
            let ghost before = paths@;
            paths.push(Path { way: Way::Again(*label), state: next });
            assert forall|i: int| 0 <= i < before.len() implies #[trigger] paths[i] == before[i] by {}
            Ok((State::nowhere(scope.len()), paths))
        },
        _ if from.is_some() => Err(Stop::Unsupported),
        Block::End => Ok((s, Vec::new())),
        Block::Break(label) => Ok((State::nowhere(scope.len()), vec![Path { way: Way::Broke(*label), state: s }])),
        Block::Return(e) => {
            let x = evaluate(e, scope, &mut s, left, g)?;
            depart(Exit::Return, x, &mut s, left, g)?;
            Ok((s, Vec::new()))
        },
        Block::Unsupported => Err(Stop::Unsupported),
    }
}

fn declare(block: &Block, from: Option<usize>, scope: &mut Vec<Name>, mut s: State, left: &mut State, g: &mut Terms)
    -> (out: Result<(State, Vec<Path>), Stop>)
    requires ready(from, old(scope)@, s, *old(left), *old(g))
    ensures
        final(g).extends(*old(g)), final(scope)@ == old(scope)@ || out is Err,
        out matches Ok((next, paths)) ==> followed(*block, from, old(scope)@, s, *old(left), *old(g),
            next, paths@, *final(left), *final(g)),
    decreases block, 0int
{
    hide(eval);
    let Block::Let(id, e, rest) = block else { return Err(Stop::Unsupported); };
    if from.is_none() {
        let x = evaluate(e, scope, &mut s, left, g)?;
        s.push(x);
    }
    scope.push(Name::Local(*id));
    let (mut next, paths) = follow(rest, from, scope, s, left, g)?;
    scope.pop();
    next.pop();
    Ok((next, close_paths(paths, Ghost(*g), scope.len() + 1)))
}

spec fn selected(block: Block, scope: Seq<Name>, s: Store, world: World) -> Completion<Store> {
    match block {
        Block::If(test, a, b, _) => match eval(*test, scope, s, world) {
            Completion::Next((s, x)) =>
                if truth(x, world) { exec(*a, None, scope, s, world) } else { exec(*b, None, scope, s, world) },
            done => abrupt(done),
        },
        _ => Completion::Stuck,
    }
}

// Run the arm that the test selects.
fn select(block: &Block, scope: &mut Vec<Name>, mut s: State, left: &mut State, g: &mut Terms)
    -> (out: Result<(State, Vec<Path>), Stop>)
    requires ready(None, old(scope)@, s, *old(left), *old(g))
    ensures
        final(g).extends(*old(g)), final(scope)@ == old(scope)@ || out is Err,
        out matches Ok((next, paths)) ==> {
            &&& next.known(*final(g)) && next.values.len() == old(scope).len()
            &&& mapped(paths@, *final(g)) && leveled(paths@, old(scope).len() as int)
            &&& final(left).known(*final(g)) && final(left).values.len() == 2
            &&& forall|c: Context| #[trigger] admits(old(g).facts, c) ==> {
                let here = s.reached(*old(g), c);
                let done = selected(*block, old(scope)@, s.at(*old(g), c), c.world);
                &&& next.reached(*final(g), c) ==> here && done == Completion::Next(next.at(*final(g), c))
                &&& tells(paths@, *final(g), c, here, done)
                &&& leaves(done, here, *final(left), *final(g), *old(left), *old(g), c)
            }
        },
    decreases block, 0int
{
    hide(eval);
    hide(truth);
    hide(exec);
    let Block::If(test, a, b, _) = block else { return Err(Stop::Unsupported); };
    let x = evaluate(test, scope, &mut s, left, g)?;
    let (yes, no) = s.fork(g, x)?;
    let (yes, mut paths) = follow(a, None, scope, yes, left, g)?;
    let ghost (middle, before) = (*g, paths@);
    let (no, mut others) = follow(b, None, scope, no, left, g)?;
    let ghost added = others@;
    proof { still_tells(before, *g, middle); }
    paths.append(&mut others);
    assert forall|i: int| 0 <= i < paths.len() implies #[trigger] paths[i] == (if i < before.len() { before[i] }
        else { added[i - before.len()] }) by {}
    Ok((yes.join(g, &no)?, paths))
}

fn branch(block: &Block, from: Option<usize>, scope: &mut Vec<Name>, s: State, left: &mut State, g: &mut Terms)
    -> (out: Result<(State, Vec<Path>), Stop>)
    requires ready(from, old(scope)@, s, *old(left), *old(g))
    ensures
        final(g).extends(*old(g)), final(scope)@ == old(scope)@ || out is Err,
        out matches Ok((next, paths)) ==> followed(*block, from, old(scope)@, s, *old(left), *old(g),
            next, paths@, *final(left), *final(g)),
    decreases block, 1int
{
    hide(eval);
    hide(truth);
    let Block::If(_, a, b, rest) = block else { return Err(Stop::Unsupported); };
    let (next, paths) = match from {
        Some(label) if holds_loop(a, label) => follow(a, from, scope, s, left, g)?,
        Some(label) if holds_loop(b, label) => follow(b, from, scope, s, left, g)?,
        Some(_) => return follow(rest, from, scope, s, left, g),
        None => select(block, scope, s, left, g)?,
    };
    proceed(rest, scope, next, paths, left, g)
}

fn depart(exit: Exit, x: Term, s: &mut State, left: &mut State, g: &mut Terms) -> (out: Result<(), Stop>)
    requires
        old(g).valid(), old(s).known(*old(g)), old(left).known(*old(g)), old(left).values.len() == 2,
        x < old(g).count(),
    ensures
        final(g).extends(*old(g)),
        out is Ok ==> {
            &&& final(s).known(*final(g)) && final(s).values.len() == old(s).values.len() && final(s).live == FALSE
            &&& final(left).known(*final(g)) && final(left).values.len() == 2
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(left).reached(*final(g), c) ==>
                old(left).reached(*old(g), c) && final(left).at(*final(g), c) == old(left).at(*old(g), c)
                || old(s).reached(*old(g), c) && leave(exit, old(g).value(x, c), old(s).at(*old(g), c).history)
                    == Some(final(left).at(*final(g), c))
        },
{
    hide(leave);
    *left = s.leave(g, exit, x)?.join(g, left)?;
    s.live = FALSE;
    Ok(())
}

// What a round starts with, either at the entry or at a loop.
pub open spec fn opening(h: Hir, from: Option<&Cut>, c: Context) -> (Option<usize>, Store) {
    match from { Some(cut) => (Some(cut.label), fills(cut.store@, c)), None => (None, entry(h, c)) }
}

pub open spec fn round(h: Hir, from: Option<&Cut>, c: Context) -> Completion<Store> {
    let (label, s) = opening(h, from, c);
    exec(h.body, label, scope(h), s, c.world)
}

fn open(h: &Hir, from: Option<&Cut>, g: &mut Terms) -> (out: Result<(Vec<Name>, State), Stop>)
    requires old(g).valid()
    ensures
        final(g).extends(*old(g)),
        out matches Ok((names, s)) ==> {
            &&& names@ == scope(*h) && s.known(*final(g)) && s.live == TRUE
            &&& from is None ==> names.len() == s.values.len()
            &&& forall|c: Context| #[trigger] admits(old(g).facts, c) ==> s.at(*final(g), c) == opening(*h, from, c).1
        },
{
    let (mut scope, mut s) = State::enter(g, &h.private)?;
    let Some(inputs) = h.captures.len().checked_add(h.params.len()) else { return Err(Stop::Unsupported); };
    for i in 0..inputs
        invariant
            inputs == h.captures.len() + h.params.len(),
            g.valid(), g.extends(*old(g)), s.known(*g), s.values.len() == h.private.len() + i, s.live == TRUE,
            scope@ == cells(h.private@) + locals((h.captures@ + h.params@).take(i as int)),
            forall|c: Context| #[trigger] admits(old(g).facts, c) ==> s.at(*g, c) == (Store {
                values: reserved(h.private@) + Seq::new(i as nat, |k: int| (c.inputs)(k)), history: c.before }),
    {
        let ghost (before, earlier) = (s, scope@);
        let id = if i < h.captures.len() { h.captures[i] } else { h.params[i - h.captures.len()] };
        scope.push(Name::Local(id));
        let x = g.input(i)?;
        s.push(x);
        proof {
            let ids = h.captures@ + h.params@;
            assert(id == ids[i as int]);
            assert(scope@ =~= cells(h.private@) + locals(ids.take(i + 1)));
            assert forall|c: Context| #[trigger] admits(old(g).facts, c) implies s.at(*g, c) == (Store {
                values: reserved(h.private@) + Seq::new((i + 1) as nat, |k: int| (c.inputs)(k)), history: c.before }) by {
                assert(s.at(*g, c) == before.at(*g, c).push(g.value(x, c)));
                assert(s.at(*g, c).values =~= reserved(h.private@) + Seq::new((i + 1) as nat, |k: int| (c.inputs)(k)));
            }
        }
    }
    assert((h.captures@ + h.params@).take(inputs as int) =~= h.captures@ + h.params@);
    if let Some(cut) = from {
        let row = g.carried(cut.carried.len())?;
        let ghost table = *g;
        s = State::fill(g, &cut.store, &row)?;
        assert forall|c: Context| #[trigger] admits(old(g).facts, c) implies s.at(*g, c) == opening(*h, from, c).1 by {
            assert(drawn(table, row@, c, c));
        }
    } else {
        assert forall|c: Context| #[trigger] admits(old(g).facts, c) implies s.at(*g, c) == opening(*h, from, c).1 by {
            assert(s.at(*g, c).values =~= entry(*h, c).values);
        }
    }
    Ok((scope, s))
}

// The paths on which the function leaves, and those on which a loop runs again.
pub fn execute(h: &Hir, from: Option<&Cut>, g: &mut Terms) -> (out: Result<(State, Vec<Path>), Stop>)
    requires old(g).valid()
    ensures
        final(g).extends(*old(g)),
        out matches Ok((left, paths)) ==> {
            &&& left.known(*final(g)) && left.values.len() == 2 && mapped(paths@, *final(g))
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] left.reached(*final(g), c) ==>
                round(*h, from, c) == Completion::<Store>::Left(left.at(*final(g), c))
            &&& forall|c: Context| #[trigger] admits(old(g).facts, c) ==> tells(paths@, *final(g), c, true, round(*h, from, c))
        },
{
    let (mut scope, s) = open(h, from, g)?;
    let mut left = State::nowhere(2);
    let label = match from { Some(cut) => Some(cut.label), None => None };
    let (_, paths) = follow(&h.body, label, &mut scope, s, &mut left, g)?;
    Ok((left, paths))
}

}
