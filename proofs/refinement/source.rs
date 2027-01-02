use crate::data::{Block, Expr, Header, Facts, Fields, Hir, Leaf, Operator};
use crate::semantics::*;
use crate::state::State;
use crate::structure::Value;
use crate::facts::admits;
use crate::terms::*;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants, State::lasts, State::keeps};

pub enum Completion<T> {
    Next(T),
    // The values tell whether the function threw and what it returned or threw.
    Left(Store),
    Stuck,
}

pub open spec fn abrupt<T, U>(done: Completion<T>) -> Completion<U> {
    match done { Completion::Left(s) => Completion::Left(s), _ => Completion::Stuck }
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
pub(super) open spec fn eval(e: Expr, scope: Seq<Name>, s: Store, world: World) -> Completion<(Store, Data)>
    decreases e
{
    match e {
        Expr::Carried(i) => Completion::Next((s, (world.control.values)(i as int))),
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
pub(super) open spec fn row(fields: Fields, scope: Seq<Name>, s: Store, world: World) -> Completion<(Store, Data)>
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

pub(super) open spec fn exec(block: Block, scope: Seq<Name>, s: Store, world: World) -> Completion<Store>
    decreases block
{
    match block {
        Block::Loop(entry, iteration) => if world.control.resuming {
            exec(*iteration, scope, s, world)
        } else { exec(*entry, scope, s, world) },
        Block::Repeat(values) => finish(Exit::Repeat, row(*values, scope, s, world)),
        Block::End => Completion::Next(s),
        Block::Let(id, e, rest) => match eval(*e, scope, s, world) {
            Completion::Next((s, x)) => match exec(*rest, scope.push(Name::Local(id)), s.push(x), world) {
                Completion::Next(s) => Completion::Next(s.pop()),
                done => done,
            },
            done => abrupt(done),
        },
        Block::Evaluate(e, rest) => match eval(*e, scope, s, world) {
            Completion::Next((s, _)) => exec(*rest, scope, s, world),
            done => abrupt(done),
        },
        Block::If(test, a, b, rest) => match eval(*test, scope, s, world) {
            Completion::Next((s, x)) => match if truth(x, world) { exec(*a, scope, s, world) } else { exec(*b, scope, s, world) } {
                Completion::Next(s) => exec(*rest, scope, s, world),
                done => done,
            },
            done => abrupt(done),
        },
        Block::Return(e) => finish(Exit::Return, eval(*e, scope, s, world)),
        Block::Unsupported => Completion::Stuck,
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
    Store { values: reserved(h.private@) + inputs, history: Seq::empty() }
}

pub(super) open spec fn behavior(h: Hir, c: Context) -> Option<Store> {
    match exec(h.body, scope(h), entry(h, c), c.world) {
        Completion::Left(s) => Some(s),
        _ => None,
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
        Expr::Carried(i) => g.header(Header::Slot(*i)),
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

fn follow(block: &Block, scope: &mut Vec<Name>, mut s: State, left: &mut State, g: &mut Terms)
    -> (out: Result<State, Stop>)
    requires
        old(g).valid(), s.known(*old(g)), old(left).known(*old(g)),
        old(scope).len() == s.values.len(), old(left).values.len() == 2,
    ensures
        final(g).extends(*old(g)),
        out matches Ok(next) ==> {
            &&& next.known(*final(g)) && next.values.len() == s.values.len()
            &&& final(left).known(*final(g)) && final(left).values.len() == 2
            &&& final(scope)@ == old(scope)@
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] next.reached(*final(g), c) ==>
                s.reached(*old(g), c) && exec(*block, old(scope)@, s.at(*old(g), c), c.world)
                    == Completion::Next(next.at(*final(g), c))
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(left).reached(*final(g), c) ==>
                leaves(exec(*block, old(scope)@, s.at(*old(g), c), c.world), s.reached(*old(g), c),
                    *final(left), *final(g), *old(left), *old(g), c)
        },
    decreases block
{
    hide(eval);
    hide(leave);
    hide(truth);
    if s.live == FALSE { return Ok(s); }
    match block {
        Block::Loop(entry, iteration) => {
            let test = g.header(Header::Resuming)?;
            assert forall|c: Context| admits(g.facts, c) implies
                truth(#[trigger] g.value(test, c), c.world) == c.world.control.resuming by {
                reveal(truth);
            }
            let (yes, no) = s.fork(g, test)?;
            let yes = follow(iteration, scope, yes, left, g)?;
            let no = follow(entry, scope, no, left, g)?;
            yes.join(g, &no)
        },
        Block::Repeat(values) => {
            let x = operands(values, scope, &mut s, left, g)?;
            depart(Exit::Repeat, x, &mut s, left, g)?;
            Ok(s)
        },
        Block::End => Ok(s),
        Block::Let(id, e, rest) => {
            let x = evaluate(e, scope, &mut s, left, g)?;
            scope.push(Name::Local(*id));
            s.push(x);
            let mut next = follow(rest, scope, s, left, g)?;
            scope.pop();
            next.pop();
            Ok(next)
        },
        Block::Evaluate(e, rest) => {
            evaluate(e, scope, &mut s, left, g)?;
            follow(rest, scope, s, left, g)
        },
        Block::If(test, a, b, rest) => {
            let x = evaluate(test, scope, &mut s, left, g)?;
            let (yes, no) = s.fork(g, x)?;
            let yes = follow(a, scope, yes, left, g)?;
            let no = follow(b, scope, no, left, g)?;
            let next = yes.join(g, &no)?;
            follow(rest, scope, next, left, g)
        },
        Block::Return(e) => {
            let x = evaluate(e, scope, &mut s, left, g)?;
            depart(Exit::Return, x, &mut s, left, g)?;
            Ok(s)
        },
        Block::Unsupported => Err(Stop::Unsupported),
    }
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

pub(super) fn execute(h: &Hir, g: &mut Terms) -> (out: Result<State, Stop>)
    requires old(g).valid()
    ensures
        final(g).extends(*old(g)),
        out matches Ok(left) ==> {
            &&& left.known(*final(g)) && left.values.len() == 2
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] left.reached(*final(g), c) ==>
                behavior(*h, c) == Some(left.at(*final(g), c))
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
                values: reserved(h.private@) + Seq::new(i as nat, |k: int| (c.inputs)(k)), history: Seq::empty() }),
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
                values: reserved(h.private@) + Seq::new((i + 1) as nat, |k: int| (c.inputs)(k)), history: Seq::empty() }) by {
                assert(s.at(*g, c) == before.at(*g, c).push(g.value(x, c)));
                assert(s.at(*g, c).values =~= reserved(h.private@) + Seq::new((i + 1) as nat, |k: int| (c.inputs)(k)));
            }
        }
    }
    assert((h.captures@ + h.params@).take(inputs as int) =~= h.captures@ + h.params@);
    let mut left = State::nowhere(2);
    follow(&h.body, &mut scope, s, &mut left, g)?;
    Ok(left)
}

// The slot of a cell that cannot be private.
pub fn shared(h: &Hir, budget: usize) -> Option<usize> {
    let none = Facts { carried: Vec::new(), inputs: Vec::new(), answers: Vec::new() };
    match execute(h, &mut Terms::new(&none, budget)) {
        Err(Stop::Shared(slot)) => Some(slot),
        _ => None,
    }
}

}
