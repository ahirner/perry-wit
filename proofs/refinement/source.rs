use crate::data::{Block, Expr, Fields, Hir, Leaf};
use crate::semantics::*;
use crate::state::State;
use crate::structure::Value;
use crate::facts::admits;
use crate::terms::*;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants, State::lasts, State::keeps};

// The innermost binding of a name.
pub open spec fn position(scope: Seq<usize>, id: usize) -> Option<int>
    decreases scope.len()
{
    if scope.len() == 0 { None }
    else if scope.last() == id { Some(scope.len() - 1) }
    else { position(scope.drop_last(), id) }
}

fn find(scope: &Vec<usize>, id: usize) -> (out: Result<usize, Stop>)
    ensures out matches Ok(i) ==> i < scope.len() && position(scope@, id) == Some(i as int)
{
    let mut i = scope.len();
    assert(scope@.take(i as int) =~= scope@);
    while i != 0
        invariant i <= scope.len(), position(scope@.take(i as int), id) == position(scope@, id)
        decreases i
    {
        assert(scope@.take(i as int).drop_last() =~= scope@.take(i - 1));
        i -= 1;
        if scope[i] == id { return Ok(i); }
    }
    Err(Stop::Unsupported)
}

// `values` holds the value of each binding in `scope`.
pub open spec fn eval(e: Expr, scope: Seq<usize>, s: Store, world: World) -> Option<(Store, Data)>
    decreases e
{
    match e {
        Expr::Local(id) => match position(scope, id) {
            Some(i) => Some((s, s.values[i])),
            None => None,
        },
        Expr::Atom(leaf) => Some((s, Value::Atom(leaf))),
        Expr::Function(code) => Some((s, bare(code, Leaf::Function(code)))),
        Expr::Operate(operator, fields) => match row(*fields, scope, s, world) {
            Some((s, x)) => {
                let (history, result) = perform(operator, x, s.history, world);
                Some((Store { history, ..s }, result))
            },
            None => None,
        },
        Expr::Assign(id, e) => match (position(scope, id), eval(*e, scope, s, world)) {
            (Some(i), Some((s, x))) => Some((s.set(i, x), x)),
            _ => None,
        },
        Expr::Let(id, e, body) => match eval(*e, scope, s, world) {
            Some((s, x)) => match eval(*body, scope.push(id), s.push(x), world) {
                Some((s, result)) => Some((s.pop(), result)),
                None => None,
            },
            None => None,
        },
        Expr::Conditional(test, a, b) => match eval(*test, scope, s, world) {
            Some((s, x)) => if truth(x, world) { eval(*a, scope, s, world) } else { eval(*b, scope, s, world) },
            None => None,
        },
        Expr::Capture(_) | Expr::Unsupported => None,
    }
}

// Operands are evaluated from left to right.
pub open spec fn row(fields: Fields, scope: Seq<usize>, s: Store, world: World) -> Option<(Store, Data)>
    decreases fields
{
    match fields {
        Fields::End => Some((s, Value::End)),
        Fields::Field(name, e, rest) => match eval(*e, scope, s, world) {
            Some((s, x)) => match row(*rest, scope, s, world) {
                Some((s, others)) => Some((s, field(name, x, others))),
                None => None,
            },
            None => None,
        },
    }
}

pub enum Completion {
    Next(Store),
    // The values tell whether the function threw and what it returned or threw.
    Left(Store),
    Stuck,
}

pub open spec fn exec(block: Block, scope: Seq<usize>, s: Store, world: World) -> Completion
    decreases block
{
    match block {
        Block::End => Completion::Next(s),
        Block::Let(id, e, rest) => match eval(*e, scope, s, world) {
            Some((s, x)) => match exec(*rest, scope.push(id), s.push(x), world) {
                Completion::Next(s) => Completion::Next(s.pop()),
                left => left,
            },
            None => Completion::Stuck,
        },
        Block::Evaluate(e, rest) => match eval(*e, scope, s, world) {
            Some((s, _)) => exec(*rest, scope, s, world),
            None => Completion::Stuck,
        },
        Block::If(test, a, b, rest) => match eval(*test, scope, s, world) {
            Some((s, x)) => match if truth(x, world) { exec(*a, scope, s, world) } else { exec(*b, scope, s, world) } {
                Completion::Next(s) => exec(*rest, scope, s, world),
                left => left,
            },
            None => Completion::Stuck,
        },
        Block::Return(e) => finish(Exit::Return, eval(*e, scope, s, world)),
        Block::Throw(e) => finish(Exit::Throw, eval(*e, scope, s, world)),
        Block::Reserve(_, _) | Block::Unsupported => Completion::Stuck,
    }
}

pub open spec fn finish(exit: Exit, result: Option<(Store, Data)>) -> Completion {
    match result {
        Some((s, x)) => Completion::Left(leave(exit, x, s.history)),
        None => Completion::Stuck,
    }
}

pub open spec fn scope(h: Hir) -> Seq<usize> {
    h.captures@ + h.params@
}

pub open spec fn behavior(h: Hir, c: Context) -> Option<Store> {
    let values = Seq::new(scope(h).len(), |i: int| (c.inputs)(i));
    match exec(crate::bindings::body(h, 0), scope(h), Store { values, history: Seq::empty() }, c.world) {
        Completion::Left(s) => Some(s),
        _ => None,
    }
}

// The symbolic state follows the semantics on every path that reaches it.
spec fn follows(result: Option<(Store, Data)>, s: State, v: Term, g: Terms, c: Context) -> bool {
    result == Some((s.at(g, c), g.value(v, c)))
}

fn evaluate(e: &Expr, scope: &mut Vec<usize>, s: &mut State, g: &mut Terms) -> (out: Result<Term, Stop>)
    requires old(g).valid(), old(s).known(*old(g)), old(scope).len() == old(s).values.len()
    ensures
        final(g).extends(*old(g)),
        out matches Ok(v) ==> {
            &&& final(s).known(*final(g)) && v < final(g).count()
            &&& final(scope)@ == old(scope)@ && final(s).live == old(s).live
            &&& final(s).values.len() == old(s).values.len()
            &&& forall|c: Context| admits(old(g).facts, c) && old(s).reached(*old(g), c) ==>
                follows(eval(*e, old(scope)@, #[trigger] old(s).at(*old(g), c), c.world), *final(s), v, *final(g), c)
        },
    decreases e
{
    hide(perform);
    hide(truth);
    match e {
        Expr::Local(id) => {
            let i = find(scope, *id)?;
            Ok(s.values[i])
        },
        Expr::Atom(leaf) => g.atom(*leaf),
        Expr::Function(code) => g.bare(*code, Leaf::Function(*code)),
        Expr::Operate(operator, fields) => {
            let x = operands(fields, scope, s, g)?;
            s.perform(g, *operator, x)
        },
        Expr::Assign(id, e) => {
            let i = find(scope, *id)?;
            let x = evaluate(e, scope, s, g)?;
            s.set(i, x);
            Ok(x)
        },
        Expr::Let(id, e, body) => {
            let x = evaluate(e, scope, s, g)?;
            scope.push(*id);
            s.push(x);
            let result = evaluate(body, scope, s, g)?;
            scope.pop();
            s.pop();
            Ok(result)
        },
        Expr::Conditional(test, a, b) => {
            let x = evaluate(test, scope, s, g)?;
            let (mut yes, mut no) = s.fork(g, x)?;
            let a = evaluate(a, scope, &mut yes, g)?;
            let b = evaluate(b, scope, &mut no, g)?;
            let (joined, result) = yes.select(g, a, no, b)?;
            *s = State { live: s.live, ..joined };
            Ok(result)
        },
        Expr::Capture(_) | Expr::Unsupported => Err(Stop::Unsupported),
    }
}

fn operands(fields: &Fields, scope: &mut Vec<usize>, s: &mut State, g: &mut Terms) -> (out: Result<Term, Stop>)
    requires old(g).valid(), old(s).known(*old(g)), old(scope).len() == old(s).values.len()
    ensures
        final(g).extends(*old(g)),
        out matches Ok(v) ==> {
            &&& final(s).known(*final(g)) && v < final(g).count()
            &&& final(scope)@ == old(scope)@ && final(s).live == old(s).live
            &&& final(s).values.len() == old(s).values.len()
            &&& forall|c: Context| admits(old(g).facts, c) && old(s).reached(*old(g), c) ==>
                follows(row(*fields, old(scope)@, #[trigger] old(s).at(*old(g), c), c.world), *final(s), v, *final(g), c)
        },
    decreases fields
{
    match fields {
        Fields::End => Ok(END),
        Fields::Field(name, e, rest) => {
            let x = evaluate(e, scope, s, g)?;
            let x = g.restrict(x, s.live)?;
            let others = operands(rest, scope, s, g)?;
            g.field(*name, x, others)
        },
    }
}

// The paths in `left` returned or threw, either earlier or in this block.
spec fn leaves(done: Completion, here: bool, left: State, g: Terms, earlier: State, old: Terms, c: Context) -> bool {
    left.reached(g, c) ==> earlier.reached(old, c) && left.at(g, c) == earlier.at(old, c)
        || here && done == Completion::Left(left.at(g, c))
}

fn follow(block: &Block, scope: &mut Vec<usize>, mut s: State, left: &mut State, g: &mut Terms)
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
    hide(truth);
    if s.live == FALSE { return Ok(s); }
    match block {
        Block::End => Ok(s),
        Block::Let(id, e, rest) => {
            let x = evaluate(e, scope, &mut s, g)?;
            scope.push(*id);
            s.push(x);
            let mut next = follow(rest, scope, s, left, g)?;
            scope.pop();
            next.pop();
            Ok(next)
        },
        Block::Evaluate(e, rest) => {
            evaluate(e, scope, &mut s, g)?;
            follow(rest, scope, s, left, g)
        },
        Block::If(test, a, b, rest) => {
            let x = evaluate(test, scope, &mut s, g)?;
            let (yes, no) = s.fork(g, x)?;
            let yes = follow(a, scope, yes, left, g)?;
            let no = follow(b, scope, no, left, g)?;
            let next = yes.join(g, &no)?;
            follow(rest, scope, next, left, g)
        },
        Block::Return(e) => depart(Exit::Return, e, scope, s, left, g),
        Block::Throw(e) => depart(Exit::Throw, e, scope, s, left, g),
        Block::Reserve(_, _) | Block::Unsupported => Err(Stop::Unsupported),
    }
}

fn depart(exit: Exit, e: &Expr, scope: &mut Vec<usize>, mut s: State, left: &mut State, g: &mut Terms)
    -> (out: Result<State, Stop>)
    requires
        old(g).valid(), s.known(*old(g)), old(left).known(*old(g)),
        old(scope).len() == s.values.len(), old(left).values.len() == 2,
    ensures
        final(g).extends(*old(g)),
        out matches Ok(next) ==> {
            &&& next.known(*final(g)) && next.values.len() == s.values.len() && next.live == FALSE
            &&& final(left).known(*final(g)) && final(left).values.len() == 2
            &&& final(scope)@ == old(scope)@
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(left).reached(*final(g), c) ==>
                leaves(finish(exit, eval(*e, old(scope)@, s.at(*old(g), c), c.world)), s.reached(*old(g), c),
                    *final(left), *final(g), *old(left), *old(g), c)
        },
{
    hide(eval);
    let x = evaluate(e, scope, &mut s, g)?;
    *left = s.leave(exit, x).join(g, left)?;
    Ok(State { live: FALSE, ..s })
}

pub fn execute(h: &Hir, g: &mut Terms) -> (out: Result<State, Stop>)
    requires old(g).valid()
    ensures
        final(g).extends(*old(g)),
        out matches Ok(left) ==> {
            &&& left.known(*final(g)) && left.values.len() == 2
            &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] left.reached(*final(g), c) ==>
                behavior(*h, c) == Some(left.at(*final(g), c))
        },
{
    let mut scope = h.captures.clone();
    for i in 0..h.params.len()
        invariant scope@ == h.captures@ + h.params@.take(i as int)
    {
        scope.push(h.params[i]);
    }
    assert(scope@ =~= self::scope(*h));
    let mut s = State { live: TRUE, history: START, values: Vec::new() };
    for i in 0..scope.len()
        invariant
            g.valid(), g.extends(*old(g)), s.known(*g), s.values.len() == i, s.live == TRUE, s.history == START,
            forall|k: int, c: Context| 0 <= k < i && admits(old(g).facts, c) ==>
                #[trigger] g.value(s.values@[k], c) == (c.inputs)(k),
    {
        let x = g.input(i)?;
        s.values.push(x);
    }
    let mut left = State::nowhere(2);
    let ghost (before, start) = (*g, s);
    let body = crate::bindings::interpret(h);
    follow(&body, &mut scope, s, &mut left, g)?;
    proof {
        assert forall|c: Context| admits(old(g).facts, c) && #[trigger] left.reached(*g, c) implies
            behavior(*h, c) == Some(left.at(*g, c)) by {
            let values = Seq::new(self::scope(*h).len(), |i: int| (c.inputs)(i));
            assert(start.at(before, c).values =~= values);
        }
    }
    Ok(left)
}

}
