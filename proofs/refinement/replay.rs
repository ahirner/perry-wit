//! A source execution observes answers only along the history it produces.
//! Changing answers to internal calls elsewhere cannot affect that execution.
use crate::data::{Block, Expr, Fields, Hir, Operator};
use crate::semantics::*;
use crate::source::{Completion, abrupt, caught, contains, entry, eval, exec, row, scope, turn};
use vstd::prelude::*;

verus! {

pub open spec fn same_primitives(a: World, b: World) -> bool {
    &&& a.filled == b.filled && a.exception == b.exception
    &&& forall|h: History| h.len() > 0 && !(h.last().operator is Call) ==>
        #[trigger] (a.answer)(h) == (b.answer)(h)
}

pub open spec fn agrees(a: World, b: World, h: History) -> bool
    decreases h.len()
{
    h.len() == 0 || (((h.last().operator is Call && exception(a, h) is Some)
        || (a.answer)(h) == (b.answer)(h)) && agrees(a, b, h.drop_last()))
}

pub proof fn extend(a: World, b: World, h: History, call: Call)
    requires agrees(a, b, h), (call.operator is Call && exception(a, h.push(call)) is Some)
        || (a.answer)(h.push(call)) == (b.answer)(h.push(call))
    ensures agrees(a, b, h.push(call))
{
    assert(h.push(call).drop_last() =~= h);
}

pub proof fn primitive(a: World, b: World, op: Operator, x: Data, h: History)
    requires same_primitives(a, b), !(op is Call || op is Apply), agrees(a, b, h)
    ensures perform(op, x, h, a) == perform(op, x, h, b),
        agrees(a, b, perform(op, x, h, a).0)
{
    let call = called(op, x);
    assert(call.operator == op);
    extend(a, b, h, call);
}

proof fn operation(a: World, b: World, op: Operator, x: Data, h: History)
    requires same_primitives(a, b), !(op is Call || op is Apply), agrees(a, b, perform(op, x, h, a).0)
    ensures agrees(a, b, h), perform(op, x, h, a) == perform(op, x, h, b)
{
    let call = called(op, x);
    if op is Get { assert(call.operator == op); }
    assert(h.push(call).drop_last() =~= h);
}

proof fn effect(a: World, b: World, op: Operator, x: Data, s: Store)
    requires same_primitives(a, b), !(op is Call || op is Apply), operate(op, x, s, a) matches Some((after, _)) && agrees(a, b, after.history)
    ensures agrees(a, b, s.history), operate(op, x, s, a) == operate(op, x, s, b)
{
    hide(perform);
    if op is Closure || !(x.lookup(0) is Variant) { operation(a, b, op, x, s.history); }
}

spec fn reached(done: Completion<(Store, Data)>) -> Completion<Store> {
    match done { Completion::Next((s, _)) => Completion::Next(s), done => abrupt(done) }
}

proof fn expression(e: Expr, scope: Seq<Name>, s: Store, a: World, b: World)
    requires same_primitives(a, b), observed(reached(eval(e, scope, s, a)), a, b)
    ensures agrees(a, b, s.history), eval(e, scope, s, a) == eval(e, scope, s, b)
    decreases e
{
    hide(operate);
    match e {
        Expr::Invoke(fields, handler) => {
            if let Completion::Next((before, args)) = row(*fields, scope, s, a) {
                let call = called(Operator::Apply, args);
                let h = before.history.push(call);
                if let (Some((after, Err(x))), Some(catch)) = (dispatch(Operator::Apply, args, before, a), handler) {
                    expression(*catch.body, scope.push(Name::Local(catch.binding)), after.push(x), a, b);
                }
                assert(agrees(a, b, h));
                assert(h.drop_last() =~= before.history);
                assert(dispatch(Operator::Apply, args, before, a) == dispatch(Operator::Apply, args, before, b));
            }
            operands(*fields, scope, s, a, b);
        },
        Expr::Operate(Operator::Apply | Operator::Call(_), _) => {},
        Expr::Operate(op, fields) => {
            if let Completion::Next((before, x)) = row(*fields, scope, s, a) { effect(a, b, op, x, before); }
            operands(*fields, scope, s, a, b);
        },
        Expr::Cell(id, fields) => {
            if let Completion::Next((before, x)) = row(*fields, scope, s, a) {
                if position(scope, Name::Cell(id)) is None { effect(a, b, Operator::Cell(id), x, before); }
            }
            operands(*fields, scope, s, a, b);
        },
        Expr::Assign(_, value) | Expr::Throw(value) => expression(*value, scope, s, a, b),
        Expr::Let(id, value, body) => {
            if let Completion::Next((before, x)) = eval(*value, scope, s, a) {
                expression(*body, scope.push(Name::Local(id)), before.push(x), a, b);
            }
            expression(*value, scope, s, a, b);
        },
        Expr::Conditional(test, yes, no) => {
            if let Completion::Next((before, x)) = eval(*test, scope, s, a) {
                if truth(x, a) { expression(*yes, scope, before, a, b); }
                else { expression(*no, scope, before, a, b); }
            }
            expression(*test, scope, s, a, b);
        },
        _ => {},
    }
}

proof fn operands(fields: Fields, scope: Seq<Name>, s: Store, a: World, b: World)
    requires same_primitives(a, b), observed(reached(row(fields, scope, s, a)), a, b)
    ensures agrees(a, b, s.history), row(fields, scope, s, a) == row(fields, scope, s, b)
    decreases fields
{
    if let Fields::Field(_, e, rest) = fields {
        if let Completion::Next((before, _)) = eval(*e, scope, s, a) { operands(*rest, scope, before, a, b); }
        expression(*e, scope, s, a, b);
    }
}

pub open spec fn observed(done: Completion<Store>, a: World, b: World) -> bool {
    match done {
        Completion::Left(after) | Completion::Next(after) | Completion::Broke(_, after) | Completion::Again(_, after) =>
            agrees(a, b, after.history),
        Completion::Stuck => false,
    }
}

proof fn replay(block: Block, from: Option<usize>, scope: Seq<Name>, s: Store, a: World, b: World)
    requires same_primitives(a, b), observed(exec(block, from, scope, s, a), a, b)
    ensures agrees(a, b, s.history), exec(block, from, scope, s, a) == exec(block, from, scope, s, b)
    decreases block
{
    match block {
        Block::Let(id, e, rest) => if from is None {
            if let Completion::Next((before, x)) = eval(*e, scope, s, a) {
                replay(*rest, None, scope.push(Name::Local(id)), before.push(x), a, b);
            }
            expression(*e, scope, s, a, b);
        } else { replay(*rest, from, scope.push(Name::Local(id)), s, a, b); },
        Block::Evaluate(e, rest) => if from is None {
            if let Completion::Next((before, _)) = eval(*e, scope, s, a) { replay(*rest, None, scope, before, a, b); }
            expression(*e, scope, s, a, b);
        } else { replay(*rest, from, scope, s, a, b); },
        Block::If(test, yes, no, rest) => match from {
            None => {
                if let Completion::Next((before, x)) = eval(*test, scope, s, a) {
                    let arm = if truth(x, a) { *yes } else { *no };
                    if let Completion::Next(next) = exec(arm, None, scope, before, a) { replay(*rest, None, scope, next, a, b); }
                    if truth(x, a) { replay(*yes, None, scope, before, a, b); }
                    else { replay(*no, None, scope, before, a, b); }
                }
                expression(*test, scope, s, a, b);
            },
            Some(label) => {
                let arm = if contains(*yes, label) { *yes } else { *no };
                if !contains(*yes, label) && !contains(*no, label) { replay(*rest, from, scope, s, a, b); } else {
                    if let Completion::Next(next) = exec(arm, from, scope, s, a) { replay(*rest, None, scope, next, a, b); }
                    if contains(*yes, label) { replay(*yes, from, scope, s, a, b); }
                    else { replay(*no, from, scope, s, a, b); }
                }
            },
        },
        Block::Labeled(name, body, rest) => if from matches Some(label) && !contains(*body, label) {
            replay(*rest, from, scope, s, a, b);
        } else {
            if let Completion::Next(next) = caught(name, exec(*body, from, scope, s, a)) {
                replay(*rest, None, scope, next, a, b);
            }
            replay(*body, from, scope, s, a, b);
        },
        Block::Repeat(label, body) => replay(*body, if from == Some(label) { None } else { from }, scope, s, a, b),
        Block::Return(e) => if from is None { expression(*e, scope, s, a, b); },
        Block::End | Block::Break(_) | Block::Unsupported => {},
    }
}

pub proof fn replay_rounds(h: Hir, a: Context, b: Context, n: nat)
    requires
        same_primitives(a.world, b.world), a.inputs == b.inputs, a.before == b.before,
        observed(turn(h, a, n), a.world, b.world),
    ensures turn(h, a, n) == turn(h, b, n)
    decreases n
{
    if n == 0 { replay(h.body, None, scope(h), entry(h, a), a.world, b.world); } else {
        if let Completion::Again(label, s) = turn(h, a, (n - 1) as nat) {
            replay(h.body, Some(label), scope(h), s, a.world, b.world);
        }
        replay_rounds(h, a, b, (n - 1) as nat);
    }
}

}
