//! A source execution observes answers only along the history it produces.
//! Changing answers to internal calls elsewhere cannot affect that execution.
use crate::data::{Block, Expr, Fields, Operator};
use crate::semantics::*;
use crate::source::{Completion, eval, exec, row};
use vstd::prelude::*;

verus! {

pub open spec fn same_primitives(a: World, b: World) -> bool {
    &&& a.filled == b.filled
    &&& forall|h: History| h.len() > 0 && !(h.last().operator is Call) ==>
        #[trigger] (a.answer)(h) == (b.answer)(h)
}

pub open spec fn agrees(a: World, b: World, h: History) -> bool
    decreases h.len()
{
    h.len() == 0 || ((a.answer)(h) == (b.answer)(h) && agrees(a, b, h.drop_last()))
}

pub proof fn extend(a: World, b: World, h: History, call: Call)
    requires agrees(a, b, h), (a.answer)(h.push(call)) == (b.answer)(h.push(call))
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
    requires same_primitives(a, b), agrees(a, b, perform(op, x, h, a).0)
    ensures agrees(a, b, h), perform(op, x, h, a) == perform(op, x, h, b)
{
    let call = called(op, x);
    if op is Get { assert(call.operator == op); }
    assert(h.push(call).drop_last() =~= h);
}

proof fn expression(e: Expr, scope: Seq<usize>, s: Store, a: World, b: World)
    requires same_primitives(a, b), eval(e, scope, s, a) matches Some((after, _)) && agrees(a, b, after.history)
    ensures agrees(a, b, s.history), eval(e, scope, s, a) == eval(e, scope, s, b)
    decreases e
{
    hide(perform);
    match e {
        Expr::Operate(op, fields) => {
            if let Some((before, x)) = row(*fields, scope, s, a) {
                operation(a, b, op, x, before.history);
                operands(*fields, scope, s, a, b);
            }
        },
        Expr::Assign(_, value) => expression(*value, scope, s, a, b),
        Expr::Let(id, value, body) => {
            if let Some((before, x)) = eval(*value, scope, s, a) {
                expression(*body, scope.push(id), before.push(x), a, b);
                expression(*value, scope, s, a, b);
            }
        },
        Expr::Conditional(test, yes, no) => {
            if let Some((before, x)) = eval(*test, scope, s, a) {
                if truth(x, a) { expression(*yes, scope, before, a, b); }
                else { expression(*no, scope, before, a, b); }
                expression(*test, scope, s, a, b);
            }
        },
        _ => {},
    }
}

proof fn operands(fields: Fields, scope: Seq<usize>, s: Store, a: World, b: World)
    requires same_primitives(a, b), row(fields, scope, s, a) matches Some((after, _)) && agrees(a, b, after.history)
    ensures agrees(a, b, s.history), row(fields, scope, s, a) == row(fields, scope, s, b)
    decreases fields
{
    if let Fields::Field(_, e, rest) = fields {
        if let Some((before, _)) = eval(*e, scope, s, a) {
            operands(*rest, scope, before, a, b);
            expression(*e, scope, s, a, b);
        }
    }
}

pub open spec fn observed(done: Completion, a: World, b: World) -> bool {
    match done {
        Completion::Left(after) | Completion::Next(after) => agrees(a, b, after.history),
        Completion::Stuck => false,
    }
}

pub proof fn replay(block: Block, scope: Seq<usize>, s: Store, a: World, b: World)
    requires same_primitives(a, b), observed(exec(block, scope, s, a), a, b)
    ensures agrees(a, b, s.history), exec(block, scope, s, a) == exec(block, scope, s, b)
    decreases block
{
    hide(perform);
    match block {
        Block::Let(id, e, rest) => {
            if let Some((before, x)) = eval(*e, scope, s, a) {
                replay(*rest, scope.push(id), before.push(x), a, b);
                expression(*e, scope, s, a, b);
            }
        },
        Block::Evaluate(e, rest) => {
            if let Some((before, _)) = eval(*e, scope, s, a) {
                replay(*rest, scope, before, a, b);
                expression(*e, scope, s, a, b);
            }
        },
        Block::If(test, yes, no, rest) => {
            if let Some((before, x)) = eval(*test, scope, s, a) {
                let arm = if truth(x, a) { *yes } else { *no };
                if let Completion::Next(next) = exec(arm, scope, before, a) {
                    replay(*rest, scope, next, a, b);
                }
                if truth(x, a) { replay(*yes, scope, before, a, b); }
                else { replay(*no, scope, before, a, b); }
                expression(*test, scope, s, a, b);
            }
        },
        Block::Return(e) | Block::Throw(e) => expression(*e, scope, s, a, b),
        _ => {},
    }
}

}
