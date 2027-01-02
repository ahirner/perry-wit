//! Vary the closure object in a dead binding while keeping its creation in the history.
use super::*;

verus! {

spec fn agree(scope: Seq<usize>, a: Store, b: Store, id: usize) -> bool {
    &&& a.history == b.history
    &&& a.values.len() == scope.len() && b.values.len() == scope.len()
    &&& forall|k: int| 0 <= k < scope.len() && (#[trigger] scope[k]) != id ==> a.values[k] == b.values[k]
}

proof fn found(scope: Seq<usize>, id: usize, k: int)
    requires position(scope, id) == Some(k)
    ensures 0 <= k < scope.len(), scope[k] == id
    decreases scope.len()
{
    if scope.len() > 0 && scope.last() != id { found(scope.drop_last(), id, k); }
}

spec fn same(scope: Seq<usize>, a: Option<(Store, Data)>, b: Option<(Store, Data)>, id: usize) -> bool {
    match (a, b) {
        (Some((s, x)), Some((t, y))) => x == y && agree(scope, s, t, id),
        (None, None) => true,
        _ => false,
    }
}

proof fn pop(scope: Seq<usize>, a: Store, b: Store, id: usize, x: usize)
    requires agree(scope.push(x), a, b, id)
    ensures agree(scope, a.pop(), b.pop(), id)
{
    assert forall|k: int| 0 <= k < scope.len() && (#[trigger] scope[k]) != id implies
        a.pop().values[k] == b.pop().values[k] by {
        assert(scope.push(x)[k] == scope[k]);
    }
}

proof fn value(e: Expr, scope: Seq<usize>, a: Store, b: Store, id: usize, w: World)
    requires agree(scope, a, b, id), !mentions(e, id, false)
    ensures same(scope, eval(e, scope, a, w), eval(e, scope, b, w), id)
    decreases e
{
    hide(perform);
    match e {
        Expr::Local(x) => if let Some(k) = position(scope, x) { found(scope, x, k); },
        Expr::Assign(x, v) => {
            value(*v, scope, a, b, id, w);
            if let Some(k) = position(scope, x) { found(scope, x, k); }
        },
        Expr::Let(x, v, body) => {
            value(*v, scope, a, b, id, w);
            if let (Some((s, y)), Some((t, _))) = (eval(*v, scope, a, w), eval(*v, scope, b, w)) {
                value(*body, scope.push(x), s.push(y), t.push(y), id, w);
                if let (Some((p, _)), Some((q, _))) = (eval(*body, scope.push(x), s.push(y), w),
                    eval(*body, scope.push(x), t.push(y), w)) { pop(scope, p, q, id, x); }
            }
        },
        Expr::Conditional(test, yes, no) => {
            value(*test, scope, a, b, id, w);
            if let (Some((s, y)), Some((t, _))) = (eval(*test, scope, a, w), eval(*test, scope, b, w)) {
                if truth(y, w) { value(*yes, scope, s, t, id, w); }
                else { value(*no, scope, s, t, id, w); }
            }
        },
        Expr::Operate(_, row) => arguments(*row, scope, a, b, id, w),
        _ => {},
    }
}

proof fn arguments(row: Fields, scope: Seq<usize>, a: Store, b: Store, id: usize, w: World)
    requires agree(scope, a, b, id), !in_row(row, id, false)
    ensures same(scope, source::row(row, scope, a, w), source::row(row, scope, b, w), id)
    decreases row
{
    if let Fields::Field(_, e, rest) = row {
        value(*e, scope, a, b, id, w);
        if let (Some((s, _)), Some((t, _))) = (eval(*e, scope, a, w), eval(*e, scope, b, w)) {
            arguments(*rest, scope, s, t, id, w);
        }
    }
}

spec fn alike(scope: Seq<usize>, a: Completion, b: Completion, id: usize) -> bool {
    match (a, b) {
        (Completion::Next(s), Completion::Next(t)) => agree(scope, s, t, id),
        _ => a == b,
    }
}

proof fn continuation(rest: Block, scope: Seq<usize>, a: Store, b: Store, id: usize, w: World)
    requires agree(scope, a, b, id), !used(rest, id)
    ensures alike(scope, exec(rest, scope, a, w), exec(rest, scope, b, w), id)
    decreases rest
{
    hide(eval);
    match rest {
        Block::Let(x, e, tail) => {
            value(*e, scope, a, b, id, w);
            if let (Some((s, y)), Some((t, _))) = (eval(*e, scope, a, w), eval(*e, scope, b, w)) {
                continuation(*tail, scope.push(x), s.push(y), t.push(y), id, w);
                if let (Completion::Next(p), Completion::Next(q)) = (exec(*tail, scope.push(x), s.push(y), w),
                    exec(*tail, scope.push(x), t.push(y), w)) { pop(scope, p, q, id, x); }
            }
        },
        Block::Evaluate(e, tail) => {
            value(*e, scope, a, b, id, w);
            if let (Some((s, _)), Some((t, _))) = (eval(*e, scope, a, w), eval(*e, scope, b, w)) {
                continuation(*tail, scope, s, t, id, w);
            }
        },
        Block::If(test, yes, no, tail) => {
            value(*test, scope, a, b, id, w);
            if let (Some((s, y)), Some((t, _))) = (eval(*test, scope, a, w), eval(*test, scope, b, w)) {
                if truth(y, w) { continuation(*yes, scope, s, t, id, w); }
                else { continuation(*no, scope, s, t, id, w); }
                let arm = if truth(y, w) { *yes } else { *no };
                if let (Completion::Next(p), Completion::Next(q)) = (exec(arm, scope, s, w), exec(arm, scope, t, w)) {
                    continuation(*tail, scope, p, q, id, w);
                }
            }
        },
        Block::Return(e) | Block::Throw(e) => value(*e, scope, a, b, id, w),
        _ => {},
    }
}

proof fn keeps_expr(h: Hir, e: Expr, id: usize)
    requires id != RHS, id != EFFECT, !mentions(e, id, false)
    ensures !mentions(expression(h, e), id, false)
    decreases e
{
    reveal_with_fuel(mentions, 8);
    reveal_with_fuel(in_row, 5);
    match e {
        Expr::Let(_, v, b) => { keeps_expr(h, *v, id); keeps_expr(h, *b, id); },
        Expr::Assign(_, v) => keeps_expr(h, *v, id),
        Expr::Conditional(t, a, b) => { keeps_expr(h, *t, id); keeps_expr(h, *a, id); keeps_expr(h, *b, id); },
        Expr::Operate(_, row) => keeps_fields(h, *row, id),
        _ => {},
    }
}

proof fn keeps_fields(h: Hir, row: Fields, id: usize)
    requires id != RHS, id != EFFECT, !in_row(row, id, false)
    ensures !in_row(fields(h, row), id, false)
    decreases row
{
    if let Fields::Field(_, e, rest) = row {
        keeps_expr(h, *e, id);
        keeps_fields(h, *rest, id);
    }
}

proof fn keeps_unused(h: Hir, b: Block, id: usize)
    requires id != RHS, id != EFFECT, !used(b, id)
    ensures !used(block(h, b), id)
    decreases b
{
    reveal_with_fuel(used, 5);
    reveal_with_fuel(mentions, 8);
    reveal_with_fuel(in_row, 5);
    match b {
        Block::Reserve(_, rest) => keeps_unused(h, *rest, id),
        Block::Let(_, e, rest) | Block::Evaluate(e, rest) => {
            keeps_expr(h, *e, id);
            if let Expr::Assign(_, v) = *e { keeps_expr(h, *v, id); }
            keeps_unused(h, *rest, id);
        },
        Block::If(test, yes, no, rest) => {
            keeps_expr(h, *test, id);
            keeps_unused(h, *yes, id);
            keeps_unused(h, *no, id);
            keeps_unused(h, *rest, id);
        },
        Block::Return(e) | Block::Throw(e) => keeps_expr(h, *e, id),
        _ => {},
    }
}

// If the capture check discounts this closure, changing the object after its
// creation cannot affect the continuation. Fallthrough discards the binding.
proof fn dead_holder(h: Hir, binding: usize, id: usize, e: Expr, rest: Block, scope: Seq<usize>,
    s: Store, x: Data, y: Data, w: World)
    requires
        mentions(e, binding, true), !captured(h, Block::Let(id, Box::new(e), Box::new(rest)), binding),
        id != RHS, id != EFFECT, !scope.contains(id), scope.len() == s.values.len(),
    ensures
        e matches Expr::Operate(Operator::Closure(_), _),
        guard(h.guards@, id) is None,
        ({
            let a = exec(block(h, rest), scope.push(id), s.push(x), w);
            let b = exec(block(h, rest), scope.push(id), s.push(y), w);
            match (a, b) {
                (Completion::Next(p), Completion::Next(q)) => p.pop() == q.pop(),
                _ => a == b,
            }
        }),
{
    keeps_unused(h, rest, id);
    continuation(block(h, rest), scope.push(id), s.push(x), s.push(y), id, w);
    let a = exec(block(h, rest), scope.push(id), s.push(x), w);
    let b = exec(block(h, rest), scope.push(id), s.push(y), w);
    if let (Completion::Next(p), Completion::Next(q)) = (a, b) {
        pop(scope, p, q, id, id);
        assert(p.pop().values =~= q.pop().values) by {
            assert forall|i: int| 0 <= i < scope.len() implies
                p.pop().values[i] == #[trigger] q.pop().values[i] by { assert(scope[i] != id); }
        }
    }
}

}
