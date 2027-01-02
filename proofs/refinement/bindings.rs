//! Lexical scope and observations of captured bindings, before symbolic evaluation.
use crate::data::{Block, Expr, Fields, Guard, Hir, Leaf, Operator, READY, VALUE};
use crate::semantics::*;
use crate::source::{self, Completion, eval, exec, position};
use crate::structure::Value;
use vstd::prelude::*;

verus! {

// A copy, a second capture or a reference on either arm keeps the holder live.
// The only exception is a closure bound directly to a name with no uses.
spec fn mentions(e: Expr, id: usize, captures_only: bool) -> bool
    decreases e
{
    match e {
        Expr::Capture(x) => x == id,
        Expr::Local(x) => !captures_only && x == id,
        Expr::Assign(x, v) => (!captures_only && x == id) || mentions(*v, id, captures_only),
        Expr::Let(_, v, b) => mentions(*v, id, captures_only) || mentions(*b, id, captures_only),
        Expr::Conditional(t, a, b) => mentions(*t, id, captures_only)
            || mentions(*a, id, captures_only) || mentions(*b, id, captures_only),
        Expr::Operate(_, fields) => in_row(*fields, id, captures_only),
        Expr::Unsupported => captures_only,
        _ => false,
    }
}

spec fn in_row(row: Fields, id: usize, captures_only: bool) -> bool
    decreases row
{
    match row {
        Fields::End => false,
        Fields::Field(_, e, rest) => mentions(*e, id, captures_only) || in_row(*rest, id, captures_only),
    }
}

spec fn used(block: Block, id: usize) -> bool
    decreases block
{
    match block {
        Block::Let(x, e, rest) => x == id || mentions(*e, id, false) || used(*rest, id),
        Block::Reserve(x, rest) => x == id || used(*rest, id),
        Block::Evaluate(e, rest) => mentions(*e, id, false) || used(*rest, id),
        Block::If(t, a, b, rest) => mentions(*t, id, false) || used(*a, id) || used(*b, id) || used(*rest, id),
        Block::Return(e) | Block::Throw(e) => mentions(*e, id, false),
        Block::Unsupported | Block::End => false,
    }
}

fn references(e: &Expr, id: usize, capture: bool) -> (yes: bool)
    ensures yes == mentions(*e, id, capture)
    decreases e
{
    match e {
        Expr::Capture(x) => *x == id,
        Expr::Local(x) => !capture && *x == id,
        Expr::Assign(x, v) => !capture && *x == id || references(v, id, capture),
        Expr::Let(_, v, b) => references(v, id, capture) || references(b, id, capture),
        Expr::Conditional(t, a, b) => references(t, id, capture)
            || references(a, id, capture) || references(b, id, capture),
        Expr::Operate(_, fields) => in_operands(fields, id, capture),
        Expr::Unsupported => capture,
        _ => false,
    }
}

fn in_operands(row: &Fields, id: usize, capture: bool) -> (yes: bool)
    ensures yes == in_row(*row, id, capture)
    decreases row
{
    match row {
        Fields::End => false,
        Fields::Field(_, e, rest) => references(e, id, capture) || in_operands(rest, id, capture),
    }
}

fn uses(block: &Block, id: usize) -> (yes: bool)
    ensures yes == used(*block, id)
    decreases block
{
    match block {
        Block::Let(x, e, rest) => *x == id || references(e, id, false) || uses(rest, id),
        Block::Reserve(x, rest) => *x == id || uses(rest, id),
        Block::Evaluate(e, rest) => references(e, id, false) || uses(rest, id),
        Block::If(t, a, b, rest) => references(t, id, false) || uses(a, id) || uses(b, id) || uses(rest, id),
        Block::Return(e) | Block::Throw(e) => references(e, id, false),
        Block::Unsupported | Block::End => false,
    }
}

// A reserved name can have been captured before this declaration.
spec fn captured(h: Hir, b: Block, id: usize) -> bool
    decreases b
{
    match b {
        Block::Let(x, e, rest) => captured(h, *rest, id) || mentions(*e, id, true)
            && (!(*e matches Expr::Operate(Operator::Closure(_), _))
                || guard(h.guards@, x) is Some || used(*rest, x)),
        Block::Reserve(_, rest) => captured(h, *rest, id),
        Block::Evaluate(e, rest) => mentions(*e, id, true) || captured(h, *rest, id),
        Block::If(t, a, b, rest) => mentions(*t, id, true) || captured(h, *a, id)
            || captured(h, *b, id) || captured(h, *rest, id),
        Block::Return(e) | Block::Throw(e) => mentions(*e, id, true),
        Block::Unsupported => true,
        Block::End => false,
    }
}

fn live_capture(h: &Hir, b: &Block, id: usize) -> (yes: bool)
    ensures yes == captured(*h, *b, id)
    decreases b
{
    match b {
        Block::Let(x, e, rest) => live_capture(h, rest, id) || references(e, id, true)
            && (!matches!(&**e, Expr::Operate(Operator::Closure(_), _))
                || guarded(h, *x).is_some() || uses(rest, *x)),
        Block::Reserve(_, rest) => live_capture(h, rest, id),
        Block::Evaluate(e, rest) => references(e, id, true) || live_capture(h, rest, id),
        Block::If(t, a, b, rest) => references(t, id, true) || live_capture(h, a, id)
            || live_capture(h, b, id) || live_capture(h, rest, id),
        Block::Return(e) | Block::Throw(e) => references(e, id, true),
        Block::Unsupported => true,
        Block::End => false,
    }
}

spec fn shared(h: Hir, id: usize) -> bool {
    h.writes@.contains(id) && (h.captures@.contains(id) || captured(h, h.body, id))
}

fn observable(h: &Hir, id: usize) -> (yes: bool)
    ensures yes == shared(*h, id)
{
    h.writes.contains(&id) && (h.captures.contains(&id) || live_capture(h, &h.body, id))
}

spec fn guard(guards: Seq<Guard>, id: usize) -> Option<usize>
    decreases guards.len()
{
    if guards.len() == 0 { None }
    else if guards.last().id == id { Some(guards.last().message) }
    else { guard(guards.drop_last(), id) }
}

fn guarded(h: &Hir, id: usize) -> (message: Option<usize>)
    ensures message == guard(h.guards@, id)
{
    let mut i = h.guards.len();
    assert(h.guards@.take(i as int) =~= h.guards@);
    while i != 0
        invariant i <= h.guards.len(), guard(h.guards@.take(i as int), id) == guard(h.guards@, id)
        decreases i
    {
        assert(h.guards@.take(i as int).drop_last() =~= h.guards@.take(i - 1));
        i -= 1;
        if h.guards[i].id == id { return Some(h.guards[i].message); }
    }
    None
}

// A statically known function value cannot serve as a mutable location.
pub closed spec fn location(h: Hir, id: usize) -> bool {
    shared(h, id) || guard(h.guards@, id) is Some
}

pub fn needs_location(h: &Hir, id: usize) -> (yes: bool)
    ensures yes == location(*h, id)
{
    observable(h, id) || guarded(h, id).is_some()
}

spec fn unary(op: Operator, slot: usize, x: Expr) -> Expr {
    Expr::Operate(op, Box::new(Fields::Field(slot, Box::new(x), Box::new(Fields::End))))
}

fn one(op: Operator, slot: usize, x: Expr) -> (e: Expr)
    ensures e == unary(op, slot, x)
{
    Expr::Operate(op, Box::new(Fields::Field(slot, Box::new(x), Box::new(Fields::End))))
}

spec fn store(id: usize, key: usize, x: Expr) -> Expr {
    Expr::Operate(Operator::Set(key), Box::new(Fields::Field(0, Box::new(Expr::Local(id)),
        Box::new(Fields::Field(1, Box::new(x), Box::new(Fields::End))))))
}

fn write(id: usize, key: usize, x: Expr) -> (e: Expr)
    ensures e == store(id, key, x)
{
    Expr::Operate(Operator::Set(key), Box::new(Fields::Field(0, Box::new(Expr::Local(id)),
        Box::new(Fields::Field(1, Box::new(x), Box::new(Fields::End))))))
}

// The two temporary names are outside the source and extraction namespaces.
const RHS: usize = usize::MAX;
const EFFECT: usize = usize::MAX - 1;

spec fn expression(h: Hir, e: Expr) -> Expr
    decreases e
{
    match e {
        Expr::Capture(id) => Expr::Local(id),
        Expr::Local(id) => if guard(h.guards@, id) is Some { Expr::Unsupported }
            else if shared(h, id) { unary(Operator::Get(VALUE), 0, e) } else { e },
        Expr::Assign(id, v) => {
            let x = Box::new(expression(h, *v));
            if !h.writes@.contains(id) || guard(h.guards@, id) is Some { Expr::Unsupported }
            else if shared(h, id) {
                Expr::Let(RHS, x, Box::new(Expr::Let(EFFECT, Box::new(store(id, VALUE, Expr::Local(RHS))),
                    Box::new(Expr::Local(RHS)))))
            } else { Expr::Assign(id, x) }
        },
        Expr::Let(id, v, b) => Expr::Let(id, Box::new(expression(h, *v)), Box::new(expression(h, *b))),
        Expr::Conditional(t, a, b) => Expr::Conditional(Box::new(expression(h, *t)),
            Box::new(expression(h, *a)), Box::new(expression(h, *b))),
        Expr::Operate(op, row) => Expr::Operate(op, Box::new(fields(h, *row))),
        _ => e,
    }
}

spec fn fields(h: Hir, row: Fields) -> Fields
    decreases row
{
    match row {
        Fields::End => Fields::End,
        Fields::Field(n, e, rest) => Fields::Field(n, Box::new(expression(h, *e)), Box::new(fields(h, *rest))),
    }
}

fn expr(h: &Hir, e: &Expr) -> (out: Expr)
    ensures out == expression(*h, *e)
    decreases e
{
    match e {
        Expr::Capture(id) => Expr::Local(*id),
        Expr::Local(id) => if guarded(h, *id).is_some() { Expr::Unsupported }
            else if observable(h, *id) { one(Operator::Get(VALUE), 0, Expr::Local(*id)) } else { Expr::Local(*id) },
        Expr::Assign(id, v) => {
            let x = Box::new(expr(h, v));
            if !h.writes.contains(id) || guarded(h, *id).is_some() { Expr::Unsupported }
            else if observable(h, *id) {
                Expr::Let(RHS, x, Box::new(Expr::Let(EFFECT, Box::new(write(*id, VALUE, Expr::Local(RHS))),
                    Box::new(Expr::Local(RHS)))))
            } else { Expr::Assign(*id, x) }
        },
        Expr::Let(id, v, b) => Expr::Let(*id, Box::new(expr(h, v)), Box::new(expr(h, b))),
        Expr::Conditional(t, a, b) => Expr::Conditional(Box::new(expr(h, t)),
            Box::new(expr(h, a)), Box::new(expr(h, b))),
        Expr::Operate(op, row) => Expr::Operate(*op, Box::new(operands(h, row))),
        Expr::Atom(x) => Expr::Atom(*x),
        Expr::Function(code) => Expr::Function(*code),
        Expr::Unsupported => Expr::Unsupported,
    }
}

fn operands(h: &Hir, row: &Fields) -> (out: Fields)
    ensures out == fields(*h, *row)
    decreases row
{
    match row {
        Fields::End => Fields::End,
        Fields::Field(n, e, rest) => Fields::Field(*n, Box::new(expr(h, e)), Box::new(operands(h, rest))),
    }
}

spec fn vacant() -> Expr {
    Expr::Operate(Operator::Cell, Box::new(Fields::Field(READY, Box::new(Expr::Atom(Leaf::Bit(false))),
        Box::new(Fields::Field(VALUE, Box::new(Expr::Atom(Leaf::Uninitialized)), Box::new(Fields::End))))))
}

spec fn access(id: usize, message: usize, success: Block) -> Block {
    Block::If(Box::new(unary(Operator::Get(READY), 0, Expr::Local(id))),
        Box::new(success), Box::new(Block::Throw(Box::new(unary(Operator::ReferenceError, 0,
            Expr::Atom(Leaf::Text(message)))))), Box::new(Block::End))
}

fn check(id: usize, message: usize, success: Block) -> (out: Block)
    ensures out == access(id, message, success)
{
    let error = one(Operator::ReferenceError, 0, Expr::Atom(Leaf::Text(message)));
    Block::If(Box::new(one(Operator::Get(READY), 0, Expr::Local(id))),
        Box::new(success), Box::new(Block::Throw(Box::new(error))), Box::new(Block::End))
}

spec fn block(h: Hir, b: Block) -> Block
    decreases b
{
    match b {
        Block::Reserve(id, rest) => if guard(h.guards@, id) is None { Block::Unsupported }
            else { Block::Let(id, Box::new(vacant()), Box::new(block(h, *rest))) },
        Block::Let(id, e, rest) => {
            let x = expression(h, *e);
            let tail = Box::new(block(h, *rest));
            if guard(h.guards@, id) is Some {
                Block::Evaluate(Box::new(store(id, VALUE, x)), Box::new(Block::Evaluate(
                    Box::new(store(id, READY, Expr::Atom(Leaf::Bit(true)))), tail)))
            } else {
                Block::Let(id, Box::new(if shared(h, id) { unary(Operator::Cell, VALUE, x) } else { x }), tail)
            }
        },
        Block::Evaluate(e, rest) => {
            let tail = Box::new(block(h, *rest));
            match *e {
                Expr::Assign(id, v) if guard(h.guards@, id) is Some =>
                    Block::Let(RHS, Box::new(expression(h, *v)), Box::new(access(id, guard(h.guards@, id)->0,
                        Block::Evaluate(Box::new(store(id, VALUE, Expr::Local(RHS))), tail)))),
                _ => Block::Evaluate(Box::new(expression(h, *e)), tail),
            }
        },
        Block::If(t, a, b, rest) => Block::If(Box::new(expression(h, *t)), Box::new(block(h, *a)),
            Box::new(block(h, *b)), Box::new(block(h, *rest))),
        Block::Return(e) => match *e {
            Expr::Local(id) if guard(h.guards@, id) is Some =>
                access(id, guard(h.guards@, id)->0, Block::Return(Box::new(unary(Operator::Get(VALUE), 0, *e)))),
            _ => Block::Return(Box::new(expression(h, *e))),
        },
        Block::Throw(e) => Block::Throw(Box::new(expression(h, *e))),
        _ => b,
    }
}

fn statements(h: &Hir, b: &Block) -> (out: Block)
    ensures out == block(*h, *b)
    decreases b
{
    match b {
        Block::Reserve(id, rest) => {
            if guarded(h, *id).is_none() { return Block::Unsupported; }
            let value = Fields::Field(VALUE, Box::new(Expr::Atom(Leaf::Uninitialized)), Box::new(Fields::End));
            let fields = Fields::Field(READY, Box::new(Expr::Atom(Leaf::Bit(false))), Box::new(value));
            Block::Let(*id, Box::new(Expr::Operate(Operator::Cell, Box::new(fields))), Box::new(statements(h, rest)))
        },
        Block::Let(id, e, rest) => {
            let x = expr(h, e);
            let tail = Box::new(statements(h, rest));
            if guarded(h, *id).is_some() {
                let ready = write(*id, READY, Expr::Atom(Leaf::Bit(true)));
                Block::Evaluate(Box::new(write(*id, VALUE, x)), Box::new(Block::Evaluate(Box::new(ready), tail)))
            } else {
                let v = if observable(h, *id) { one(Operator::Cell, VALUE, x) } else { x };
                Block::Let(*id, Box::new(v), tail)
            }
        },
        Block::Evaluate(e, rest) => {
            let tail = Box::new(statements(h, rest));
            if let Expr::Assign(id, v) = &**e {
                if let Some(message) = guarded(h, *id) {
                    let assign = Block::Evaluate(Box::new(write(*id, VALUE, Expr::Local(RHS))), tail);
                    return Block::Let(RHS, Box::new(expr(h, v)), Box::new(check(*id, message, assign)));
                }
            }
            Block::Evaluate(Box::new(expr(h, e)), tail)
        },
        Block::If(t, a, b, rest) => Block::If(Box::new(expr(h, t)), Box::new(statements(h, a)),
            Box::new(statements(h, b)), Box::new(statements(h, rest))),
        Block::Return(e) => {
            if let Expr::Local(id) = &**e {
                if let Some(message) = guarded(h, *id) {
                    let read = one(Operator::Get(VALUE), 0, Expr::Local(*id));
                    return check(*id, message, Block::Return(Box::new(read)));
                }
            }
            Block::Return(Box::new(expr(h, e)))
        },
        Block::Throw(e) => Block::Throw(Box::new(expr(h, e))),
        Block::End => Block::End,
        Block::Unsupported => Block::Unsupported,
    }
}

pub closed spec fn body(h: Hir, i: int) -> Block
    decreases h.params.len() - i
{
    if i >= h.params.len() { block(h, h.body) }
    else {
        let id = h.params[i];
        let rest = body(h, i + 1);
        if shared(h, id) {
            Block::Let(id, Box::new(unary(Operator::Cell, VALUE, Expr::Local(id))), Box::new(rest))
        } else { rest }
    }
}

pub fn interpret(h: &Hir) -> (out: Block)
    ensures out == body(*h, 0)
{
    let mut b = statements(h, &h.body);
    let mut i = h.params.len();
    while i != 0
        invariant i <= h.params.len(), b == body(*h, i as int)
        decreases i
    {
        i -= 1;
        let id = h.params[i];
        if observable(h, id) {
            b = Block::Let(id, Box::new(one(Operator::Cell, VALUE, Expr::Local(id))), Box::new(b));
        }
    }
    b
}

// Each invocation starts a distinct scope. The location for a private declaration
// is its position in that activation. Assignment evaluates its RHS before the write.
proof fn assignment(h: Hir, scope: Seq<usize>, s: Store, w: World, id: usize, rhs: Expr,
    i: int, after: Store, value: Data)
    requires
        guard(h.guards@, id) is None, h.writes@.contains(id), !shared(h, id),
        position(scope, id) == Some(i), 0 <= i < after.values.len(),
        eval(expression(h, rhs), scope, s, w) == Some((after, value)),
    ensures ({
        let result = eval(expression(h, Expr::Assign(id, Box::new(rhs))), scope, s, w);
        &&& result == Some((after.set(i, value), value))
        &&& (result->0).0.values[i] == value
        &&& forall|j: int| 0 <= j < after.values.len() && j != i ==>
            (#[trigger] (result->0).0.values[j]) == after.values[j]
    })
{
    reveal_with_fuel(expression, 2);
    reveal_with_fuel(eval, 2);
}

// Replay a payload write against the accessible store just before the event.
spec fn commit(heap: Map<Data, Data>, event: Call) -> Map<Data, Data> {
    if event.operator == Operator::Set(VALUE) {
        heap.insert(event.operand.lookup(0), event.operand.lookup(1))
    } else { heap }
}

// The location of a shared declaration is the reference captured from its
// defining activation. A distinct reference denotes a distinct binding.
proof fn shared_write(scope: Seq<usize>, s: Store, w: World, id: usize, i: int,
    rhs: Expr, after: Store, value: Data, heap: Map<Data, Data>)
    requires
        position(scope, id) == Some(i), 0 <= i < s.values.len(),
        eval(rhs, scope, s, w) == Some((after, value)),
    ensures ({
        let result = eval(store(id, VALUE, rhs), scope, s, w);
        let write = Call { operator: Operator::Set(VALUE), operand: pair(s.values[i], value) };
        let next = commit(heap, (result->0).0.history.last());
        &&& result is Some
        &&& (result->0).0.history == after.history.push(write)
        &&& next.contains_key(s.values[i]) && next[s.values[i]] == value
        &&& forall|other: Data| other != s.values[i] && heap.contains_key(other) ==>
            #[trigger] next[other] == heap[other] && next.contains_key(other)
    })
{
    reveal_with_fuel(eval, 5);
    reveal_with_fuel(source::row, 5);
    reveal_with_fuel(Value::lookup, 3);
}

spec fn query(key: usize, receiver: Data) -> Call {
    Call { operator: Operator::Get(key), operand: field(0, receiver, Value::End) }
}

// A call of () => t sees the readiness of the location on entry. None is
// uninitialized, while Some(undefined) is a normal result.
proof fn guarded_read(h: Hir, c: Context, id: usize, message: usize, state: Option<Data>)
    requires
        h.captures@ == seq![id], h.params.len() == 0,
        h.body == Block::Return(Box::new(Expr::Local(id))),
        guard(h.guards@, id) == Some(message),
        (c.inputs)(0) matches Value::Atom(Leaf::Record(_, _)),
        (c.world.answer)(seq![query(READY, (c.inputs)(0))]) == bit(state is Some),
        state matches Some(x) ==> (c.world.answer)(seq![query(VALUE, (c.inputs)(0))]) == x,
    ensures source::behavior(h, c) == Some(match state {
        Some(x) => leave(Exit::Return, x, Seq::empty()),
        None => {
            let error = Call { operator: Operator::ReferenceError,
                operand: field(0, Value::Atom(Leaf::Text(message)), Value::End) };
            leave(Exit::Throw, (c.world.answer)(seq![error]), seq![error])
        },
    })
{
    assert(source::scope(h) =~= seq![id]);
    assert(position(source::scope(h), id) == Some(0int));
    reveal_with_fuel(exec, 3);
    reveal_with_fuel(eval, 4);
    reveal_with_fuel(source::row, 4);
    reveal_with_fuel(Value::lookup, 3);
}

}

#[path = "unobserved.rs"]
mod unobserved;
