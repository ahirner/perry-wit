use crate::data::*;
use crate::env::resolve;
use crate::known::{compare, truth};
use crate::layout::{member, rank, slots};
use crate::records::{Field, Leaf, Row};
use crate::source;
use crate::structure::{Shape, Value};
use crate::target;
use crate::trace::{self, Event, Inputs, Unknown, World};
use crate::validator::{agrees, quiet, validate};
use vstd::prelude::*;

verus! {

spec fn first_holds() -> Inputs {
    |i: int| Unknown { bit: i == 0, token: Some(i as usize) }
}

spec fn mute() -> World {
    |calls| trace::silent()
}

spec fn expected(wrong: bool) -> Seq<Event> {
    let right = Row::Cons(Field { name: 2, value: 1, rank: 0 }, Box::new(Row::End));
    let row = Row::Cons(Field { name: 1, value: 0, rank: 1 }, Box::new(right));
    seq![
        Event::Argument(0, Scalar::Bit), Event::Argument(1, Scalar::Bit),
        Event::Literal(Literal::Bit(true)), Event::Allocate(row),
        Event::Project(3, if wrong { 2 } else { 1 }),
    ]
}

proof fn meaning(wrong: bool)
    ensures
        trace::signature(expected(wrong), 2) is Some,
        trace::evaluate(expected(wrong), first_holds(), mute()).env[4]
            == Value::Atom(Leaf::Bit(!wrong)),
{
    reveal_with_fuel(trace::signature, 6);
    reveal_with_fuel(Row::infer, 3);
    reveal_with_fuel(Shape::member, 3);
    reveal_with_fuel(trace::evaluate, 6);
    reveal_with_fuel(Row::make, 3);
    reveal_with_fuel(Value::lookup, 2);
    assert(trace::signature(expected(wrong), 2) is Some);
}

// const r = { right: b, left: a }; return r.left
fn source_example() -> (h: Hir)
    ensures
        h.symbol == 1, h.params.len() == 2, h.params[0].ty == Sort::Bit, h.params[1].ty == Sort::Bit,
        source::interpret(h) is Some,
        source::interpret(h).unwrap().code == expected(false),
        source::interpret(h).unwrap().output() == Some(4usize),
{
    let a = Def { id: 11, ty: Sort::Bit };
    let b = Def { id: 12, ty: Sort::Bit };
    let h = Hir {
        symbol: 1,
        params: vec![a, b],
        body: vec![
            HirOp::Use(12), HirOp::Use(11), HirOp::Object(vec![2, 1]),
            HirOp::Bind(13), HirOp::Use(13), HirOp::Get(1),
        ],
    };
    proof {
        reveal_with_fuel(source::parameters, 3);
        reveal_with_fuel(source::run, 7);
        reveal_with_fuel(resolve, 3);
        reveal_with_fuel(source::fields, 3);
        let s = source::interpret(h);
        assert(s is Some);
        assert(s.unwrap().code =~= expected(false));
        assert(s.unwrap().output() == Some(4usize));
    }
    h
}

fn target_example(wrong: bool, params: Ghost<Seq<Def>>) -> (m: Mir)
    requires params@.len() == 2, params@[0].ty == Sort::Bit, params@[1].ty == Sort::Bit
    ensures
        m.symbol == 1,
        target::interpret(m, params@) is Some,
        target::interpret(m, params@).unwrap().code == expected(wrong),
        target::interpret(m, params@).unwrap().pc == target::Pc::Returned(4),
{
    let m = Mir {
        symbol: 1, linkage: Linkage::Export, entry: 0, parameters: vec![0, 1],
        inputs: vec![Sort::Bit, Sort::Bit], output: Sort::Bit,
        args: vec![Def { id: 21, ty: Sort::Bit }, Def { id: 22, ty: Sort::Bit }],
        layouts: vec![vec![Slot { name: 1, ty: Sort::Bit }, Slot { name: 2, ty: Sort::Bit }]],
        body: vec![
            MirOp::Alloc(Def { id: 23, ty: Sort::Record(0) }, vec![21, 22], vec![1, 0]),
            MirOp::FieldGet(Def { id: 24, ty: Sort::Bit }, 23, if wrong { 2 } else { 1 }),
            MirOp::Return(24),
        ],
    };
    proof {
        reveal_with_fuel(resolve, 3);
        reveal_with_fuel(target::entry, 3);
        reveal_with_fuel(target::run, 4);
        reveal_with_fuel(member, 3);
        reveal_with_fuel(rank, 3);
        reveal_with_fuel(slots, 3);
        assert(target::entry(m, params@, 2) is Some);
        assert(target::run(m, params@, 1) is Some);
        assert(target::run(m, params@, 2) is Some);
        let t = target::interpret(m, params@);
        assert(t is Some);
        assert(t.unwrap().code =~= expected(wrong));
        assert(t.unwrap().pc == target::Pc::Returned(4));
    }
    m
}

fn select(wrong: bool) {
    let h = source_example();
    let m = target_example(wrong, Ghost(h.params@));
    let verdict = validate(&h, &m);
    proof {
        meaning(false);
        meaning(wrong);
        assert(source::supported(h));
        assert(target::well_formed(m, h.params@));
        if wrong { assert(!agrees(h, m, first_holds(), mute())); }
        else {
            assert forall|inputs: Inputs, world: World| #[trigger] agrees(h, m, inputs, world) by {}
            assert forall|inputs: Inputs, world: World|
                (#[trigger] source::behavior(h, inputs, world)).0.len() == 0 by {
                reveal_with_fuel(trace::evaluate, 6);
            }
            assert(quiet(h));
        }
        assert(verdict is Proven == !wrong);
        assert(verdict is Rejected == wrong);
    }
}

// Reversing the incoming edges preserves the K1 shape and flips the result.
proof fn incoming_edges(guard: bool)
{
    let yes = Row::Cons(Field { name: 7, value: 1, rank: 0 }, Box::new(Row::End));
    let no = Row::Cons(Field { name: 7, value: 2, rank: 0 }, Box::new(Row::End));
    let code = seq![
        Event::Argument(0, Scalar::Bit),
        Event::Literal(Literal::Bit(true)), Event::Literal(Literal::Bit(false)),
        Event::Allocate(yes), Event::Allocate(no),
        Event::Join(0, 3, 4), Event::Join(0, 4, 3),
        Event::Project(5, 7), Event::Project(6, 7),
    ];
    let inputs = |i: int| Unknown { bit: guard, token: Some(i as usize) };
    reveal_with_fuel(trace::signature, 10);
    reveal_with_fuel(Row::infer, 2);
    reveal_with_fuel(Shape::member, 3);
    reveal_with_fuel(trace::evaluate, 10);
    reveal_with_fuel(Row::make, 2);
    reveal_with_fuel(Value::lookup, 2);
    reveal_with_fuel(Value::shape, 5);
    assert(trace::signature(code, 1) is Some);
    let values = trace::evaluate(code, inputs, mute()).env;
    assert(values[5].shape() == values[6].shape());
    assert(values[7] == Value::Atom(Leaf::Bit(guard)));
    assert(values[8] == Value::Atom(Leaf::Bit(!guard)));
}

proof fn numbers()
{
    let (zero, negative_zero) = (Leaf::Number(0), Leaf::Number(0x8000_0000_0000_0000));
    let (one, two) = (Leaf::Number(0x3ff0_0000_0000_0000), Leaf::Number(0x4000_0000_0000_0000));
    let (minus_one, nan) = (Leaf::Number(0xbff0_0000_0000_0000), Leaf::Number(0x7ff8_0000_0000_0000));
    assert(compare(Relation::Less, one, two) == Some(true));
    assert(compare(Relation::Less, minus_one, zero) == Some(true));
    assert(compare(Relation::Equal, zero, negative_zero) == Some(true));
    assert(compare(Relation::Equal, nan, nan) == Some(false));
    assert(compare(Relation::Equal, Leaf::Constant(1), Leaf::Constant(1)) == Some(true));
    assert(compare(Relation::Less, Leaf::Input(0), one) is None);
    assert(truth(negative_zero) == Some(false) && truth(nan) == Some(false) && truth(one) == Some(true));
}

// f(); g() and g(); f() differ even when both results are dropped.
proof fn order(f: Operator, g: Operator)
    requires f is Named, g is Named, f != g
{
    let code = |x: Operator, y: Operator| seq![
        Event::Literal(Literal::Bit(true)), Event::Allocate(Row::End),
        Event::Operate(0, x, 1), Event::Operate(0, y, 1),
    ];
    reveal_with_fuel(trace::evaluate, 5);
    let (a, b) = (
        trace::evaluate(code(f, g), first_holds(), mute()),
        trace::evaluate(code(g, f), first_holds(), mute()),
    );
    assert(a.calls[0].operator == f && b.calls[0].operator == g);
    assert(a.calls != b.calls);
}

// An operation behind a false guard leaves no trace and has no answer.
proof fn unreached(f: Operator)
    requires f is Named
{
    let code = seq![
        Event::Literal(Literal::Bit(false)), Event::Allocate(Row::End), Event::Operate(0, f, 1),
    ];
    reveal_with_fuel(trace::evaluate, 4);
    let world: World = |calls| Unknown { bit: true, token: Some(7) };
    assert(trace::evaluate(code, first_holds(), world).calls.len() == 0);
    assert(trace::evaluate(code, first_holds(), world).env[2]
        == trace::scalar(trace::kind(f), trace::silent()));
}

// return a + 1
fn increment() {
    let (plus, one) = (Operator::Named(31, Scalar::Opaque), Literal::Number(0x3ff0_0000_0000_0000));
    let h = Hir {
        symbol: 1,
        params: vec![Def { id: 11, ty: Sort::Opaque }],
        body: vec![
            HirOp::Use(11), HirOp::Literal(one), HirOp::Object(vec![0, 1]), HirOp::Operate(plus),
        ],
    };
    let m = Mir {
        symbol: 1, linkage: Linkage::Export, entry: 0, parameters: vec![0], inputs: vec![Sort::Opaque], output: Sort::Opaque,
        args: vec![Def { id: 21, ty: Sort::Opaque }],
        layouts: vec![vec![Slot { name: 0, ty: Sort::Opaque }, Slot { name: 1, ty: Sort::Opaque }]],
        body: vec![
            MirOp::Constant(Def { id: 22, ty: Sort::Opaque }, one),
            MirOp::Alloc(Def { id: 23, ty: Sort::Record(0) }, vec![21, 22], vec![0, 1]),
            MirOp::Operate(Def { id: 24, ty: Sort::Opaque }, plus, 23),
            MirOp::Return(24),
        ],
    };
    let verdict = validate(&h, &m);
    proof {
        reveal_with_fuel(source::parameters, 2);
        reveal_with_fuel(source::run, 5);
        reveal_with_fuel(source::fields, 3);
        reveal_with_fuel(target::entry, 2);
        reveal_with_fuel(target::run, 5);
        reveal_with_fuel(resolve, 4);
        reveal_with_fuel(rank, 3);
        reveal_with_fuel(slots, 3);
        let code = source::interpret(h).unwrap().code;
        assert(target::interpret(m, h.params@).unwrap().code =~= code);
        assert(source::behavior(h, first_holds(), mute()).0.len() == 1) by {
            reveal_with_fuel(trace::evaluate, 6);
        }
        assert(!(verdict is Proven));
    }
}

}
