use crate::data::*;
use crate::env::resolve;
use crate::layout::{member, rank, slots};
use crate::records::{Field, Leaf, Row};
use crate::source;
use crate::structure::{Shape, Value};
use crate::target;
use crate::trace::{self, Event};
use crate::validator::{agrees, validate};
use vstd::prelude::*;

verus! {

spec fn expected(wrong: bool) -> Seq<Event> {
    let right = Row::Cons(Field { name: 2, value: 1, rank: 0 }, Box::new(Row::End));
    let row = Row::Cons(Field { name: 1, value: 0, rank: 1 }, Box::new(right));
    seq![
        Event::Argument(0), Event::Argument(1), Event::Allocate(row),
        Event::Project(2, if wrong { 2 } else { 1 }),
    ]
}

proof fn meaning(wrong: bool)
    ensures
        trace::signature(expected(wrong), 2) is Some,
        trace::evaluate(expected(wrong), seq![true, false])[3] == Value::Atom(Leaf::Bit(!wrong)),
{
    reveal_with_fuel(trace::signature, 5);
    reveal_with_fuel(Row::infer, 3);
    reveal_with_fuel(Shape::member, 3);
    reveal_with_fuel(trace::evaluate, 5);
    reveal_with_fuel(Row::make, 3);
    reveal_with_fuel(Value::lookup, 2);
    assert(trace::signature(expected(wrong), 2) is Some);
    trace::preservation(expected(wrong), seq![true, false], 2);
}

// const r = { right: b, left: a }; return r.left
fn source_example() -> (h: Hir)
    ensures
        h.symbol == 1, h.params.len() == 2,
        source::interpret(h) is Some,
        source::interpret(h).unwrap().code == expected(false),
        source::interpret(h).unwrap().output() == Some(3usize),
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
        assert(s.unwrap().output() == Some(3usize));
    }
    h
}

fn target_example(wrong: bool) -> (m: Mir)
    ensures
        m.symbol == 1, m.inputs.len() == 2,
        target::interpret(m) is Some,
        target::interpret(m).unwrap().code == expected(wrong),
        target::interpret(m).unwrap().pc == target::Pc::Returned(3),
{
    let m = Mir {
        symbol: 1, entry: 0,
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
        assert(target::entry(m, 2) is Some);
        assert(target::run(m, 1) is Some);
        assert(target::run(m, 2) is Some);
        let t = target::interpret(m);
        assert(t is Some);
        assert(t.unwrap().code =~= expected(wrong));
        assert(t.unwrap().pc == target::Pc::Returned(3));
    }
    m
}

fn select(wrong: bool) {
    let h = source_example();
    let m = target_example(wrong);
    let ok = validate(&h, &m);
    proof {
        meaning(false);
        meaning(wrong);
        if wrong { assert(expected(wrong)[3] != expected(false)[3]); }
        assert(source::supported(h));
        assert(target::well_formed(m));
        let input = seq![true, false];
        assert(source::result(h, input) == Value::Atom(Leaf::Bit(true)));
        assert(target::result(m, input) == Value::Atom(Leaf::Bit(!wrong)));
        if wrong { assert(!agrees(h, m, input)); }
        else {
            assert forall|input: Seq<bool>| input.len() == 2 implies #[trigger] agrees(h, m, input) by {
                trace::preservation(expected(false), input, 2);
            }
        }
        assert(ok == !wrong);
    }
}

// Reversing the incoming edges preserves the K1 shape and flips the result.
proof fn incoming_edges(guard: bool)
{
    let yes = Row::Cons(Field { name: 7, value: 1, rank: 0 }, Box::new(Row::End));
    let no = Row::Cons(Field { name: 7, value: 2, rank: 0 }, Box::new(Row::End));
    let code = seq![
        Event::Argument(0), Event::Literal(true), Event::Literal(false),
        Event::Allocate(yes), Event::Allocate(no),
        Event::Join(0, 3, 4), Event::Join(0, 4, 3),
        Event::Project(5, 7), Event::Project(6, 7),
    ];
    reveal_with_fuel(trace::signature, 10);
    reveal_with_fuel(Row::infer, 2);
    reveal_with_fuel(Shape::member, 3);
    reveal_with_fuel(trace::evaluate, 10);
    reveal_with_fuel(Row::make, 2);
    reveal_with_fuel(Value::lookup, 2);
    reveal_with_fuel(Value::shape, 5);
    assert(trace::signature(code, 1) is Some);
    trace::preservation(code, seq![guard], 1);
    let values = trace::evaluate(code, seq![guard]);
    assert(values[5].shape() == values[6].shape());
    assert(values[7] == Value::Atom(Leaf::Bit(guard)));
    assert(values[8] == Value::Atom(Leaf::Bit(!guard)));
}

}
