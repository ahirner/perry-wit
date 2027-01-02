use crate::data::{Answer, Facts, Kind, Leaf, Operand};
use crate::semantics::*;
use crate::structure::Value;
use vstd::prelude::*;

verus! {

pub open spec fn applies(answer: Answer, call: Call) -> bool {
    &&& answer.operator == call.operator
    &&& forall|i: int| 0 <= i < answer.operands.len() ==>
        fits(Some((#[trigger] answer.operands[i]).kind), call.operand.lookup(answer.operands[i].name as nat))
}

// Whether an execution respects the types of the target.
pub open spec fn admits(facts: &Facts, c: Context) -> bool {
    &&& forall|i: int| 0 <= i < facts.inputs.len() ==> fits(#[trigger] facts.inputs[i], (c.inputs)(i))
    &&& forall|i: int, calls: History| 0 <= i < facts.answers.len() && calls.len() > 0
        && applies(facts.answers[i], calls.last()) ==>
            fits(Some((#[trigger] facts.answers[i]).kind), #[trigger] (c.world.answer)(calls))
}

spec fn sample(kind: Option<Kind>) -> Data {
    match kind {
        None | Some(Kind::Undefined) => Value::Atom(Leaf::Undefined),
        Some(Kind::Null) => Value::Atom(Leaf::Null),
        Some(Kind::Boolean) => bit(false),
        Some(Kind::Number) => Value::Atom(Leaf::Number(0)),
        Some(Kind::Text) => Value::Atom(Leaf::Text(0)),
        Some(Kind::BigInt) => Value::Atom(Leaf::BigInt(0)),
        Some(Kind::Record(layout)) => Value::Atom(Leaf::Record(layout, 0)),
        Some(Kind::AnyRecord) => Value::Atom(Leaf::Record(0, 0)),
        Some(Kind::Function(code)) => bare(code, Leaf::Anonymous),
        Some(Kind::Bare(code, identity)) => bare(code, identity),
    }
}

fn disjoint(a: Kind, b: Kind) -> (out: bool)
    ensures out ==> forall|x: Data| !(#[trigger] fits(Some(a), x) && fits(Some(b), x))
{
    match (a, b) {
        (Kind::AnyRecord, Kind::Record(_)) | (Kind::Record(_), Kind::AnyRecord) => false,
        (Kind::Bare(f, x), Kind::Bare(g, y)) => f != g || x != y,
        (Kind::Function(f) | Kind::Bare(f, _), Kind::Function(g) | Kind::Bare(g, _)) => f != g,
        _ => a != b,
    }
}

spec fn exclusive(a: Answer, b: Answer) -> bool {
    forall|call: Call| !(#[trigger] applies(a, call) && applies(b, call))
}

// Whether no operation has operands to which both answers apply.
fn excludes(a: &Answer, b: &Answer) -> (out: bool)
    ensures out ==> exclusive(*a, *b)
{
    if a.operator != b.operator { return true; }
    for i in 0..a.operands.len() {
        for j in 0..b.operands.len()
            invariant i < a.operands.len()
        {
            let (x, y) = (a.operands[i], b.operands[j]);
            if x.name == y.name && disjoint(x.kind, y.kind) {
                proof {
                    assert forall|call: Call| !(#[trigger] applies(*a, call) && applies(*b, call)) by {
                        let value = call.operand.lookup(x.name as nat);
                        if applies(*a, call) && applies(*b, call) {
                            assert(fits(Some(a.operands[i as int].kind), value));
                            assert(fits(Some(b.operands[j as int].kind), value));
                        }
                    }
                }
                return true;
            }
        }
    }
    false
}

// Facts that contradict each other would admit no execution and prove anything.
pub fn consistent(facts: &Facts) -> (out: bool)
    ensures out ==> exists|c: Context| admits(facts, c)
{
    let answers = &facts.answers;
    for i in 0..answers.len()
        invariant answers == &facts.answers, forall|a: int, b: int| 0 <= b < a < i ==>
            (#[trigger] answers[a]).kind == (#[trigger] answers[b]).kind || exclusive(answers[a], answers[b])
    {
        for j in 0..i
            invariant i < answers.len(), answers == &facts.answers, forall|b: int| 0 <= b < j ==>
                answers[i as int].kind == (#[trigger] answers[b]).kind || exclusive(answers[i as int], answers[b])
        {
            if answers[i].kind != answers[j].kind && !excludes(&answers[i], &answers[j]) { return false; }
        }
    }
    proof {
        let of = |call: Call| choose|i: int| 0 <= i < answers.len() && applies(#[trigger] answers[i], call);
        let c = Context {
            inputs: |i: int| if 0 <= i < facts.inputs.len() { sample(facts.inputs[i]) } else { sample(None) },
            world: World {
                answer: |calls: History| sample(Some(answers[of(calls.last())].kind)),
                filled: |leaf: Leaf| false,
            },
        };
        assert(admits(facts, c)) by {
            reveal_with_fuel(Value::lookup, 4);
            assert forall|i: int, calls: History| 0 <= i < facts.answers.len() && calls.len() > 0
                && applies(facts.answers[i], calls.last()) implies
                    fits(Some((#[trigger] facts.answers[i]).kind), #[trigger] (c.world.answer)(calls)) by {
                let k = of(calls.last());
                assert(applies(answers[k], calls.last()));
                assert(answers[k].kind == answers[i].kind || exclusive(answers[k], answers[i])
                    || exclusive(answers[i], answers[k]));
            }
        }
    }
    true
}

}
