use crate::data::{Answer, Contract, Facts, Kind, Leaf, Operand};
use crate::semantics::*;
use crate::structure::Value;
use vstd::prelude::*;

verus! {

pub open spec fn applies(answer: Answer, call: Call) -> bool {
    &&& answer.operator == call.operator
    &&& forall|i: int| 0 <= i < answer.operands.len() ==>
        fits(Some((#[trigger] answer.operands[i]).kind), call.operand.lookup(answer.operands[i].name as nat))
}

pub open spec fn captured(kinds: Seq<Option<Kind>>, x: Data) -> bool {
    forall|i: int| 0 <= i < kinds.len() ==> fits(#[trigger] kinds[i], environment(x).lookup(i as nat))
}

pub open spec fn satisfies(contract: Contract, x: Data) -> bool {
    fits(contract.kind, x) && captured(contract.captures@, x)
}

pub open spec fn matches_answer(a: Answer, x: Data) -> bool {
    fits(Some(a.kind), x) && captured(a.captures@, x)
}

// What a proof takes for granted.
#[derive(Clone, Copy)]
pub struct Premises<'a> {
    pub inputs: &'a Vec<Contract>,
    pub answers: &'a Vec<Answer>,
}

impl Facts {
    pub open spec fn premises_spec(&self) -> Premises<'_> {
        Premises { inputs: &self.inputs, answers: &self.answers }
    }

    #[verifier::when_used_as_spec(premises_spec)]
    pub fn premises(&self) -> (out: Premises<'_>)
        ensures out == self.premises_spec()
    {
        Premises { inputs: &self.inputs, answers: &self.answers }
    }
}

// Whether an execution respects the types of the target.
pub open spec fn admits(facts: Premises, c: Context) -> bool {
    &&& closed(c)
    &&& forall|i: int| 0 <= i < facts.inputs.len() ==> satisfies(#[trigger] facts.inputs[i], (c.inputs)(i))
    &&& forall|i: int, calls: History| 0 <= i < facts.answers.len() && calls.len() > 0
        && applies(facts.answers[i], calls.last()) ==>
            matches_answer(#[trigger] facts.answers[i], #[trigger] (c.world.answer)(calls))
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

// What is known of a value that has one of two kinds.
pub fn either(a: Kind, b: Kind) -> (out: Option<Kind>)
    ensures forall|x: Data| #[trigger] fits(Some(a), x) || fits(Some(b), x) ==> fits(out, x)
{
    if a == b { return Some(a); }
    match (a, b) {
        (Kind::Record(_) | Kind::AnyRecord, Kind::Record(_) | Kind::AnyRecord) => Some(Kind::AnyRecord),
        (Kind::Function(f) | Kind::Bare(f, _), Kind::Function(g) | Kind::Bare(g, _)) =>
            if f == g { Some(Kind::Function(f)) } else { None },
        _ => None,
    }
}

pub fn disjoint(a: Kind, b: Kind) -> (out: bool)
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

spec fn row(kinds: Seq<Option<Kind>>) -> Data
    decreases kinds.len()
{
    if kinds.len() == 0 { Value::End }
    else { Value::Field((kinds.len() - 1) as nat, Box::new(sample(kinds.last())), Box::new(row(kinds.drop_last()))) }
}

proof fn row_fits(kinds: Seq<Option<Kind>>, i: int)
    requires 0 <= i < kinds.len()
    ensures fits(kinds[i], row(kinds).lookup(i as nat))
    decreases kinds.len()
{
    reveal_with_fuel(Value::lookup, 4);
    if i < kinds.len() - 1 { row_fits(kinds.drop_last(), i); }
}

spec fn witness(kind: Option<Kind>, kinds: Seq<Option<Kind>>) -> Data {
    if let Some(Kind::Function(code)) = kind {
        function(code, Value::Atom(Leaf::Anonymous), row(kinds))
    } else { sample(kind) }
}

proof fn public_witness(kind: Option<Kind>, kinds: Seq<Option<Kind>>)
    ensures public(row(kinds)), public(witness(kind, kinds)), public(sample(kind))
    decreases kinds.len()
{
    reveal_with_fuel(public, 5);
    if kinds.len() != 0 { public_witness(kinds.last(), kinds.drop_last()); }
}

proof fn inhabits(kind: Option<Kind>, kinds: Seq<Option<Kind>>)
    requires (kind matches Some(Kind::Function(_))) || kinds.len() == 0
    ensures fits(kind, witness(kind, kinds)), captured(kinds, witness(kind, kinds))
{
    reveal_with_fuel(Value::lookup, 4);
    assert forall|j: int| 0 <= j < kinds.len() implies
        fits(#[trigger] kinds[j], environment(witness(kind, kinds)).lookup(j as nat)) by {
        row_fits(kinds, j);
    }
}

spec fn agree(a: Answer, b: Answer) -> bool {
    a.kind == b.kind && a.captures@ == b.captures@
}

fn agrees(a: &Answer, b: &Answer) -> (ok: bool)
    ensures ok ==> agree(*a, *b)
{
    if a.kind != b.kind || a.captures.len() != b.captures.len() { return false; }
    for i in 0..a.captures.len()
        invariant a.captures.len() == b.captures.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] a.captures[k]) == b.captures[k]
    {
        if a.captures[i] != b.captures[i] { return false; }
    }
    assert(a.captures@ =~= b.captures@);
    true
}

// Contradictory facts would rule out every execution and make any proof vacuous.
pub fn consistent(facts: Premises) -> (out: bool)
    ensures out ==> exists|c: Context| admits(facts, c)
{
    for i in 0..facts.inputs.len()
        invariant forall|k: int| 0 <= k < i ==> ((#[trigger] facts.inputs[k]).kind matches Some(Kind::Function(_)))
            || facts.inputs[k].captures.len() == 0
    {
        if !matches!(facts.inputs[i].kind, Some(Kind::Function(_))) && !facts.inputs[i].captures.is_empty() {
            return false;
        }
    }
    let answers = facts.answers;
    for i in 0..answers.len()
        invariant answers == facts.answers,
            forall|a: int| 0 <= a < i ==> (#[trigger] answers[a]).kind is Function || answers[a].captures.len() == 0,
            forall|a: int, b: int| 0 <= b < a < i ==>
                agree(#[trigger] answers[a], #[trigger] answers[b]) || exclusive(answers[a], answers[b])
    {
        if !matches!(answers[i].kind, Kind::Function(_)) && !answers[i].captures.is_empty() { return false; }
        for j in 0..i
            invariant i < answers.len(), answers == facts.answers, forall|b: int| 0 <= b < j ==>
                agree(answers[i as int], #[trigger] answers[b]) || exclusive(answers[i as int], answers[b])
        {
            if !agrees(&answers[i], &answers[j]) && !excludes(&answers[i], &answers[j]) { return false; }
        }
    }
    proof {
        let of = |call: Call| choose|i: int| 0 <= i < answers.len() && applies(#[trigger] answers[i], call);
        let c = Context {
            before: Seq::empty(),
            inputs: |i: int| if 0 <= i < facts.inputs.len() { witness(facts.inputs[i].kind, facts.inputs[i].captures@) } else { sample(None) },
            world: World {
                answer: |calls: History| witness(Some(answers[of(calls.last())].kind), answers[of(calls.last())].captures@),
                exception: |_: History| None,
                filled: |leaf: Leaf| false,
            },
        };
        assert(admits(facts, c)) by {
            reveal_with_fuel(Value::lookup, 4);
            assert(closed(c)) by {
                assert forall|i: int| public(#[trigger] (c.inputs)(i)) by {
                    public_witness(None, Seq::empty());
                    if 0 <= i < facts.inputs.len() {
                        public_witness(facts.inputs[i].kind, facts.inputs[i].captures@);
                    }
                }
                assert forall|h: History| public(#[trigger] (c.world.answer)(h)) by {
                    let a = answers[of(h.last())];
                    public_witness(Some(a.kind), a.captures@);
                }
            }
            assert forall|i: int| 0 <= i < facts.inputs.len() implies satisfies(#[trigger] facts.inputs[i], (c.inputs)(i)) by {
                inhabits(facts.inputs[i].kind, facts.inputs[i].captures@);
            }
            assert forall|i: int, calls: History| 0 <= i < facts.answers.len() && calls.len() > 0
                && applies(facts.answers[i], calls.last()) implies
                    matches_answer(#[trigger] facts.answers[i], #[trigger] (c.world.answer)(calls)) by {
                let k = of(calls.last());
                assert(applies(answers[k], calls.last()));
                assert(agree(answers[k], answers[i]) || exclusive(answers[k], answers[i])
                    || exclusive(answers[i], answers[k]));
                inhabits(Some(answers[i].kind), answers[i].captures@);
            }
        }
    }
    true
}

}
