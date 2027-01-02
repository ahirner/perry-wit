use crate::data::{Answer, Kind, Leaf, Operand, Operator};
use crate::facts::{Premises, admits, applies, either};
use crate::semantics::*;
use crate::structure::Value;
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::{group_hash_axioms, hash_map_wf};

verus! {

broadcast use group_hash_axioms;

pub enum Stop {
    Unsupported,
    Budget,
    // The cell in this slot cannot be private.
    Shared(usize),
}

// The index of a term.
pub type Term = usize;

// A term refers to earlier terms, so equal indices have equal meanings.
#[derive(Structural, PartialEq, Eq, Hash, Clone, Copy)]
pub enum Node {
    Atom(Leaf),
    Input(usize),
    // A function that captures nothing, with its identity.
    Bare(usize, Leaf),
    // A reference to a private cell.
    Private(usize),
    Environment(Term),
    End,
    Field(usize, Term, Term),
    Choose(Term, Term, Term),
    Start,
    // The history after an operation, and its result.
    Perform(Operator, Term, Term),
    Result(Operator, Term, Term),
    Raised(Term),
    Payload(Term),
}

pub enum Meaning {
    Value(Data),
    History(History),
}

impl Meaning {
    pub open spec fn value(self) -> Data {
        match self { Self::Value(x) => x, _ => Value::End }
    }

    pub open spec fn calls(self) -> History {
        match self { Self::History(h) => h, _ => Seq::empty() }
    }

    pub open spec fn holds(self) -> bool {
        self == Self::Value(bit(true))
    }
}

pub open spec fn is_bit(m: Meaning) -> bool {
    m == Meaning::Value(bit(true)) || m == Meaning::Value(bit(false))
}

pub const FALSE: Term = 0;
pub const TRUE: Term = 1;
pub const END: Term = 2;
pub const START: Term = 3;

impl Node {
    pub open spec fn below(self, n: int) -> bool {
        match self {
            Self::Atom(_) | Self::Input(_) | Self::Bare(_, _) | Self::Private(_) | Self::End | Self::Start => true,
            Self::Environment(a) | Self::Raised(a) | Self::Payload(a) => a < n,
            Self::Field(_, a, b) | Self::Perform(_, a, b) | Self::Result(_, a, b) => a < n && b < n,
            Self::Choose(t, a, b) => t < n && a < n && b < n,
        }
    }
}

// The meaning of a node, given the meaning of each term that it refers to.
pub open spec fn denote(node: Node, c: Context, at: spec_fn(Term) -> Meaning) -> Meaning {
    match node {
        Node::Atom(leaf) => Meaning::Value(Value::Atom(leaf)),
        Node::Input(k) => Meaning::Value((c.inputs)(k as int)),
        Node::Bare(code, identity) => Meaning::Value(bare(code, identity)),
        Node::Private(slot) => Meaning::Value(private(slot)),
        Node::Environment(f) => Meaning::Value(environment(at(f).value())),
        Node::End => Meaning::Value(Value::End),
        Node::Field(name, x, rest) => Meaning::Value(field(name, at(x).value(), at(rest).value())),
        Node::Choose(t, a, b) => if at(t).holds() { at(a) } else { at(b) },
        Node::Start => Meaning::History(c.before),
        Node::Raised(h) => Meaning::Value(bit(exception(c.world, at(h).calls()) is Some)),
        Node::Payload(h) => Meaning::Value(match exception(c.world, at(h).calls()) {
            Some(x) => x, None => Value::End,
        }),
        Node::Perform(operator, x, h) =>
            Meaning::History(perform(operator, at(x).value(), at(h).calls(), c.world).0),
        Node::Result(operator, x, h) =>
            Meaning::Value(perform(operator, at(x).value(), at(h).calls(), c.world).1),
    }
}

pub open spec fn meaning(nodes: Seq<Node>, i: int, c: Context) -> Meaning
    decreases i
{
    if 0 <= i < nodes.len() {
        denote(nodes[i], c, |j: Term| if j < i { meaning(nodes, j as int, c) } else { Meaning::Value(Value::End) })
    } else { Meaning::Value(Value::End) }
}

pub open spec fn reads(nodes: Seq<Node>, c: Context) -> spec_fn(Term) -> Meaning {
    |j: Term| meaning(nodes, j as int, c)
}

proof fn unfold(nodes: Seq<Node>, i: int, c: Context)
    requires 0 <= i < nodes.len(), nodes[i].below(i)
    ensures meaning(nodes, i, c) == denote(nodes[i], c, reads(nodes, c))
{
}

proof fn all_unfold(nodes: Seq<Node>)
    requires forall|i: int| 0 <= i < nodes.len() ==> (#[trigger] nodes[i]).below(i)
    ensures forall|i: int, c: Context| 0 <= i < nodes.len() ==>
        #[trigger] meaning(nodes, i, c) == denote(nodes[i], c, reads(nodes, c))
{
    assert forall|i: int, c: Context| 0 <= i < nodes.len() implies
        #[trigger] meaning(nodes, i, c) == denote(nodes[i], c, reads(nodes, c)) by {
        assert(nodes[i].below(i));
        unfold(nodes, i, c);
    }
}

proof fn stable(a: Seq<Node>, b: Seq<Node>, i: int, c: Context)
    requires a.is_prefix_of(b), 0 <= i < a.len(), forall|k: int| 0 <= k < a.len() ==> (#[trigger] a[k]).below(k)
    ensures meaning(a, i, c) == meaning(b, i, c)
    decreases i
{
    assert forall|j: Term| j < i implies meaning(a, j as int, c) == meaning(b, j as int, c) by {
        stable(a, b, j as int, c);
    }
    assert(a[i].below(i));
    unfold(a, i, c);
    unfold(b, i, c);
}

spec fn is_choice(nodes: Seq<Node>, i: Term, t: Term, a: Term, b: Term) -> bool {
    &&& i < nodes.len() && t < nodes.len() && a < nodes.len() && b < nodes.len()
    &&& forall|c: Context| #[trigger] meaning(nodes, i as int, c)
            == if meaning(nodes, t as int, c).holds() { meaning(nodes, a as int, c) } else { meaning(nodes, b as int, c) }
}

spec fn is_restriction(nodes: Seq<Node>, i: Term, x: Term, given: Term) -> bool {
    &&& i < nodes.len() && x < nodes.len() && given < nodes.len()
    &&& forall|c: Context| meaning(nodes, given as int, c).holds()
            ==> #[trigger] meaning(nodes, i as int, c) == meaning(nodes, x as int, c)
}

pub open spec fn decides(i: Meaning, node: Node, c: Context, at: spec_fn(Term) -> Meaning) -> bool {
    node matches Node::Result(operator, x, _) && (decided(operator, at(x).value(), c.world) matches Some(r)
        && i == Meaning::Value(r))
}

spec fn is_decision(nodes: Seq<Node>, facts: Premises, i: Term, r: Term) -> bool {
    &&& i < nodes.len() && r < nodes.len()
    &&& forall|c: Context| admits(facts, c)
            ==> decides(#[trigger] meaning(nodes, i as int, c), nodes[r as int], c, reads(nodes, c))
}

proof fn all_stable(a: Seq<Node>, b: Seq<Node>)
    requires a.is_prefix_of(b), forall|k: int| 0 <= k < a.len() ==> (#[trigger] a[k]).below(k)
    ensures
        forall|i: int, c: Context|
            #![trigger meaning(a, i, c)]
            #![trigger meaning(b, i, c)]
            0 <= i < a.len() ==> meaning(a, i, c) == meaning(b, i, c),
        forall|i: Term, t: Term, x: Term, y: Term| is_choice(a, i, t, x, y) ==> #[trigger] is_choice(b, i, t, x, y),
        forall|i: Term, x: Term, given: Term| is_restriction(a, i, x, given) ==> #[trigger] is_restriction(b, i, x, given),
        forall|facts: Premises, i: Term, r: Term| is_decision(a, facts, i, r) ==> #[trigger] is_decision(b, facts, i, r),
{
    assert forall|i: int, c: Context|
        #![trigger meaning(a, i, c)]
        #![trigger meaning(b, i, c)]
        0 <= i < a.len() implies meaning(a, i, c) == meaning(b, i, c) by { stable(a, b, i, c); }
    assert forall|i: Term, t: Term, x: Term, y: Term| is_choice(a, i, t, x, y) implies
        #[trigger] is_choice(b, i, t, x, y) by {}
    assert forall|i: Term, x: Term, given: Term| is_restriction(a, i, x, given) implies
        #[trigger] is_restriction(b, i, x, given) by {}
    assert forall|facts: Premises, i: Term, r: Term| is_decision(a, facts, i, r) implies
        #[trigger] is_decision(b, facts, i, r) by {
        assert(a[r as int].below(r as int));
        assert forall|c: Context| admits(facts, c) implies
            decides(#[trigger] meaning(b, i as int, c), b[r as int], c, reads(b, c)) by {
            assert(decides(meaning(a, i as int, c), a[r as int], c, reads(a, c)));
        }
    }
}

// The tables of earlier results only save work. `index` needs no invariant, because
// `intern` compares the node that it finds.
pub struct Terms<'a> {
    pub nodes: Vec<Node>,
    pub kinds: Vec<Option<Kind>>,
    // A private cell to which the value can refer.
    pub mentions: Vec<Option<usize>>,
    pub facts: Premises<'a>,
    pub index: HashMap<Node, Term>,
    pub chosen: HashMap<(Term, Term, Term), Term>,
    pub restricted: HashMap<(Term, Term), Term>,
    // By the term that performs the operation.
    pub decisions: HashMap<Term, Term>,
    pub budget: usize,
}

impl<'a> Terms<'a> {
    #[verifier::inline]
    pub open spec fn count(self) -> nat { self.nodes.len() as nat }

    #[verifier::inline]
    pub open spec fn at(self, i: Term, c: Context) -> Meaning {
        meaning(self.nodes@, i as int, c)
    }

    #[verifier::inline]
    pub open spec fn holds(self, i: Term, c: Context) -> bool {
        self.at(i, c).holds()
    }

    #[verifier::inline]
    pub open spec fn value(self, i: Term, c: Context) -> Data {
        self.at(i, c).value()
    }

    pub closed spec fn valid(self) -> bool {
        &&& self.nodes.len() > START && self.kinds.len() == self.nodes.len() && self.mentions.len() == self.nodes.len()
        &&& self.nodes[FALSE as int] == Node::Atom(Leaf::Bit(false))
        &&& self.nodes[TRUE as int] == Node::Atom(Leaf::Bit(true))
        &&& self.nodes[END as int] == Node::End
        &&& self.nodes[START as int] == Node::Start
        &&& hash_map_wf(&self.chosen) && hash_map_wf(&self.restricted) && hash_map_wf(&self.decisions)
        &&& forall|i: int| 0 <= i < self.nodes.len() ==> (#[trigger] self.nodes[i]).below(i)
        &&& forall|i: int, c: Context| 0 <= i < self.nodes.len() && admits(self.facts, c)
                ==> fits(#[trigger] self.kinds[i], (#[trigger] meaning(self.nodes@, i, c)).value())
        &&& forall|i: int, c: Context| 0 <= i < self.nodes.len() && admits(self.facts, c)
                && #[trigger] self.mentions[i] is None ==> public((#[trigger] meaning(self.nodes@, i, c)).value())
        &&& forall|k: (Term, Term, Term)| #[trigger] self.chosen@.contains_key(k)
                ==> is_choice(self.nodes@, self.chosen@[k], k.0, k.1, k.2)
        &&& forall|k: (Term, Term)| #[trigger] self.restricted@.contains_key(k)
                ==> is_restriction(self.nodes@, self.restricted@[k], k.0, k.1)
        &&& forall|r: Term| #[trigger] self.decisions@.contains_key(r)
                ==> is_decision(self.nodes@, self.facts, self.decisions@[r], r)
    }

    pub closed spec fn extends(self, old: Self) -> bool {
        self.valid() && self.facts == old.facts && old.nodes@.is_prefix_of(self.nodes@)
    }

    pub broadcast proof fn extended(self, old: Self)
        requires #[trigger] self.extends(old)
        ensures self.valid(), self.facts == old.facts, old.count() <= self.count()
    {
    }

    // A term means what its node says about earlier terms.
    pub proof fn unfolds(self, i: Term)
        requires self.valid(), i < self.count()
        ensures
            self.nodes[i as int].below(i as int),
            forall|c: Context| #[trigger] self.at(i, c) == denote(self.nodes[i as int], c, reads(self.nodes@, c)),
    {
        all_unfold(self.nodes@);
    }

    pub broadcast proof fn keeps(self, old: Self, i: Term, c: Context)
        requires #[trigger] self.extends(old), i < old.count()
        ensures #[trigger] self.at(i, c) == old.at(i, c), i < self.count()
    {
        stable(old.nodes@, self.nodes@, i as int, c);
    }

    pub broadcast proof fn grows(self, mid: Self, old: Self)
        requires #[trigger] self.extends(mid), #[trigger] mid.extends(old)
        ensures self.extends(old)
    {
    }

    pub broadcast proof fn same(self)
        requires #[trigger] self.valid()
        ensures self.extends(self), self.count() > START
    {
    }

    pub broadcast proof fn constants(self, c: Context)
        requires self.valid()
        ensures
            #![trigger self.at(FALSE, c)]
            #![trigger self.at(TRUE, c)]
            #![trigger self.at(END, c)]
            #![trigger self.at(START, c)]
            self.at(FALSE, c) == Meaning::Value(bit(false)),
            self.at(TRUE, c) == Meaning::Value(bit(true)),
            self.at(END, c) == Meaning::Value(Value::End),
            self.at(START, c) == Meaning::History(c.before),
    {
    }

    pub fn kind(&self, x: Term) -> (kind: Option<Kind>)
        requires self.valid(), x < self.count()
        ensures forall|c: Context| admits(self.facts, c) ==> fits(kind, (#[trigger] self.at(x, c)).value())
    {
        assert(self.kinds[x as int] == self.kinds[x as int]);
        self.kinds[x]
    }

    fn mention(&self, node: Node) -> (slot: Option<usize>)
        requires self.valid(), node.below(self.nodes.len() as int)
        ensures slot is None ==> forall|c: Context| admits(self.facts, c) ==>
            public((#[trigger] denote(node, c, reads(self.nodes@, c))).value())
    {
        broadcast use public_part;
        reveal_with_fuel(public, 5);
        match node {
            Node::Private(slot) => Some(slot),
            Node::Environment(x) | Node::Result(Operator::Closure(_), x, _) => self.mentions[x],
            Node::Field(_, a, b) | Node::Choose(_, a, b) => match self.mentions[a] {
                None => self.mentions[b],
                slot => slot,
            },
            _ => None,
        }
    }

    pub fn published(&self, x: Term) -> (out: Result<(), Stop>)
        requires self.valid(), x < self.count()
        ensures out is Ok ==> forall|c: Context| admits(self.facts, c) ==> public((#[trigger] self.at(x, c)).value())
    {
        match self.mentions[x] {
            Some(slot) => Err(Stop::Shared(slot)),
            None => Ok(()),
        }
    }

    pub fn applies(&self, answer: &Answer, operator: Operator, x: Term) -> (b: bool)
        requires self.valid(), x < self.count(), !(operator is Apply || operator is Closure)
        ensures b ==> forall|c: Context| admits(self.facts, c) ==>
            applies(*answer, called(operator, (#[trigger] self.at(x, c)).value()))
    {
        reveal_with_fuel(Value::lookup, 2);
        if answer.operator != operator { return false; }
        for i in 0..answer.operands.len()
            invariant
                self.valid(), x < self.count(), !(operator is Apply || operator is Closure), answer.operator == operator,
                forall|c: Context, k: int| admits(self.facts, c) && 0 <= k < i ==>
                    fits(Some((#[trigger] answer.operands[k]).kind),
                        called(operator, (#[trigger] self.at(x, c)).value()).operand.lookup(answer.operands[k].name as nat)),
        {
            let Operand { name, kind } = answer.operands[i];
            if matches!(kind, Kind::Undefined) { return false; }
            let Ok(operand) = self.part(x, name) else { return false; };
            if self.kind(operand) != Some(kind) { return false; }
            proof {
                assert forall|c: Context| admits(self.facts, c) implies
                    fits(Some(kind), called(operator, (#[trigger] self.at(x, c)).value()).operand.lookup(name as nat)) by {
                    let row = self.at(x, c).value();
                    assert(fits(Some(kind), row.lookup(name as nat)));
                    if let Value::Field(slot, _, args) = row {
                        if slot != name { keeps_present(*args, name as nat); }
                    }
                }
            }
        }
        true
    }

    // An unknown callee can turn out to be known code, whose answers have their own kind.
    fn answer(&self, operator: Operator, x: Term) -> (kind: Option<Kind>)
        requires self.valid(), x < self.count(),
            !(operator is Closure || operator is Equal || operator is Compare || operator is Ready)
        ensures forall|c: Context, h: History| admits(self.facts, c)
            && decided(operator, self.value(x, c), c.world) is None ==>
                fits(kind, (#[trigger] perform(operator, self.value(x, c), h, c.world)).1)
    {
        if matches!(operator, Operator::Apply) { return None; }
        for i in 0..self.facts.answers.len()
            invariant self.valid(), x < self.count(),
                !(operator is Apply || operator is Closure || operator is Equal || operator is Compare
                    || operator is Ready)
        {
            let answer = &self.facts.answers[i];
            let fitting = !matches!(operator, Operator::New(_) | Operator::Cell(_))
                || matches!(answer.kind, Kind::Record(_) | Kind::AnyRecord);
            if fitting && self.applies(answer, operator, x) {
                proof {
                    assert forall|c: Context, h: History| admits(self.facts, c)
                        && decided(operator, self.value(x, c), c.world) is None implies
                            fits(Some(answer.kind), (#[trigger] perform(operator, self.value(x, c), h, c.world)).1) by {
                        let calls = h.push(called(operator, self.value(x, c)));
                        assert(applies(self.facts.answers[i as int], calls.last()));
                    }
                }
                return Some(answer.kind);
            }
        }
        None
    }

    pub fn classify(&self, node: Node) -> (kind: Option<Kind>)
        requires self.valid(), node.below(self.nodes.len() as int)
        ensures forall|c: Context| admits(self.facts, c) ==>
            fits(kind, (#[trigger] denote(node, c, reads(self.nodes@, c))).value()),
    {
        reveal_with_fuel(Value::lookup, 3);
        match node {
            Node::Atom(leaf) => match leaf {
                Leaf::Undefined => Some(Kind::Undefined),
                Leaf::Null => Some(Kind::Null),
                Leaf::Bit(_) => Some(Kind::Boolean),
                Leaf::Number(_) => Some(Kind::Number),
                Leaf::Text(_) => Some(Kind::Text),
                Leaf::BigInt(_) => Some(Kind::BigInt),
                Leaf::Record(layout, _) => Some(Kind::Record(layout)),
                _ => None,
            },
            Node::Input(k) if k < self.facts.inputs.len() => self.facts.inputs[k].kind,
            Node::Bare(code, identity) => Some(Kind::Bare(code, identity)),
            Node::Result(Operator::Closure(code), _, _) => Some(Kind::Function(code)),
            Node::Result(Operator::Truthy | Operator::Not | Operator::Nullish | Operator::Equal | Operator::Compare(_)
                | Operator::Ready, _, _) => Some(Kind::Boolean),
            Node::Result(Operator::ToNumber, _, _) => None,
            Node::Result(operator, x, _) => self.answer(operator, x),
            Node::Choose(_, a, b) => match (self.kind(a), self.kind(b)) {
                (Some(x), Some(y)) => either(x, y),
                _ => None,
            },
            _ => None,
        }
    }

    fn spend(&mut self) -> (out: Result<(), Stop>)
        requires old(self).valid()
        ensures final(self).extends(*old(self)), final(self).nodes == old(self).nodes,
            final(self).chosen == old(self).chosen, final(self).restricted == old(self).restricted,
            final(self).decisions == old(self).decisions,
    {
        if self.budget == 0 { return Err(Stop::Budget); }
        self.budget -= 1;
        Ok(())
    }

    pub fn intern(&mut self, node: Node) -> (out: Result<Term, Stop>)
        requires old(self).valid(), node.below(old(self).count() as int)
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && final(self).nodes[i as int] == node
                && forall|c: Context| #[trigger] final(self).at(i, c) == denote(node, c, reads(old(self).nodes@, c)),
    {
        if let Some(&i) = self.index.get(&node) {
            if i < self.nodes.len() && self.nodes[i] == node {
                proof { all_unfold(self.nodes@); }
                return Ok(i);
            }
        }
        self.spend()?;
        let (kind, mention) = (self.classify(node), self.mention(node));
        let i = self.nodes.len();
        let ghost before = *self;
        self.nodes.push(node);
        self.kinds.push(kind);
        self.mentions.push(mention);
        self.index.insert(node, i);
        proof { all_stable(before.nodes@, self.nodes@); }
        assert forall|c: Context| #[trigger] self.at(i, c) == denote(node, c, reads(before.nodes@, c)) by {
            unfold(self.nodes@, i as int, c);
        }
        Ok(i)
    }

    // The test at the root of a term. Later tests are closer to the root, because a join
    // usually depends on the latest test.
    pub fn root(&self, x: Term) -> (t: Term)
        requires self.valid(), x < self.count()
        ensures t <= x, self.nodes[x as int] matches Node::Choose(test, _, _) ==> t == test,
            !(self.nodes[x as int] is Choose) ==> t == 0,
    {
        match self.nodes[x] { Node::Choose(test, _, _) => test, _ => 0 }
    }

    // What a term means if the test holds, and if it does not.
    pub fn branches(&self, x: Term, test: Term) -> (out: (Term, Term))
        requires self.valid(), x < self.count()
        ensures
            out.0 <= x, out.1 <= x,
            self.nodes[x as int] matches Node::Choose(t, _, _) ==> t == test ==> out.0 < x && out.1 < x,
            forall|c: Context| #![trigger self.at(out.0, c)] #![trigger self.at(out.1, c)] #![trigger self.at(x, c)]
                self.at(x, c) == if self.holds(test, c) { self.at(out.0, c) } else { self.at(out.1, c) },
    {
        match self.nodes[x] {
            Node::Choose(t, a, b) if t == test => (a, b),
            _ => (x, x),
        }
    }

    // Whether the test compares `no` with the constant `yes`, so that both are equal if it holds.
    fn reveals(&self, t: Term, yes: Term, no: Term) -> (b: bool)
        requires self.valid(), t < self.count(), yes < self.count(), no < self.count()
        ensures b ==> forall|c: Context| #[trigger] self.holds(t, c) ==> self.at(yes, c) == self.at(no, c)
    {
        reveal_with_fuel(Value::lookup, 3);
        proof { self.unfolds(t); self.unfolds(yes); }
        let Node::Result(Operator::Equal, row, _) = self.nodes[t] else { return false; };
        proof { self.unfolds(row); }
        let Node::Field(0, x, rest) = self.nodes[row] else { return false; };
        proof { self.unfolds(rest); }
        let Node::Field(1, y, _) = self.nodes[rest] else { return false; };
        x == no && y == yes && matches!(self.nodes[yes], Node::Atom(Leaf::Undefined | Leaf::Null))
    }

    // The value that is null or undefined if the test holds.
    fn missing(&self, t: Term) -> (x: Option<Term>)
        requires self.valid(), t < self.count()
        ensures x matches Some(x) ==> x < self.count()
            && forall|c: Context| #[trigger] self.holds(t, c) ==> nullish(self.value(x, c))
    {
        reveal_with_fuel(Value::lookup, 3);
        proof { self.unfolds(t); }
        let Node::Result(operator, row, _) = self.nodes[t] else { return None; };
        proof { self.unfolds(row); }
        let Node::Field(0, x, rest) = self.nodes[row] else { return None; };
        if matches!(operator, Operator::Nullish) { return Some(x); }
        proof { self.unfolds(rest); }
        let Node::Field(1, y, _) = self.nodes[rest] else { return None; };
        proof { self.unfolds(y); }
        let constant = matches!(self.nodes[y], Node::Atom(Leaf::Undefined | Leaf::Null));
        if matches!(operator, Operator::Equal) && constant { Some(x) } else { None }
    }

    // Whether `i` is a choice that gives `other` if `x` is not truthy.
    fn defaults(&self, i: Term, x: Term, other: Term) -> (b: bool)
        requires self.valid(), i < self.count(), other < self.count(), x < self.count()
        ensures b ==> forall|c: Context| !truth(self.value(x, c), c.world) ==> #[trigger] self.at(i, c) == self.at(other, c)
    {
        reveal_with_fuel(Value::lookup, 3);
        proof { self.unfolds(i); }
        let Node::Choose(test, _, b) = self.nodes[i] else { return false; };
        proof { self.unfolds(test); }
        let Node::Result(Operator::Truthy, row, _) = self.nodes[test] else { return false; };
        proof { self.unfolds(row); }
        let Node::Field(0, tested, _) = self.nodes[row] else { return false; };
        b == other && tested == x
    }

    // Whether `no` equals `yes` wherever the test holds.
    fn redundant(&self, t: Term, yes: Term, no: Term) -> (b: bool)
        requires self.valid(), t < self.count(), yes < self.count(), no < self.count()
        ensures b ==> forall|c: Context| #[trigger] self.holds(t, c) ==> self.at(yes, c) == self.at(no, c)
    {
        yes == no || self.reveals(t, yes, no)
            || if let Some(x) = self.missing(t) { self.defaults(no, x, yes) } else { false }
    }

    pub fn test(&mut self, t: Term, yes: Term, no: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), t < old(self).count(), yes < old(self).count(), no < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| #[trigger] final(self).at(i, c)
                == if old(self).holds(t, c) { old(self).at(yes, c) } else { old(self).at(no, c) },
    {
        broadcast use {Terms::keeps, Terms::same};
        if self.redundant(t, yes, no) { return Ok(no); }
        self.intern(Node::Choose(t, yes, no))
    }

    pub fn choose(&mut self, t: Term, a: Term, b: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), t < old(self).count(), a < old(self).count(), b < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| #[trigger] final(self).at(i, c)
                == if old(self).holds(t, c) { old(self).at(a, c) } else { old(self).at(b, c) },
        decreases t + a + b
    {
        broadcast use {Terms::keeps, Terms::grows, Terms::same, Terms::constants};
        if t == TRUE || a == b { return Ok(a); }
        if t == FALSE { return Ok(b); }
        if let Some(&i) = self.chosen.get(&(t, a, b)) { return Ok(i); }
        self.spend()?;
        proof { self.unfolds(a); self.unfolds(b); }
        let i = match (self.nodes[t], self.nodes[a], self.nodes[b]) {
            // A choice between rows is a row of choices, so every part of it stays known.
            (_, Node::Field(name, x, xs), Node::Field(other, y, ys)) if name == other => {
                let first = self.choose(t, x, y)?;
                let rest = self.choose(t, xs, ys)?;
                self.intern(Node::Field(name, first, rest))?
            },
            (Node::Choose(_, _, _), _, _) => {
                let root = self.root(t).max(self.root(a)).max(self.root(b));
                let ((t1, t0), (a1, a0), (b1, b0)) =
                    (self.branches(t, root), self.branches(a, root), self.branches(b, root));
                let yes = self.choose(t1, a1, b1)?;
                let no = self.choose(t0, a0, b0)?;
                self.test(root, yes, no)?
            },
            _ => self.test(t, a, b)?,
        };
        assert(is_choice(self.nodes@, i, t, a, b));
        self.chosen.insert((t, a, b), i);
        Ok(i)
    }

    pub proof fn keeps_operation(self, old: Self, r: Term, x: Meaning, c: Context)
        requires self.extends(old), r < old.count()
        ensures decides(x, self.nodes[r as int], c, reads(self.nodes@, c))
            == decides(x, old.nodes[r as int], c, reads(old.nodes@, c))
    {
        assert(old.nodes@[r as int].below(r as int));
        all_stable(old.nodes@, self.nodes@);
    }

    pub fn decision(&self, r: Term) -> (out: Option<Term>)
        requires self.valid(), r < self.count()
        ensures out matches Some(i) ==> i < self.count() && forall|c: Context| admits(self.facts, c)
            ==> decides(#[trigger] self.at(i, c), self.nodes[r as int], c, reads(self.nodes@, c)),
    {
        self.decisions.get(&r).copied()
    }

    pub fn decide_as(&mut self, r: Term, i: Term)
        requires old(self).valid(), r < old(self).count(), i < old(self).count(),
            forall|c: Context| admits(old(self).facts, c)
                ==> decides(#[trigger] old(self).at(i, c), old(self).nodes[r as int], c, reads(old(self).nodes@, c)),
        ensures final(self).extends(*old(self)), final(self).nodes == old(self).nodes
    {
        assert(is_decision(self.nodes@, self.facts, i, r));
        self.decisions.insert(r, i);
    }

    // A term that agrees with `x` wherever `given` holds. Terms that agree there have the
    // same restriction, so the value that a path cannot observe never separates two programs.
    pub fn restrict(&mut self, x: Term, given: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), x < old(self).count(), given < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| old(self).holds(given, c)
                ==> #[trigger] final(self).at(i, c) == old(self).at(x, c),
        decreases x + given
    {
        broadcast use {Terms::keeps, Terms::grows, Terms::same, Terms::constants};
        if !matches!((self.nodes[x], self.nodes[given]), (Node::Choose(_, _, _), Node::Choose(_, _, _))) {
            return Ok(x);
        }
        if let Some(&i) = self.restricted.get(&(x, given)) { return Ok(i); }
        self.spend()?;
        let root = self.root(x).max(self.root(given));
        let ((x1, x0), (given1, given0)) = (self.branches(x, root), self.branches(given, root));
        let i = if given1 == FALSE {
            self.restrict(x0, given0)?
        } else if given0 == FALSE {
            self.restrict(x1, given1)?
        } else {
            let yes = self.restrict(x1, given1)?;
            let no = self.restrict(x0, given0)?;
            self.test(root, yes, no)?
        };
        assert(is_restriction(self.nodes@, i, x, given));
        self.restricted.insert((x, given), i);
        Ok(i)
    }

    pub fn new(facts: Premises<'a>, budget: usize) -> (out: Self)
        ensures out.valid(), out.facts == facts
    {
        let mut out = Self {
            nodes: vec![Node::Atom(Leaf::Bit(false)), Node::Atom(Leaf::Bit(true)), Node::End, Node::Start],
            kinds: vec![Some(Kind::Boolean), Some(Kind::Boolean), None, None],
            mentions: vec![None, None, None, None],
            facts,
            index: HashMap::new(),
            chosen: HashMap::new(),
            restricted: HashMap::new(),
            decisions: HashMap::new(),
            budget,
        };
        for i in 0..out.nodes.len()
            invariant out.valid(), out.facts == facts
        {
            out.index.insert(out.nodes[i], i);
        }
        out
    }
}

}
