use crate::data::{Header, Kind, Leaf, Operator, Relation};
use crate::semantics::*;
use crate::structure::Value;
use crate::facts::admits;
use crate::terms::*;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants};

// Whether an operation depends on nothing but its operands and results in `x`.
spec fn outcome(operator: Operator, a: Data, b: Data, x: Meaning, world: World) -> bool {
    decided(operator, pair(a, b), world) matches Some(r) && x == Meaning::Value(bit(r))
}

impl Terms<'_> {
    pub(super) fn atom(&mut self, leaf: Leaf) -> (out: Result<Term, Stop>)
        requires old(self).valid()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count()
                && forall|c: Context| #[trigger] final(self).at(i, c) == Meaning::Value(Value::Atom(leaf)),
    {
        self.intern(Node::Atom(leaf))
    }

    pub(super) fn bare(&mut self, code: usize, identity: Leaf) -> (out: Result<Term, Stop>)
        requires old(self).valid()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count()
                && forall|c: Context| #[trigger] final(self).at(i, c) == Meaning::Value(bare(code, identity)),
    {
        self.intern(Node::Bare(code, identity))
    }

    pub(super) fn private(&mut self, slot: usize) -> (out: Result<Term, Stop>)
        requires old(self).valid()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count()
                && forall|c: Context| #[trigger] final(self).at(i, c) == Meaning::Value(private(slot)),
    {
        self.intern(Node::Private(slot))
    }

    pub(super) fn field(&mut self, name: usize, x: Term, rest: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), x < old(self).count(), rest < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| #[trigger] final(self).at(i, c)
                == Meaning::Value(field(name, old(self).value(x, c), old(self).value(rest, c))),
    {
        self.intern(Node::Field(name, x, rest))
    }

    pub(super) fn header(&mut self, input: Header) -> (out: Result<Term, Stop>)
        requires old(self).valid()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context|
                admits(old(self).facts, c) ==> (#[trigger] final(self).value(i, c)) == header(input, c.world.control),
    {
        self.typed(Node::Header(input))
    }

    pub(super) fn input(&mut self, k: usize) -> (out: Result<Term, Stop>)
        requires old(self).valid()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context|
                admits(old(self).facts, c) ==> (#[trigger] final(self).value(i, c)) == (c.inputs)(k as int),
    {
        self.typed(Node::Input(k))
    }

    // A value whose type has one value is that value, and a Boolean is a test.
    fn typed(&mut self, node: Node) -> (out: Result<Term, Stop>)
        requires
            old(self).valid(), node.below(old(self).count() as int),
            forall|c: Context| (#[trigger] denote(node, c, reads(old(self).nodes@, c))) is Value,
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| admits(old(self).facts, c) ==>
                #[trigger] final(self).at(i, c) == denote(node, c, reads(old(self).nodes@, c)),
    {
        match self.classify(node) {
            Some(Kind::Undefined) => self.atom(Leaf::Undefined),
            Some(Kind::Null) => self.atom(Leaf::Null),
            Some(Kind::Bare(code, identity)) => self.bare(code, identity),
            Some(Kind::Boolean) => self.flag(node),
            _ => self.intern(node),
        }
    }

    fn flag(&mut self, node: Node) -> (out: Result<Term, Stop>)
        requires
            old(self).valid(), node.below(old(self).count() as int),
            forall|c: Context| admits(old(self).facts, c) ==>
                is_bit(#[trigger] denote(node, c, reads(old(self).nodes@, c))),
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| admits(old(self).facts, c) ==>
                #[trigger] final(self).at(i, c) == denote(node, c, reads(old(self).nodes@, c)),
    {
        let test = self.intern(node)?;
        self.test(test, TRUE, FALSE)
    }

    pub(super) fn environment(&mut self, f: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), f < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| admits(old(self).facts, c) ==>
                #[trigger] final(self).value(i, c) == environment(old(self).value(f, c)),
    {
        reveal_with_fuel(Value::lookup, 3);
        proof { self.unfolds(f); }
        if matches!(self.kind(f), Some(Kind::Bare(_, _))) { return Ok(END); }
        match self.nodes[f] {
            Node::Result(Operator::Closure(_), x, _) => Ok(x),
            _ => self.intern(Node::Environment(f)),
        }
    }

    pub(super) fn part(&self, row: Term, name: usize) -> (out: Result<Term, Stop>)
        requires self.valid(), row < self.count()
        ensures out matches Ok(i) ==> i < self.count() && forall|c: Context|
            #![trigger self.at(i, c)]
            #![trigger self.at(row, c)]
            self.value(i, c) == self.value(row, c).lookup(name as nat) && self.value(row, c) is Field,
        decreases row
    {
        proof { self.unfolds(row); }
        match self.nodes[row] {
            Node::Field(n, x, rest) => if n == name { Ok(x) } else { self.part(rest, name) },
            _ => Err(Stop::Unsupported),
        }
    }

    fn truthy(&mut self, x: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), x < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| admits(old(self).facts, c) ==>
                #[trigger] final(self).at(i, c) == Meaning::Value(bit(truth(old(self).value(x, c), c.world))),
    {
        proof { self.unfolds(x); }
        if let Node::Atom(Leaf::Number(x)) = self.nodes[x] {
            return Ok(if matches!(rank(x), Some(r) if r != 0) { TRUE } else { FALSE });
        }
        match self.kind(x) {
            Some(Kind::Boolean) => Ok(x),
            Some(Kind::Record(_) | Kind::AnyRecord | Kind::Function(_) | Kind::Bare(_, _)) => Ok(TRUE),
            Some(Kind::Undefined | Kind::Null) => Ok(FALSE),
            _ => {
                let row = self.field(0, x, END)?;
                self.flag(Node::Result(Operator::Truthy, row, START))
            },
        }
    }

    pub(super) fn pair(&mut self, a: Term, b: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), a < old(self).count(), b < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| #[trigger] final(self).at(i, c)
                == Meaning::Value(pair(old(self).value(a, c), old(self).value(b, c))),
    {
        let rest = self.field(1, b, END)?;
        self.field(0, a, rest)
    }

    fn equal(&mut self, a: Term, b: Term) -> (out: Result<Option<Term>, Stop>)
        requires old(self).valid(), a < old(self).count(), b < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(Some(i)) ==> i < final(self).count() && forall|c: Context|
                admits(old(self).facts, c) ==> !anonymous(old(self).value(a, c), old(self).value(b, c))
                    && #[trigger] final(self).at(i, c)
                        == Meaning::Value(bit(strictly_equal(old(self).value(a, c), old(self).value(b, c)))),
    {
        reveal_with_fuel(Value::lookup, 3);
        proof { self.unfolds(a); self.unfolds(b); }
        if let (Node::Atom(x), Node::Atom(y)) = (self.nodes[a], self.nodes[b]) {
            let same = match (x, y) {
                (Leaf::Number(x), Leaf::Number(y)) =>
                    matches!((rank(x), rank(y)), (Some(p), Some(q)) if p == q),
                _ => x == y,
            };
            return Ok(Some(if same { TRUE } else { FALSE }));
        }
        let (x, y) = (self.kind(a), self.kind(b));
        if callable(x) && callable(y) { return Ok(None); }
        if apart(x, y) { return Ok(Some(FALSE)); }
        let row = self.pair(a, b)?;
        Ok(Some(self.flag(Node::Result(Operator::Equal, row, START))?))
    }

    fn nullish(&mut self, x: Term) -> (out: Result<Option<Term>, Stop>)
        requires old(self).valid(), x < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(Some(i)) ==> i < final(self).count() && forall|c: Context|
                admits(old(self).facts, c) ==>
                    #[trigger] final(self).at(i, c) == Meaning::Value(bit(nullish(old(self).value(x, c)))),
    {
        let null = self.atom(Leaf::Null)?;
        let undefined = self.atom(Leaf::Undefined)?;
        let (Some(a), Some(b)) = (self.equal(x, null)?, self.equal(x, undefined)?) else { return Ok(None); };
        Ok(Some(self.choose(a, TRUE, b)?))
    }

    fn compare(&mut self, relation: Relation, a: Term, b: Term) -> (out: Result<Option<Term>, Stop>)
        requires old(self).valid(), a < old(self).count(), b < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(Some(i)) ==> i < final(self).count() && forall|c: Context|
                admits(old(self).facts, c) ==> #[trigger] final(self).at(i, c)
                        == Meaning::Value(bit(compare(relation, old(self).value(a, c), old(self).value(b, c))))
                    && number(old(self).value(a, c)) is Some && number(old(self).value(b, c)) is Some,
    {
        reveal_with_fuel(Value::lookup, 3);
        proof { self.unfolds(a); self.unfolds(b); }
        if let (Node::Atom(Leaf::Number(p)), Node::Atom(Leaf::Number(q))) = (self.nodes[a], self.nodes[b]) {
            return Ok(Some(if related(relation, p, q) { TRUE } else { FALSE }));
        }
        if !matches!((self.kind(a), self.kind(b)), (Some(Kind::Number), Some(Kind::Number))) {
            return Ok(None);
        }
        let row = self.pair(a, b)?;
        Ok(Some(self.flag(Node::Result(Operator::Compare(relation), row, START))?))
    }

    fn settle(&mut self, operator: Operator, a: Term, b: Term) -> (out: Result<Option<Term>, Stop>)
        requires old(self).valid(), a < old(self).count(), b < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(Some(i)) ==> i < final(self).count()
                && forall|c: Context| admits(old(self).facts, c)
                    ==> outcome(operator, old(self).value(a, c), old(self).value(b, c), #[trigger] final(self).at(i, c), c.world),
    {
        reveal_with_fuel(Value::lookup, 3);
        match operator {
            Operator::Truthy => Ok(Some(self.truthy(a)?)),
            Operator::Not => {
                let truth = self.truthy(a)?;
                Ok(Some(self.choose(truth, FALSE, TRUE)?))
            },
            Operator::Equal => self.equal(a, b),
            Operator::Nullish => self.nullish(a),
            Operator::Compare(relation) => self.compare(relation, a, b),
            _ => Ok(None),
        }
    }

    // Such an operation distributes over the choices in its operands. Both programs then agree
    // on its result, no matter which of them joins the operands first.
    fn decide(&mut self, operator: Operator, a: Term, b: Term) -> (out: Result<Option<Term>, Stop>)
        requires old(self).valid(), a < old(self).count(), b < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(Some(i)) ==> i < final(self).count()
                && forall|c: Context| admits(old(self).facts, c)
                    ==> outcome(operator, old(self).value(a, c), old(self).value(b, c), #[trigger] final(self).at(i, c), c.world),
        decreases a + b
    {
        hide(outcome);
        hide(decides);
        let root = self.root(a).max(self.root(b));
        if root == 0 { return self.settle(operator, a, b); }
        let ((a1, a0), (b1, b0)) = (self.branches(a, root), self.branches(b, root));
        let row = self.pair(a, b)?;
        let performed = self.intern(Node::Result(operator, row, START))?;
        let ghost table = *self;
        proof {
            assert forall|c: Context, x: Meaning| #[trigger] decides(x, self.nodes[performed as int], c, reads(self.nodes@, c))
                == outcome(operator, old(self).value(a, c), old(self).value(b, c), x, c.world) by {
                reveal(outcome);
                reveal(decides);
            }
        }
        if let Some(i) = self.decision(performed) { return Ok(Some(i)); }
        let Some(yes) = self.decide(operator, a1, b1)? else { return Ok(None); };
        let Some(no) = self.decide(operator, a0, b0)? else { return Ok(None); };
        // Both results can contain tests that belong above this one.
        let test = self.test(root, TRUE, FALSE)?;
        let i = self.choose(test, yes, no)?;
        proof {
            assert forall|c: Context| admits(self.facts, c) implies
                decides(#[trigger] self.at(i, c), self.nodes[performed as int], c, reads(self.nodes@, c)) by {
                self.keeps_operation(table, performed, self.at(i, c), c);
                assert(old(self).at(a, c) == if old(self).holds(root, c) { old(self).at(a1, c) } else { old(self).at(a0, c) });
                assert(old(self).at(b, c) == if old(self).holds(root, c) { old(self).at(b1, c) } else { old(self).at(b0, c) });
            }
        }
        self.decide_as(performed, i);
        Ok(Some(i))
    }

    pub(super) fn truth(&mut self, x: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), x < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context| admits(old(self).facts, c) ==>
                #[trigger] final(self).at(i, c) == Meaning::Value(bit(truth(old(self).value(x, c), c.world))),
    {
        self.decide(Operator::Truthy, x, END)?.ok_or(Stop::Unsupported)
    }

    fn present(&mut self, args: Term) -> (out: Result<Term, Stop>)
        requires old(self).valid(), args < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(i) ==> i < final(self).count() && forall|c: Context|
                present(#[trigger] final(self).value(i, c)) == present(old(self).value(args, c)),
        decreases args
    {
        proof { self.unfolds(args); }
        let Node::Field(name, x, rest) = self.nodes[args] else { return Ok(args); };
        proof { self.unfolds(x); }
        if let Node::Atom(Leaf::Undefined) = self.nodes[x] { return self.present(rest); }
        let rest = self.present(rest)?;
        self.field(name, x, rest)
    }

    // Name the code of a known function.
    fn resolve(&mut self, operator: Operator, x: Term) -> (out: Result<(Operator, Term), Stop>)
        requires old(self).valid(), x < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok((other, y)) ==> y < final(self).count() && forall|c: Context, h: History|
                admits(old(self).facts, c) ==>
                    #[trigger] perform(other, final(self).value(y, c), h, c.world)
                        == perform(operator, old(self).value(x, c), h, c.world),
    {
        reveal_with_fuel(Value::lookup, 2);
        proof { self.unfolds(x); }
        let (Operator::Apply | Operator::Call(_), Node::Field(0, f, args)) = (operator, self.nodes[x]) else {
            return Ok((operator, x));
        };
        let args = self.present(args)?;
        if let (Operator::Apply, Some(Kind::Function(code) | Kind::Bare(code, _))) = (operator, self.kind(f)) {
            let environment = self.environment(f)?;
            return Ok((Operator::Call(code), self.field(0, environment, args)?));
        }
        Ok((operator, self.field(0, f, args)?))
    }

    fn reads(&self, operator: Operator, x: Term) -> (b: bool)
        requires self.valid(), x < self.count()
        ensures b ==> forall|c: Context| admits(self.facts, c) ==> plain(operator, #[trigger] self.value(x, c)),
    {
        reveal_with_fuel(Value::lookup, 2);
        if matches!(operator, Operator::Ready | Operator::Read) { return true; }
        if !matches!(operator, Operator::Get(_)) { return false; }
        if x == END { return true; }
        match self.part(x, 0) {
            Ok(object) => matches!(self.kind(object), Some(Kind::Record(_) | Kind::AnyRecord)),
            Err(_) => false,
        }
    }

    // Perform an operation on a path. What the history holds elsewhere is irrelevant.
    pub(super) fn perform(&mut self, operator: Operator, x: Term, history: Term, live: Term)
        -> (out: Result<(Term, Term), Stop>)
        requires
            old(self).valid(), x < old(self).count(), history < old(self).count(), live < old(self).count(),
        ensures
            final(self).extends(*old(self)),
            out matches Ok((calls, result)) ==> calls < final(self).count() && result < final(self).count()
                && forall|c: Context| admits(old(self).facts, c) && #[trigger] old(self).holds(live, c) ==>
                    (final(self).at(calls, c).calls(), final(self).value(result, c))
                        == perform(operator, old(self).value(x, c), old(self).at(history, c).calls(), c.world),
    {
        let operands = match operator {
            Operator::Truthy | Operator::Not | Operator::Nullish => Some((self.part(x, 0)?, END)),
            Operator::Equal | Operator::Compare(_) => Some((self.part(x, 0)?, self.part(x, 1)?)),
            _ => None,
        };
        proof {
            reveal_with_fuel(Value::lookup, 3);
            if let Some((a, b)) = operands {
                assert forall|c: Context| decided(operator, #[trigger] self.value(x, c), c.world)
                    == decided(operator, pair(self.value(a, c), self.value(b, c)), c.world) by {}
            }
        }
        if let Some((a, b)) = operands {
            if let Some(result) = self.decide(operator, a, b)? { return Ok((history, result)); }
        }
        if let Operator::Closure(code) = operator {
            if x == END { return Ok((history, self.bare(code, Leaf::Anonymous)?)); }
        }
        let history = self.restrict(history, live)?;
        let (operator, x) = self.resolve(operator, x)?;
        if self.reads(operator, x) {
            return Ok((history, self.typed(Node::Result(operator, x, history))?));
        }
        // The history does not show what a function captures.
        proof { self.unfolds(x); }
        let shown = match (operator, self.nodes[x]) {
            (Operator::Closure(_), Node::Field(_, _, _)) => self.field(0, END, END)?,
            _ => x,
        };
        let calls = self.intern(Node::Perform(operator, shown, history))?;
        let result = self.typed(Node::Result(operator, x, history))?;
        Ok((calls, result))
    }
}

}
