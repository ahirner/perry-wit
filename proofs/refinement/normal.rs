use crate::data::{Literal, Operator, Relation, Scalar};
use crate::decision::{Partial, Tree, update};
use crate::records::{Data, Leaf, Row};
use crate::structure::Value;
use crate::trace::{
    self, Call, Event, Inputs, Run, Unknown, World, decision, evaluate, operand, silent,
};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

// A value with a tree in place of every atom.
pub enum Form {
    Atom(Tree),
    Opaque(Tree),
    End,
    Field(usize, Rc<Form>, Rc<Form>),
}

impl Form {
    pub open spec fn eval(self, inputs: Inputs) -> Data
        decreases self
    {
        match self {
            Self::Atom(tree) => Value::Atom(tree.eval(inputs)),
            Self::Opaque(tree) => Value::Named(0, Box::new(Value::Atom(tree.eval(inputs)))),
            Self::End => Value::End,
            Self::Field(k, x, rest) =>
                Value::Field(k as nat, Box::new(x.eval(inputs)), Box::new(rest.eval(inputs))),
        }
    }

    pub open spec fn bounded(self, bound: int) -> bool
        decreases self
    {
        match self {
            Self::Atom(tree) | Self::Opaque(tree) => tree.bounded(bound),
            Self::End => true,
            Self::Field(_, x, rest) => x.bounded(bound) && rest.bounded(bound),
        }
    }

    proof fn raise(&self, bound: int, high: int)
        requires self.bounded(bound), bound <= high
        ensures self.bounded(high)
        decreases self
    {
        match self {
            Self::Atom(tree) | Self::Opaque(tree) => tree.raise(bound, high),
            Self::End => (),
            Self::Field(_, x, rest) => {
                x.raise(bound, high);
                rest.raise(bound, high);
            },
        }
    }

    proof fn stable(&self, bound: int, inputs: Inputs, x: Unknown)
        requires self.bounded(bound)
        ensures self.eval(update(inputs, bound, x)) == self.eval(inputs)
        decreases self
    {
        match self {
            Self::Atom(tree) | Self::Opaque(tree) => tree.stable(bound, inputs, x),
            Self::End => (),
            Self::Field(_, content, rest) => {
                content.stable(bound, inputs, x);
                rest.stable(bound, inputs, x);
            },
        }
    }

    pub fn same(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other)
        decreases self
    {
        match (self, other) {
            (Self::Atom(a), Self::Atom(b)) | (Self::Opaque(a), Self::Opaque(b)) => a.same(b),
            (Self::End, Self::End) => true,
            (Self::Field(k, x, xs), Self::Field(l, y, ys)) => *k == *l && x.same(y) && xs.same(ys),
            _ => false,
        }
    }

    fn copy(&self) -> (form: Self)
        ensures form == *self
    {
        match self {
            Self::Atom(tree) => Self::Atom(tree.copy()),
            Self::Opaque(tree) => Self::Opaque(tree.copy()),
            Self::End => Self::End,
            Self::Field(k, x, rest) => Self::Field(*k, x.clone(), rest.clone()),
        }
    }

    fn member(&self, name: usize, Ghost(bound): Ghost<int>) -> (out: Option<&Form>)
        requires self.bounded(bound)
        ensures match out {
            Some(x) => x.bounded(bound) && forall|inputs: Inputs| #[trigger] x.eval(inputs)
                == self.eval(inputs).lookup(name as nat),
            None => forall|inputs: Inputs| (#[trigger] self.eval(inputs)).lookup(name as nat) is End,
        }
        decreases self
    {
        reveal_with_fuel(Value::lookup, 2);
        let Self::Field(k, x, rest) = self else { return None; };
        if *k == name { return Some(x); }
        let found = rest.member(name, Ghost(bound));
        assert(forall|inputs: Inputs| (#[trigger] self.eval(inputs)).lookup(name as nat)
            == rest.eval(inputs).lookup(name as nat));
        found
    }

    // The content of a property, next to its insertion rank.
    fn content(&self, name: usize, Ghost(bound): Ghost<int>) -> (out: Option<&Form>)
        requires self.bounded(bound)
        ensures match out {
            Some(x) => x.bounded(bound) && forall|inputs: Inputs| #[trigger] x.eval(inputs)
                == self.eval(inputs).lookup(name as nat).lookup(1),
            None => forall|inputs: Inputs|
                (#[trigger] self.eval(inputs)).lookup(name as nat).lookup(1) is End,
        }
    {
        let property = self.member(name, Ghost(bound))?;
        let content = property.member(1, Ghost(bound));
        assert(forall|inputs: Inputs| (#[trigger] self.eval(inputs)).lookup(name as nat)
            == property.eval(inputs));
        content
    }

    fn choose(test: &Tree, a: &Form, b: &Form, Ghost(bound): Ghost<int>) -> (out: Option<Form>)
        requires
            bound <= usize::MAX, test.bounded(bound), a.bounded(bound), b.bounded(bound),
        ensures
            out matches Some(x) ==> x.bounded(bound) && forall|inputs: Inputs| #[trigger] x.eval(inputs)
                == if test.eval(inputs) == Leaf::Bit(true) { a.eval(inputs) } else { b.eval(inputs) },
        decreases a
    {
        match (a, b) {
            (Self::Atom(a), Self::Atom(b)) =>
                Some(Self::Atom(Tree::choose(test, a, b, Ghost(bound)))),
            (Self::Opaque(a), Self::Opaque(b)) =>
                Some(Self::Opaque(Tree::choose(test, a, b, Ghost(bound)))),
            (Self::End, Self::End) => Some(Self::End),
            (Self::Field(k, x, xs), Self::Field(l, y, ys)) if *k == *l => {
                let content = Self::choose(test, x, y, Ghost(bound))?;
                let rest = Self::choose(test, xs, ys, Ghost(bound))?;
                let field = Self::Field(*k, Rc::new(content), Rc::new(rest));
                assert forall|inputs: Inputs|
                    #[trigger] field.eval(inputs) == if test.eval(inputs) == Leaf::Bit(true) {
                        a.eval(inputs)
                    } else { b.eval(inputs) } by {
                    assert(rest.eval(inputs) == xs.eval(inputs) || rest.eval(inputs) == ys.eval(inputs));
                }
                Some(field)
            },
            _ => None,
        }
    }

    fn record(row: &Row, env: &Vec<Form>, Ghost(bound): Ghost<int>) -> (out: Option<Form>)
        requires bounded(env@, bound)
        ensures
            out matches Some(x) ==> x.bounded(bound)
                && forall|inputs: Inputs| #[trigger] x.eval(inputs) == row.make(values(env@, inputs)),
        decreases row
    {
        reveal_with_fuel(Form::eval, 5);
        reveal_with_fuel(Form::bounded, 4);
        match row {
            Row::End => Some(Self::End),
            Row::Cons(f, rest) => {
                let others = Self::record(rest, env, Ghost(bound))?;
                if f.value >= env.len() { return None; }
                let value = env[f.value].copy();
                assert(value.bounded(bound));
                let content = Self::Field(1, Rc::new(value), Rc::new(Self::End));
                let rank = Self::Atom(Tree::Leaf(Leaf::Rank(f.rank)));
                let property = Self::Field(0, Rc::new(rank), Rc::new(content));
                Some(Self::Field(f.name, Rc::new(property), Rc::new(others)))
            },
        }
    }

    // The input at `i`, read by its static kind.
    fn input(i: usize, scalar: Scalar) -> (x: Form)
        ensures
            x.bounded(i + 1),
            forall|inputs: Inputs| #[trigger] x.eval(inputs) == trace::scalar(scalar, inputs(i as int)),
    {
        reveal_with_fuel(Tree::eval, 2);
        reveal_with_fuel(Tree::bounded, 2);
        match scalar {
            Scalar::Bit => {
                let (yes, no) = (Tree::Leaf(Leaf::Bit(true)), Tree::Leaf(Leaf::Bit(false)));
                Self::Atom(Tree::Test(i, Rc::new(yes), Rc::new(no)))
            },
            Scalar::Opaque => Self::Opaque(Tree::Leaf(Leaf::Input(i))),
        }
    }

    fn operand(&self, i: usize, Ghost(bound): Ghost<int>) -> (tree: Tree)
        requires self.bounded(bound)
        ensures
            tree.bounded(bound),
            forall|inputs: Inputs| #[trigger] tree.eval(inputs) == operand(self.eval(inputs), i as nat),
    {
        let content = self.content(i, Ghost(bound));
        let tree = match content {
            Some(Self::Atom(tree) | Self::Opaque(tree)) => tree.copy(),
            _ => Tree::Leaf(Leaf::Nothing),
        };
        assert forall|inputs: Inputs| #[trigger] tree.eval(inputs)
            == operand(self.eval(inputs), i as nat) by {
            let value = self.eval(inputs).lookup(i as nat).lookup(1);
            if let Some(x) = content { assert(x.eval(inputs) == value); }
            else { assert(value is End); }
        }
        tree
    }

    // What an operation answers without a world.
    fn decide(operator: Operator, x: &Form, Ghost(bound): Ghost<int>) -> (out: Partial)
        requires bound <= usize::MAX, x.bounded(bound)
        ensures
            out.bounded(bound),
            forall|inputs: Inputs| #[trigger] out.known.eval(inputs)
                == Leaf::Bit(decision(operator, x.eval(inputs)) is Some),
            forall|inputs: Inputs| #[trigger] out.holds.eval(inputs)
                == Leaf::Bit(decision(operator, x.eval(inputs)) == Some(true)),
    {
        match operator {
            Operator::Compare(relation) => Partial::compare(
                relation, &x.operand(0, Ghost(bound)), &x.operand(1, Ghost(bound)), Ghost(bound),
            ),
            Operator::Truthy => Partial::truth(&x.operand(0, Ghost(bound)), Ghost(bound)),
            Operator::Named(_, _) => Partial::constant(None),
        }
    }

    fn literal(x: Literal) -> (form: Form)
        ensures
            form.bounded(0),
            forall|inputs: Inputs| #[trigger] form.eval(inputs) == trace::literal(x),
    {
        match x {
            Literal::Bit(b) => Self::Atom(Tree::Leaf(Leaf::Bit(b))),
            Literal::Number(bits) => Self::Opaque(Tree::Leaf(Leaf::Number(bits))),
            Literal::Named(n) => Self::Opaque(Tree::Leaf(Leaf::Constant(n))),
        }
    }
}

// An operation that control may reach, in execution order.
pub struct Request {
    pub guard: Tree,
    pub operator: Operator,
    pub operand: Form,
}

impl Operator {
    fn same(self, other: Self) -> (b: bool)
        ensures b == (self == other)
    {
        match (self, other) {
            (Self::Truthy, Self::Truthy)
            | (Self::Compare(Relation::Equal), Self::Compare(Relation::Equal))
            | (Self::Compare(Relation::Less), Self::Compare(Relation::Less))
            | (Self::Compare(Relation::LessEqual), Self::Compare(Relation::LessEqual))
            | (Self::Compare(Relation::Greater), Self::Compare(Relation::Greater))
            | (Self::Compare(Relation::GreaterEqual), Self::Compare(Relation::GreaterEqual)) => true,
            (Self::Named(a, Scalar::Bit), Self::Named(b, Scalar::Bit))
            | (Self::Named(a, Scalar::Opaque), Self::Named(b, Scalar::Opaque)) => a == b,
            _ => false,
        }
    }
}

impl Request {
    pub fn same(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other)
    {
        self.operator.same(other.operator) && self.guard.same(&other.guard)
            && self.operand.same(&other.operand)
    }
}

pub struct Replay {
    pub inputs: Inputs,
    pub calls: Seq<Call>,
}

// The answer to each request becomes the next input.
pub open spec fn replay(requests: Seq<Request>, arity: int, inputs: Inputs, world: World) -> Replay
    decreases requests.len()
{
    if requests.len() == 0 { Replay { inputs, calls: Seq::empty() } }
    else {
        let past = replay(requests.drop_last(), arity, inputs, world);
        let request = requests.last();
        let next = arity + requests.len() - 1;
        if request.guard.eval(past.inputs) == Leaf::Bit(true) {
            let call = Call { operator: request.operator, operand: request.operand.eval(past.inputs) };
            let calls = past.calls.push(call);
            Replay { inputs: update(past.inputs, next, world(calls)), calls }
        } else {
            Replay { inputs: update(past.inputs, next, silent()), ..past }
        }
    }
}

proof fn arguments(
    requests: Seq<Request>, arity: int, inputs: Inputs, world: World, i: int,
)
    requires i < arity
    ensures (replay(requests, arity, inputs, world).inputs)(i) == inputs(i)
    decreases requests.len()
{
    if requests.len() > 0 { arguments(requests.drop_last(), arity, inputs, world, i); }
}

pub proof fn requested(requests: Seq<Request>, arity: int, inputs: Inputs, world: World, k: int)
    requires 0 <= k < replay(requests, arity, inputs, world).calls.len()
    ensures exists|i: int| 0 <= i < requests.len() && #[trigger] requests[i].operator
        == replay(requests, arity, inputs, world).calls[k].operator
    decreases requests.len()
{
    let past = requests.drop_last();
    if k < replay(past, arity, inputs, world).calls.len() {
        requested(past, arity, inputs, world, k);
        let i = choose|i: int| 0 <= i < past.len() && #[trigger] past[i].operator
            == replay(past, arity, inputs, world).calls[k].operator;
    } else {
    }
}

pub open spec fn values(forms: Seq<Form>, inputs: Inputs) -> Seq<Data> {
    forms.map_values(|x: Form| x.eval(inputs))
}

pub open spec fn bounded(forms: Seq<Form>, bound: int) -> bool {
    forall|i: int| 0 <= i < forms.len() ==> #[trigger] forms[i].bounded(bound)
}

// A later input changes no value.
proof fn unaffected(forms: Seq<Form>, bound: int)
    requires bounded(forms, bound)
    ensures
        bounded(forms, bound + 1),
        forall|inputs: Inputs, x: Unknown|
            values(forms, #[trigger] update(inputs, bound, x)) == values(forms, inputs),
{
    assert forall|i: int| 0 <= i < forms.len() implies (#[trigger] forms[i]).bounded(bound + 1) by {
        forms[i].raise(bound, bound + 1);
    }
    assert forall|inputs: Inputs, x: Unknown|
        values(forms, #[trigger] update(inputs, bound, x)) == values(forms, inputs) by {
        let now = update(inputs, bound, x);
        assert forall|i: int| 0 <= i < forms.len() implies
            (#[trigger] forms[i]).eval(now) == forms[i].eval(inputs) by {
            forms[i].stable(bound, inputs, x);
        }
    }
}

pub struct Normal {
    pub forms: Vec<Form>,
    pub requests: Vec<Request>,
}

impl Normal {
    pub open spec fn run(self, arity: int, inputs: Inputs, world: World) -> Run {
        let past = replay(self.requests@, arity, inputs, world);
        Run { env: values(self.forms@, past.inputs), calls: past.calls }
    }

    spec fn bounded(self, arity: int) -> bool {
        bounded(self.forms@, arity + self.requests.len())
    }

    fn pure(&self, event: &Event, arity: usize) -> (out: Option<Form>)
        requires
            self.bounded(arity as int), !(event is Operate),
            arity + self.requests.len() <= usize::MAX,
        ensures
            out matches Some(x) ==> x.bounded(arity + self.requests.len())
                && forall|inputs: Inputs, world: World|
                    x.eval(replay(self.requests@, arity as int, inputs, world).inputs)
                        == event.eval((#[trigger] self.run(arity as int, inputs, world)).env, inputs),
    {
        let env = &self.forms;
        let ghost bound = arity + self.requests.len();
        match event {
            Event::Argument(i, kind) if *i < arity => {
                let form = Form::input(*i, *kind);
                proof { form.raise(i + 1, bound); }
                assert forall|inputs: Inputs, world: World|
                    form.eval(replay(self.requests@, arity as int, inputs, world).inputs)
                        == event.eval((#[trigger] self.run(arity as int, inputs, world)).env, inputs) by {
                    arguments(self.requests@, arity as int, inputs, world, *i as int);
                }
                Some(form)
            },
            Event::Literal(x) => {
                let form = Form::literal(*x);
                proof { form.raise(0, bound); }
                Some(form)
            },
            Event::Allocate(row) => Form::record(row, env, Ghost(bound)),
            Event::Project(i, name) if *i < env.len() => match env[*i].content(*name, Ghost(bound)) {
                Some(content) => Some(content.copy()),
                None => None,
            },
            Event::View(i) if *i < env.len() => Some(env[*i].copy()),
            Event::Join(c, a, b) if *c < env.len() && *a < env.len() && *b < env.len() => {
                assert(env[*c as int].bounded(bound));
                match &env[*c] {
                    Form::Atom(_) if *a == *b => Some(env[*a].copy()),
                    Form::Atom(test) => Form::choose(test, &env[*a], &env[*b], Ghost(bound)),
                    _ => None,
                }
            },
            _ => None,
        }
    }

    // Append the answer to an operation and, if control may reach it, the request.
    fn request(&mut self, guard: usize, operator: Operator, operand: usize, arity: usize) -> (ok: bool)
        requires old(self).bounded(arity as int), arity + old(self).requests.len() < usize::MAX
        ensures
            ok ==> {
                &&& final(self).bounded(arity as int)
                &&& final(self).requests.len() <= old(self).requests.len() + 1
                &&& final(self).forms.len() == old(self).forms.len() + 1
                &&& forall|inputs: Inputs, world: World|
                    #[trigger] final(self).run(arity as int, inputs, world)
                        == old(self).run(arity as int, inputs, world)
                            .perform(guard, operator, operand, world)
            },
    {
        let ghost bound = arity + self.requests.len();
        let ghost past = *self;
        if guard >= self.forms.len() || operand >= self.forms.len() { return false; }
        assert(self.forms@[guard as int].bounded(bound) && self.forms@[operand as int].bounded(bound));
        let Form::Atom(test) = &self.forms[guard] else { return false; };
        let x = &self.forms[operand];
        let Partial { known, holds } = Form::decide(operator, x, Ghost(bound));
        let (yes, no) = (Tree::Leaf(Leaf::Bit(true)), Tree::Leaf(Leaf::Bit(false)));
        let reached = Tree::choose(test, &yes, &no, Ghost(bound));
        let reachable = Tree::choose(&known, &no, &reached, Ghost(bound));
        let opaque = matches!(operator, Operator::Named(_, Scalar::Opaque));
        let form = if let Tree::Leaf(Leaf::Bit(false)) = reachable {
            if opaque { Form::Opaque(Tree::Leaf(Leaf::Nothing)) } else { Form::Atom(holds) }
        } else {
            let next = arity + self.requests.len();
            let request = Request { guard: reachable, operator, operand: x.copy() };
            self.requests.push(request);
            assert(self.requests@.drop_last() =~= past.requests@);
            proof {
                known.raise(bound, bound + 1);
                holds.raise(bound, bound + 1);
                unaffected(self.forms@, bound);
                assert forall|inputs: Inputs, unknown: Unknown| {
                    let now = #[trigger] update(inputs, bound, unknown);
                    known.eval(now) == known.eval(inputs) && holds.eval(now) == holds.eval(inputs)
                } by {
                    known.stable(bound, inputs, unknown);
                    holds.stable(bound, inputs, unknown);
                }
            }
            if opaque { Form::input(next, Scalar::Opaque) } else {
                let answer = Tree::Test(next, Rc::new(yes), Rc::new(no));
                proof {
                    reveal_with_fuel(Tree::bounded, 2);
                    reveal_with_fuel(Tree::eval, 2);
                }
                Form::Atom(Tree::choose(&known, &holds, &answer, Ghost(bound + 1)))
            }
        };
        let ghost before = self.forms@;
        self.forms.push(form);
        assert forall|inputs: Inputs, world: World|
            #[trigger] self.run(arity as int, inputs, world)
                == past.run(arity as int, inputs, world).perform(guard, operator, operand, world) by {
            let now = replay(self.requests@, arity as int, inputs, world).inputs;
            let then = replay(past.requests@, arity as int, inputs, world).inputs;
            let run = past.run(arity as int, inputs, world);
            assert(values(self.forms@, now) =~= values(before, now).push(form.eval(now)));
            assert(reachable.eval(then) is Bit);
        }
        true
    }

    fn step(&mut self, event: &Event, arity: usize) -> (ok: bool)
        requires old(self).bounded(arity as int), arity + old(self).requests.len() < usize::MAX
        ensures
            ok ==> {
                &&& final(self).bounded(arity as int)
                &&& final(self).requests.len() <= old(self).requests.len() + 1
                &&& final(self).forms.len() == old(self).forms.len() + 1
                &&& forall|inputs: Inputs, world: World|
                    #[trigger] final(self).run(arity as int, inputs, world)
                        == event.step(old(self).run(arity as int, inputs, world), inputs, world)
            },
    {
        if let Event::Operate(guard, operator, operand) = event {
            return self.request(*guard, *operator, *operand, arity);
        }
        let Some(form) = self.pure(event, arity) else { return false; };
        let ghost past = *self;
        self.forms.push(form);
        assert forall|inputs: Inputs, world: World|
            #[trigger] self.run(arity as int, inputs, world)
                == event.step(past.run(arity as int, inputs, world), inputs, world) by {
            let now = replay(self.requests@, arity as int, inputs, world).inputs;
            assert(values(self.forms@, now) =~= values(past.forms@, now).push(form.eval(now)));
        }
        true
    }
}

pub fn normalize(code: &Vec<Event>, arity: usize) -> (out: Option<Normal>)
    requires arity + code.len() <= usize::MAX
    ensures
        out matches Some(normal) ==> normal.forms.len() == code.len()
            && forall|inputs: Inputs, world: World| #[trigger] evaluate(code@, inputs, world)
                == normal.run(arity as int, inputs, world),
{
    let mut normal = Normal { forms: Vec::new(), requests: Vec::new() };
    let mut i = 0;
    assert(forall|inputs: Inputs| #[trigger] values(normal.forms@, inputs) =~= Seq::empty());
    while i < code.len()
        invariant
            arity + code.len() <= usize::MAX,
            i <= code.len(), normal.bounded(arity as int), normal.requests.len() <= i,
            normal.forms.len() == i,
            forall|inputs: Inputs, world: World| #[trigger] evaluate(code@.take(i as int), inputs, world)
                == normal.run(arity as int, inputs, world),
        decreases code.len() - i
    {
        let ghost past = normal;
        assert(code@.take(i + 1).drop_last() =~= code@.take(i as int));
        if !normal.step(&code[i], arity) { return None; }
        assert forall|inputs: Inputs, world: World| #[trigger] evaluate(code@.take(i + 1), inputs, world)
            == normal.run(arity as int, inputs, world) by {
            assert(evaluate(code@.take(i as int), inputs, world)
                == past.run(arity as int, inputs, world));
        }
        i += 1;
    }
    assert(code@.take(i as int) =~= code@);
    Some(normal)
}

}
