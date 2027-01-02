use crate::data::{Literal, Operator, Relation, Scalar};
use crate::decision::{Partial, Tree, generic, update};
use crate::records::{self, Data, Leaf, Row};
use crate::structure::{Shape, Value};
use crate::trace::{
    self, Call, Event, Inputs, Run, Unknown, World, decision, evaluate, kind, operand,
    operand_shape, scalar_shape, scalars, signature, silent,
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
    pub open spec fn shape(self) -> Shape
        decreases self
    {
        match self {
            Self::Atom(_) => Shape::Atom,
            Self::Opaque(_) => Shape::Named(0, Box::new(Shape::Atom)),
            Self::End => Shape::End,
            Self::Field(k, x, rest) =>
                Shape::Field(k as nat, Box::new(x.shape()), Box::new(rest.shape())),
        }
    }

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

    pub open spec fn reduced(self, bound: int) -> bool
        decreases self
    {
        match self {
            Self::Atom(tree) => tree.reduced(0, bound) && tree.decided(),
            Self::Opaque(tree) => tree.reduced(0, bound),
            Self::End => true,
            Self::Field(_, x, rest) => x.reduced(bound) && rest.reduced(bound),
        }
    }

    proof fn raise(&self, bound: int, high: int)
        requires self.reduced(bound), bound <= high
        ensures self.reduced(high)
        decreases self
    {
        match self {
            Self::Atom(tree) | Self::Opaque(tree) => tree.raise(0, bound, high),
            Self::End => (),
            Self::Field(_, x, rest) => {
                x.raise(bound, high);
                rest.raise(bound, high);
            },
        }
    }

    proof fn stable(&self, bound: int, inputs: Inputs, x: Unknown)
        requires self.reduced(bound)
        ensures self.eval(update(inputs, bound, x)) == self.eval(inputs)
        decreases self
    {
        match self {
            Self::Atom(tree) | Self::Opaque(tree) => tree.stable(0, bound, inputs, x),
            Self::End => (),
            Self::Field(_, content, rest) => {
                content.stable(bound, inputs, x);
                rest.stable(bound, inputs, x);
            },
        }
    }

    proof fn shaped(&self, inputs: Inputs)
        ensures self.eval(inputs).shape() == self.shape()
        decreases self
    {
        reveal_with_fuel(Value::shape, 2);
        if let Self::Field(_, x, rest) = self {
            x.shaped(inputs);
            rest.shaped(inputs);
        }
    }

    pub proof fn unique(&self, other: &Form, bound: int)
        requires
            self.reduced(bound), other.reduced(bound),
            forall|inputs: Inputs| generic(inputs)
                ==> #[trigger] self.eval(inputs) == other.eval(inputs),
        ensures self == other
        decreases self
    {
        let some = |i: int| Unknown { bit: false, token: Some(i as usize) };
        assert(self.eval(some) == other.eval(some));
        match (self, other) {
            (Self::Atom(a), Self::Atom(b)) | (Self::Opaque(a), Self::Opaque(b)) => {
                assert forall|inputs: Inputs| generic(inputs)
                    implies #[trigger] a.eval(inputs) == b.eval(inputs) by {
                    assert(self.eval(inputs) == other.eval(inputs));
                }
                a.unique(b, 0, bound);
            },
            (Self::Field(_, x, xs), Self::Field(_, y, ys)) => {
                assert forall|inputs: Inputs| generic(inputs)
                    implies #[trigger] x.eval(inputs) == y.eval(inputs) by {
                    assert(self.eval(inputs) == other.eval(inputs));
                }
                assert forall|inputs: Inputs| generic(inputs)
                    implies #[trigger] xs.eval(inputs) == ys.eval(inputs) by {
                    assert(self.eval(inputs) == other.eval(inputs));
                }
                x.unique(y, bound);
                xs.unique(ys, bound);
            },
            _ => (),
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
        requires self.reduced(bound)
        ensures match out {
            Some(x) => x.reduced(bound) && self.shape().member(name as nat) == Some(x.shape())
                && forall|inputs: Inputs| #[trigger] x.eval(inputs)
                    == self.eval(inputs).lookup(name as nat),
            None => self.shape().member(name as nat) is None
                && forall|inputs: Inputs| (#[trigger] self.eval(inputs)).lookup(name as nat) is End,
        }
        decreases self
    {
        reveal_with_fuel(Shape::member, 2);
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
        requires self.reduced(bound)
        ensures match out {
            Some(x) => x.reduced(bound) && operand_shape(self.shape(), name as nat) == Some(x.shape())
                && forall|inputs: Inputs| #[trigger] x.eval(inputs)
                    == self.eval(inputs).lookup(name as nat).lookup(1),
            None => operand_shape(self.shape(), name as nat) is None
                && forall|inputs: Inputs|
                    (#[trigger] self.eval(inputs)).lookup(name as nat).lookup(1) is End,
        }
    {
        let Some(property) = self.member(name, Ghost(bound)) else { return None; };
        let content = property.member(1, Ghost(bound));
        assert(forall|inputs: Inputs| (#[trigger] self.eval(inputs)).lookup(name as nat)
            == property.eval(inputs));
        content
    }

    fn scalars(&self, Ghost(bound): Ghost<int>) -> (ok: bool)
        requires self.reduced(bound)
        ensures ok == scalars(self.shape())
        decreases self
    {
        match self {
            Self::End => true,
            Self::Field(_, property, rest) => {
                let content = property.member(1, Ghost(bound));
                matches!(content, Some(Self::Atom(_) | Self::Opaque(_))) && rest.scalars(Ghost(bound))
            },
            _ => false,
        }
    }

    fn choose(test: &Tree, a: &Form, b: &Form, Ghost(bound): Ghost<int>) -> (out: Option<Form>)
        requires
            0 <= bound <= usize::MAX, test.decided(),
            test.reduced(0, bound), a.reduced(bound), b.reduced(bound),
        ensures match out {
            Some(x) => x.reduced(bound) && a.shape() == b.shape() && a.shape() == x.shape()
                && forall|inputs: Inputs| #[trigger] x.eval(inputs)
                    == if test.eval(inputs) == Leaf::Bit(true) { a.eval(inputs) } else { b.eval(inputs) },
            None => a.shape() != b.shape(),
        }
        decreases a
    {
        match (a, b) {
            (Self::Atom(a), Self::Atom(b)) =>
                Some(Self::Atom(Tree::choose(test, a, b, Ghost(0), Ghost(bound)))),
            (Self::Opaque(a), Self::Opaque(b)) =>
                Some(Self::Opaque(Tree::choose(test, a, b, Ghost(0), Ghost(bound)))),
            (Self::End, Self::End) => Some(Self::End),
            (Self::Field(k, x, xs), Self::Field(l, y, ys)) if *k == *l => {
                let Some(content) = Self::choose(test, x, y, Ghost(bound)) else { return None; };
                let Some(rest) = Self::choose(test, xs, ys, Ghost(bound)) else { return None; };
                let field = Self::Field(*k, Rc::new(content), Rc::new(rest));
                assert forall|inputs: Inputs|
                    #[trigger] field.eval(inputs) == if test.eval(inputs) == Leaf::Bit(true) {
                        a.eval(inputs)
                    } else { b.eval(inputs) } by {
                    assert(content.eval(inputs) == x.eval(inputs) || content.eval(inputs) == y.eval(inputs));
                    assert(rest.eval(inputs) == xs.eval(inputs) || rest.eval(inputs) == ys.eval(inputs));
                }
                Some(field)
            },
            _ => None,
        }
    }

    fn record(row: &Row, env: &Vec<Form>, Ghost(bound): Ghost<int>) -> (out: Option<Form>)
        requires reduced(env@, bound)
        ensures match out {
            Some(x) => x.reduced(bound) && row.infer(shapes(env@)) == Some(x.shape())
                && forall|inputs: Inputs| #[trigger] x.eval(inputs) == row.make(values(env@, inputs)),
            None => row.infer(shapes(env@)) is None,
        }
        decreases row
    {
        reveal_with_fuel(Form::shape, 4);
        reveal_with_fuel(Form::eval, 5);
        reveal_with_fuel(Form::reduced, 4);
        match row {
            Row::End => Some(Self::End),
            Row::Cons(f, rest) => {
                let Some(others) = Self::record(rest, env, Ghost(bound)) else { return None; };
                if f.value >= env.len() { return None; }
                let value = env[f.value].copy();
                assert(value.reduced(bound));
                let content = Self::Field(1, Rc::new(value), Rc::new(Self::End));
                let rank = Self::Atom(Tree::Leaf(Leaf::Rank(f.rank)));
                let property = Self::Field(0, Rc::new(rank), Rc::new(content));
                let form = Self::Field(f.name, Rc::new(property), Rc::new(others));
                assert forall|inputs: Inputs|
                    #[trigger] form.eval(inputs) == row.make(values(env@, inputs)) by {
                }
                Some(form)
            },
        }
    }

    // The input at `i`, read by its static kind.
    fn input(i: usize, scalar: Scalar) -> (x: Form)
        ensures
            x.reduced(i + 1), x.shape() == scalar_shape(scalar),
            forall|inputs: Inputs| #[trigger] x.eval(inputs) == trace::scalar(scalar, inputs(i as int)),
    {
        reveal_with_fuel(Tree::eval, 2);
        reveal_with_fuel(Tree::reduced, 2);
        reveal_with_fuel(Tree::decided, 2);
        match scalar {
            Scalar::Bit => {
                let (yes, no) = (Tree::Leaf(Leaf::Bit(true)), Tree::Leaf(Leaf::Bit(false)));
                Self::Atom(Tree::Test(i, Rc::new(yes), Rc::new(no)))
            },
            Scalar::Opaque => Self::Opaque(Tree::Leaf(Leaf::Input(i))),
        }
    }

    fn operand(&self, i: usize, Ghost(bound): Ghost<int>) -> (tree: Tree)
        requires self.reduced(bound)
        ensures
            tree.reduced(0, bound),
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
        requires 0 <= bound <= usize::MAX, x.reduced(bound)
        ensures
            out.reduced(0, bound),
            forall|inputs: Inputs| #[trigger] out.known.eval(inputs)
                == Leaf::Bit(decision(operator, x.eval(inputs)) is Some),
            forall|inputs: Inputs| #[trigger] out.holds.eval(inputs)
                == Leaf::Bit(decision(operator, x.eval(inputs)) == Some(true)),
    {
        match operator {
            Operator::Compare(relation) => Partial::compare(
                relation, &x.operand(0, Ghost(bound)), &x.operand(1, Ghost(bound)), Ghost(0), Ghost(bound),
            ),
            Operator::Truthy => Partial::truth(&x.operand(0, Ghost(bound)), Ghost(0), Ghost(bound)),
            Operator::Named(_, _) => Partial::constant(None),
        }
    }

    fn literal(x: Literal) -> (form: Form)
        ensures
            form.reduced(0), form.shape() == scalar_shape(trace::literal_kind(x)),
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

proof fn performed(requests: Seq<Request>, arity: int, inputs: Inputs, world: World)
    requires requests.len() > 0, requests[0].guard.eval(inputs) == Leaf::Bit(true)
    ensures replay(requests, arity, inputs, world).calls.len() > 0
    decreases requests.len()
{
    reveal_with_fuel(replay, 2);
    if requests.len() > 1 { performed(requests.drop_last(), arity, inputs, world); }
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
        assert(requests[i].operator == past[i].operator);
    } else {
        assert(requests[requests.len() - 1].operator == requests.last().operator);
    }
}

pub open spec fn shapes(forms: Seq<Form>) -> Seq<Shape> {
    forms.map_values(|x: Form| x.shape())
}

pub open spec fn values(forms: Seq<Form>, inputs: Inputs) -> Seq<Data> {
    forms.map_values(|x: Form| x.eval(inputs))
}

pub open spec fn reduced(forms: Seq<Form>, bound: int) -> bool {
    forall|i: int| 0 <= i < forms.len() ==> #[trigger] forms[i].reduced(bound)
}

// A later input changes no value.
proof fn unaffected(forms: Seq<Form>, bound: int)
    requires reduced(forms, bound)
    ensures
        reduced(forms, bound + 1),
        forall|inputs: Inputs, x: Unknown|
            values(forms, #[trigger] update(inputs, bound, x)) == values(forms, inputs),
{
    assert forall|i: int| 0 <= i < forms.len() implies (#[trigger] forms[i]).reduced(bound + 1) by {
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

    pub open spec fn reduced(self, arity: int) -> bool {
        &&& reduced(self.forms@, arity + self.requests.len())
        &&& self.requests.len() > 0 ==> {
            let guard = self.requests[0].guard;
            guard.reduced(0, arity) && guard.binary() && guard != Tree::Leaf(Leaf::Bit(false))
        }
    }

    // Some execution performs the first request.
    pub proof fn observable(self, arity: int, world: World) -> (inputs: Inputs)
        requires self.reduced(arity), self.requests.len() > 0
        ensures self.run(arity, inputs, world).calls.len() > 0
    {
        let guard = self.requests[0].guard;
        guard.satisfiable(arity);
        let inputs = choose|inputs: Inputs| generic(inputs)
            && #[trigger] guard.eval(inputs) == Leaf::Bit(true);
        performed(self.requests@, arity, inputs, world);
        inputs
    }

    fn pure(&self, event: &Event, arity: usize) -> (out: Option<Form>)
        requires
            self.reduced(arity as int), !(event is Operate),
            arity + self.requests.len() <= usize::MAX,
        ensures match out {
            Some(x) => x.reduced(arity + self.requests.len())
                && event.infer(shapes(self.forms@), arity) == Some(x.shape())
                && forall|inputs: Inputs, world: World|
                    x.eval(replay(self.requests@, arity as int, inputs, world).inputs)
                        == event.eval((#[trigger] self.run(arity as int, inputs, world)).env, inputs),
            None => event.infer(shapes(self.forms@), arity) is None,
        }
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
                assert(env[*c as int].reduced(bound));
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
        requires old(self).reduced(arity as int), arity + old(self).requests.len() < usize::MAX
        ensures
            ok == (Event::Operate(guard, operator, operand)
                .infer(shapes(old(self).forms@), arity) is Some),
            ok ==> {
                &&& final(self).reduced(arity as int)
                &&& final(self).requests.len() <= old(self).requests.len() + 1
                &&& shapes(final(self).forms@)
                    == shapes(old(self).forms@).push(scalar_shape(kind(operator)))
                &&& forall|inputs: Inputs, world: World|
                    #[trigger] final(self).run(arity as int, inputs, world)
                        == old(self).run(arity as int, inputs, world)
                            .perform(guard, operator, operand, world)
            },
    {
        let ghost bound = arity + self.requests.len();
        let ghost past = *self;
        if guard >= self.forms.len() || operand >= self.forms.len() { return false; }
        assert(self.forms@[guard as int].reduced(bound) && self.forms@[operand as int].reduced(bound));
        let Form::Atom(test) = &self.forms[guard] else { return false; };
        let x = &self.forms[operand];
        if !x.scalars(Ghost(bound)) { return false; }
        let Partial { known, holds } = Form::decide(operator, x, Ghost(bound));
        let (yes, no) = (Tree::Leaf(Leaf::Bit(true)), Tree::Leaf(Leaf::Bit(false)));
        let reached = Tree::choose(test, &yes, &no, Ghost(0), Ghost(bound));
        proof { known.two_valued(|i: int| silent()); }
        let reachable = Tree::choose(&known, &no, &reached, Ghost(0), Ghost(bound));
        assert forall|inputs: Inputs| #[trigger] reachable.eval(inputs) == Leaf::Bit(
            decision(operator, x.eval(inputs)) is None && test.eval(inputs) == Leaf::Bit(true)
        ) by { assert(known.eval(inputs) is Bit); }
        let opaque = matches!(operator, Operator::Named(_, Scalar::Opaque));
        let form = if let Tree::Leaf(Leaf::Bit(false)) = reachable {
            if opaque { Form::Opaque(Tree::Leaf(Leaf::Nothing)) } else {
                proof { holds.two_valued(|i: int| silent()); }
                Form::Atom(holds)
            }
        } else {
            let next = arity + self.requests.len();
            let request = Request { guard: reachable, operator, operand: x.copy() };
            self.requests.push(request);
            assert(self.requests@.drop_last() =~= past.requests@);
            proof {
                known.raise(0, bound, bound + 1);
                holds.raise(0, bound, bound + 1);
                holds.two_valued(|i: int| silent());
                unaffected(self.forms@, bound);
                assert forall|inputs: Inputs, unknown: Unknown| {
                    let now = #[trigger] update(inputs, bound, unknown);
                    known.eval(now) == known.eval(inputs) && holds.eval(now) == holds.eval(inputs)
                } by {
                    known.stable(0, bound, inputs, unknown);
                    holds.stable(0, bound, inputs, unknown);
                }
            }
            if opaque { Form::input(next, Scalar::Opaque) } else {
                let answer = Tree::Test(next, Rc::new(yes), Rc::new(no));
                proof {
                    reveal_with_fuel(Tree::reduced, 2);
                    reveal_with_fuel(Tree::decided, 2);
                    reveal_with_fuel(Tree::eval, 2);
                }
                Form::Atom(Tree::choose(&known, &holds, &answer, Ghost(0), Ghost(bound + 1)))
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
            assert(run.env[operand as int] == x.eval(then));
            assert(run.env[guard as int] == Value::Atom(test.eval(then)));
            assert(reachable.eval(then) is Bit);
            assert(known.eval(then) is Bit && holds.eval(then) is Bit);
            assert(values(before, now) == run.env);
            assert(form.eval(now) == run.perform(guard, operator, operand, world).env.last());
        }
        true
    }

    fn step(&mut self, event: &Event, arity: usize) -> (ok: bool)
        requires old(self).reduced(arity as int), arity + old(self).requests.len() < usize::MAX
        ensures
            ok == (event.infer(shapes(old(self).forms@), arity) is Some),
            ok ==> {
                &&& final(self).reduced(arity as int)
                &&& final(self).requests.len() <= old(self).requests.len() + 1
                &&& !(event is Operate) ==> final(self).requests.len() == old(self).requests.len()
                &&& shapes(final(self).forms@) == shapes(old(self).forms@)
                    .push(event.infer(shapes(old(self).forms@), arity).unwrap())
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
    ensures match out {
        Some(normal) => {
            &&& normal.reduced(arity as int)
            &&& signature(code@, arity) == Some(shapes(normal.forms@))
            &&& normal.forms.len() == code.len()
            &&& forall|inputs: Inputs, world: World| #[trigger] evaluate(code@, inputs, world)
                == normal.run(arity as int, inputs, world)
        },
        None => signature(code@, arity) is None,
    }
{
    let mut normal = Normal { forms: Vec::new(), requests: Vec::new() };
    let mut i = 0;
    assert(forall|inputs: Inputs| #[trigger] values(normal.forms@, inputs) =~= Seq::empty());
    while i < code.len()
        invariant
            arity + code.len() <= usize::MAX,
            i <= code.len(), normal.reduced(arity as int), normal.requests.len() <= i,
            normal.forms.len() == i,
            signature(code@.take(i as int), arity) == Some(shapes(normal.forms@)),
            forall|inputs: Inputs, world: World| #[trigger] evaluate(code@.take(i as int), inputs, world)
                == normal.run(arity as int, inputs, world),
        decreases code.len() - i
    {
        let ghost past = normal;
        assert(code@.take(i + 1).drop_last() =~= code@.take(i as int));
        if !normal.step(&code[i], arity) {
            proof { trace::ill_typed(code@, arity, i + 1); }
            return None;
        }
        assert(shapes(normal.forms@).len() == i + 1);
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
