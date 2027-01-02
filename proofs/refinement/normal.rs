use crate::decision::Tree;
use crate::records::{Data, Leaf, Row};
use crate::structure::{Shape, Value};
use crate::trace::{self, Event, evaluate, signature};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

// A value with a tree in place of every atom.
pub enum Form {
    Atom(Tree),
    End,
    Field(usize, Rc<Form>, Rc<Form>),
}

impl Form {
    pub open spec fn shape(self) -> Shape
        decreases self
    {
        match self {
            Self::Atom(_) => Shape::Atom,
            Self::End => Shape::End,
            Self::Field(k, x, rest) =>
                Shape::Field(k as nat, Box::new(x.shape()), Box::new(rest.shape())),
        }
    }

    pub open spec fn eval(self, input: Seq<bool>) -> Data
        decreases self
    {
        match self {
            Self::Atom(tree) => Value::Atom(tree.eval(input)),
            Self::End => Value::End,
            Self::Field(k, x, rest) =>
                Value::Field(k as nat, Box::new(x.eval(input)), Box::new(rest.eval(input))),
        }
    }

    pub open spec fn reduced(self, arity: int) -> bool
        decreases self
    {
        match self {
            Self::Atom(tree) => tree.reduced(0, arity),
            Self::End => true,
            Self::Field(_, x, rest) => x.reduced(arity) && rest.reduced(arity),
        }
    }

    pub proof fn unique(&self, other: &Form, arity: int)
        requires
            0 <= arity, self.reduced(arity), other.reduced(arity),
            forall|input: Seq<bool>| input.len() == arity
                ==> #[trigger] self.eval(input) == other.eval(input),
        ensures self == other
        decreases self
    {
        let some = Seq::new(arity as nat, |i: int| false);
        assert(self.eval(some) == other.eval(some));
        match (self, other) {
            (Self::Atom(a), Self::Atom(b)) => {
                assert forall|input: Seq<bool>| input.len() == arity
                    implies #[trigger] a.eval(input) == b.eval(input) by {
                    assert(self.eval(input) == other.eval(input));
                }
                a.unique(b, 0, arity);
            },
            (Self::Field(_, x, xs), Self::Field(_, y, ys)) => {
                assert forall|input: Seq<bool>| input.len() == arity
                    implies #[trigger] x.eval(input) == y.eval(input) by {
                    assert(self.eval(input) == other.eval(input));
                }
                assert forall|input: Seq<bool>| input.len() == arity
                    implies #[trigger] xs.eval(input) == ys.eval(input) by {
                    assert(self.eval(input) == other.eval(input));
                }
                x.unique(y, arity);
                xs.unique(ys, arity);
            },
            _ => (),
        }
    }

    pub fn same(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other)
        decreases self
    {
        match (self, other) {
            (Self::Atom(a), Self::Atom(b)) => a.same(b),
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
            Self::End => Self::End,
            Self::Field(k, x, rest) => Self::Field(*k, x.clone(), rest.clone()),
        }
    }

    fn member(&self, name: usize, Ghost(arity): Ghost<int>) -> (out: Option<&Form>)
        requires self.reduced(arity)
        ensures match out {
            Some(x) => x.reduced(arity) && self.shape().member(name as nat) == Some(x.shape())
                && forall|input: Seq<bool>| #[trigger] x.eval(input)
                    == self.eval(input).lookup(name as nat),
            None => self.shape().member(name as nat) is None,
        }
        decreases self
    {
        match self {
            Self::Field(k, x, rest) => if *k == name { Some(x) } else { rest.member(name, Ghost(arity)) },
            _ => None,
        }
    }

    fn choose(test: &Tree, a: &Form, b: &Form, Ghost(arity): Ghost<int>) -> (out: Option<Form>)
        requires
            0 <= arity <= usize::MAX,
            test.reduced(0, arity), a.reduced(arity), b.reduced(arity),
        ensures match out {
            Some(x) => x.reduced(arity) && a.shape() == b.shape() && a.shape() == x.shape()
                && forall|input: Seq<bool>| input.len() == arity ==> #[trigger] x.eval(input)
                    == if test.eval(input) == Leaf::Bit(true) { a.eval(input) } else { b.eval(input) },
            None => a.shape() != b.shape(),
        }
        decreases a
    {
        match (a, b) {
            (Self::Atom(a), Self::Atom(b)) =>
                Some(Self::Atom(Tree::choose(test, a, b, Ghost(0), Ghost(arity)))),
            (Self::End, Self::End) => Some(Self::End),
            (Self::Field(k, x, xs), Self::Field(l, y, ys)) if *k == *l => {
                let Some(content) = Self::choose(test, x, y, Ghost(arity)) else { return None; };
                let Some(rest) = Self::choose(test, xs, ys, Ghost(arity)) else { return None; };
                let field = Self::Field(*k, Rc::new(content), Rc::new(rest));
                assert forall|input: Seq<bool>| input.len() == arity
                    implies #[trigger] field.eval(input) == if test.eval(input) == Leaf::Bit(true) {
                        a.eval(input)
                    } else { b.eval(input) } by {
                    assert(content.eval(input) == x.eval(input) || content.eval(input) == y.eval(input));
                    assert(rest.eval(input) == xs.eval(input) || rest.eval(input) == ys.eval(input));
                }
                Some(field)
            },
            _ => None,
        }
    }

    fn record(row: &Row, env: &Vec<Form>, Ghost(arity): Ghost<int>) -> (out: Option<Form>)
        requires reduced(env@, arity)
        ensures match out {
            Some(x) => x.reduced(arity) && row.infer(shapes(env@)) == Some(x.shape())
                && forall|input: Seq<bool>| #[trigger] x.eval(input) == row.make(values(env@, input)),
            None => row.infer(shapes(env@)) is None,
        }
        decreases row
    {
        reveal_with_fuel(Form::shape, 4);
        reveal_with_fuel(Form::eval, 4);
        reveal_with_fuel(Form::reduced, 4);
        match row {
            Row::End => Some(Self::End),
            Row::Cons(f, rest) => {
                let Some(others) = Self::record(rest, env, Ghost(arity)) else { return None; };
                if f.value >= env.len() { return None; }
                let value = env[f.value].copy();
                assert(value.reduced(arity));
                let content = Self::Field(1, Rc::new(value), Rc::new(Self::End));
                let rank = Self::Atom(Tree::Leaf(Leaf::Rank(f.rank)));
                let property = Self::Field(0, Rc::new(rank), Rc::new(content));
                let form = Self::Field(f.name, Rc::new(property), Rc::new(others));
                assert forall|input: Seq<bool>|
                    #[trigger] form.eval(input) == row.make(values(env@, input)) by {}
                Some(form)
            },
        }
    }

    fn event(event: &Event, env: &Vec<Form>, arity: usize) -> (out: Option<Form>)
        requires reduced(env@, arity as int)
        ensures match out {
            Some(x) => x.reduced(arity as int) && event.infer(shapes(env@), arity) == Some(x.shape())
                && forall|input: Seq<bool>| input.len() == arity ==>
                    #[trigger] x.eval(input) == event.eval(values(env@, input), input),
            None => event.infer(shapes(env@), arity) is None,
        }
    {
        match event {
            Event::Argument(i) if *i < arity => {
                reveal_with_fuel(Tree::eval, 2);
                reveal_with_fuel(Tree::reduced, 2);
                let (yes, no) = (Tree::Leaf(Leaf::Bit(true)), Tree::Leaf(Leaf::Bit(false)));
                Some(Self::Atom(Tree::Test(*i, Rc::new(yes), Rc::new(no))))
            },
            Event::Literal(b) => Some(Self::Atom(Tree::Leaf(Leaf::Bit(*b)))),
            Event::Allocate(row) => Self::record(row, env, Ghost(arity as int)),
            Event::Project(i, name) if *i < env.len() =>
                match env[*i].member(*name, Ghost(arity as int)) {
                    Some(property) => match property.member(1, Ghost(arity as int)) {
                        Some(content) => Some(content.copy()),
                        None => None,
                    },
                    None => None,
                },
            Event::View(i) if *i < env.len() => Some(env[*i].copy()),
            Event::Join(c, a, b) if *c < env.len() && *a < env.len() && *b < env.len() => {
                assert(env[*c as int].reduced(arity as int));
                match &env[*c] {
                    Self::Atom(_) if *a == *b => Some(env[*a].copy()),
                    Self::Atom(test) => Self::choose(test, &env[*a], &env[*b], Ghost(arity as int)),
                    _ => None,
                }
            },
            _ => None,
        }
    }
}

pub open spec fn shapes(forms: Seq<Form>) -> Seq<Shape> {
    forms.map_values(|x: Form| x.shape())
}

pub open spec fn values(forms: Seq<Form>, input: Seq<bool>) -> Seq<Data> {
    forms.map_values(|x: Form| x.eval(input))
}

pub open spec fn reduced(forms: Seq<Form>, arity: int) -> bool {
    forall|i: int| 0 <= i < forms.len() ==> #[trigger] forms[i].reduced(arity)
}

pub fn normalize(code: &Vec<Event>, arity: usize) -> (out: Option<Vec<Form>>)
    ensures match out {
        Some(forms) => forms.len() == code.len() && reduced(forms@, arity as int)
            && signature(code@, arity) == Some(shapes(forms@))
            && forall|input: Seq<bool>| input.len() == arity ==>
                #[trigger] evaluate(code@, input) == values(forms@, input),
        None => signature(code@, arity) is None,
    }
{
    let mut forms: Vec<Form> = Vec::new();
    let mut i = 0;
    while i < code.len()
        invariant
            i <= code.len(), forms.len() == i, reduced(forms@, arity as int),
            signature(code@.take(i as int), arity) == Some(shapes(forms@)),
            forall|input: Seq<bool>| input.len() == arity ==>
                #[trigger] evaluate(code@.take(i as int), input) == values(forms@, input),
        decreases code.len() - i
    {
        let ghost before = forms@;
        assert(code@.take(i + 1).drop_last() =~= code@.take(i as int));
        match Form::event(&code[i], &forms, arity) {
            Some(form) => {
                forms.push(form);
                assert forall|input: Seq<bool>| input.len() == arity implies
                    #[trigger] evaluate(code@.take(i + 1), input) == values(forms@, input) by {
                    assert(evaluate(code@.take(i as int), input) == values(before, input));
                }
            },
            None => {
                proof { trace::ill_typed(code@, arity, i + 1); }
                return None;
            },
        }
        i += 1;
    }
    assert(code@.take(i as int) =~= code@);
    Some(forms)
}

}
