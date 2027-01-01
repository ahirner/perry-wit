use vstd::prelude::*;

verus! {

// A row is ordered. Its first matching label binds a projection or a lexical use.
pub enum Shape {
    Atom,
    End,
    Field(nat, Box<Shape>, Box<Shape>),
    Named(nat, Box<Shape>),
    Variant(Box<Shape>),
    Invalid,
}

#[verifier::reject_recursive_types(A)]
pub enum Value<A> {
    Atom(A),
    End,
    Field(nat, Box<Value<A>>, Box<Value<A>>),
    Named(nat, Box<Value<A>>),
    Variant(nat, Box<Value<A>>, Box<Shape>),
}

impl<A> Value<A> {
    pub open spec fn shape(self) -> Shape
        decreases self
    {
        match self {
            Self::Atom(_) => Shape::Atom,
            Self::End => Shape::End,
            Self::Field(k, x, xs) => Shape::Field(k, Box::new(x.shape()), Box::new(xs.shape())),
            Self::Named(id, x) => Shape::Named(id, Box::new(x.shape())),
            Self::Variant(tag, x, cases) => if cases.member(tag) == Some(x.shape()) {
                Shape::Variant(cases)
            } else { Shape::Invalid },
        }
    }

    pub open spec fn lookup(self, name: nat) -> Self
        decreases self
    {
        match self {
            Self::Field(k, x, xs) => if k == name { *x } else { xs.lookup(name) },
            Self::Named(_, x) => x.lookup(name),
            _ => Self::End,
        }
    }

    pub open spec fn slot(self, index: nat) -> Self
        decreases self
    {
        match self {
            Self::Field(_, x, xs) => if index == 0 { *x } else { xs.slot((index - 1) as nat) },
            Self::Named(_, x) => x.slot(index),
            _ => Self::End,
        }
    }

    pub open spec fn payload(self, tag: nat) -> Option<Self> {
        match self {
            Self::Variant(k, x, _) if k == tag => Some(*x),
            _ => None,
        }
    }
}

impl Shape {
    pub open spec fn alternative(self, tag: nat) -> Option<Self> {
        match self { Self::Variant(cases) => cases.member(tag), _ => None }
    }

    pub open spec fn branch(self, tag: nat, frame: Shape) -> Shape {
        Shape::Field(tag, Box::new(self.alternative(tag).unwrap_or(Shape::Invalid)), Box::new(frame))
    }

    pub open spec fn member(self, name: nat) -> Option<Shape>
        decreases self
    {
        match self {
            Self::Field(k, x, xs) => if name == k { Some(*x) } else { xs.member(name) },
            Self::Named(_, x) => x.member(name),
            _ => None,
        }
    }

    pub open spec fn at(self, index: nat) -> Option<Shape>
        decreases self
    {
        match self {
            Self::Field(_, x, xs) => if index == 0 { Some(*x) } else { xs.at((index - 1) as nat) },
            Self::Named(_, x) => x.at(index),
            _ => None,
        }
    }

    pub proof fn offset(self, k: nat)
        ensures self.at(self.index(k)) == self.member(k)
        decreases self
    {
        match self {
            Self::Field(n, _, tail) if n != k => tail.offset(k),
            Self::Named(_, x) => x.offset(k),
            _ => (),
        }
    }

    pub open spec fn index(self, name: nat) -> nat
        decreases self
    {
        match self {
            Self::Field(k, _, xs) => if name == k { 0 } else { 1 + xs.index(name) },
            Self::Named(_, x) => x.index(name),
            _ => 0,
        }
    }

    pub open spec fn resolved(self, name: nat) -> Shape {
        self.member(name).unwrap_or(Shape::End)
    }
}

pub proof fn projection<A>(v: Value<A>, name: nat)
    ensures
        v.lookup(name) == v.slot(v.shape().index(name)),
        v.lookup(name).shape() == v.shape().resolved(name)
    decreases v
{
    match v {
        Value::Field(k, _, xs) if k != name => projection(*xs, name),
        Value::Named(_, x) => projection(*x, name),
        _ => (),
    }
}

#[verifier::reject_recursive_types(A)]
pub enum Term<A> {
    Input,
    Literal(Value<A>),
    Field(nat, Box<Term<A>>, Box<Term<A>>),
    Name(nat, Box<Term<A>>),
    Tag(nat, Box<Term<A>>, Box<Shape>),
    Get(nat, Box<Term<A>>),
    Let(nat, Box<Term<A>>, Box<Term<A>>),
    Case(Box<Term<A>>, nat, Box<Term<A>>, Box<Term<A>>),
}

#[verifier::reject_recursive_types(A)]
pub enum Tree<A> {
    Frame,
    Constant(Value<A>),
    Pair(nat, Box<Tree<A>>, Box<Tree<A>>),
    Pack(nat, Box<Tree<A>>),
    Inject(nat, Box<Tree<A>>, Box<Shape>),
    Load(nat, Box<Tree<A>>),
    Bind(nat, Box<Tree<A>>, Box<Tree<A>>),
    Switch(Box<Tree<A>>, nat, Box<Tree<A>>, Box<Tree<A>>),
}

impl<A> Term<A> {
    pub open spec fn output(self, input: Shape) -> Shape
        decreases self
    {
        match self {
            Self::Input => input,
            Self::Literal(x) => x.shape(),
            Self::Field(k, x, xs) => Shape::Field(k, Box::new(x.output(input)), Box::new(xs.output(input))),
            Self::Name(id, x) => Shape::Named(id, Box::new(x.output(input))),
            Self::Tag(_, _, cases) => Shape::Variant(cases),
            Self::Get(k, x) => x.output(input).resolved(k),
            Self::Let(k, x, b) => b.output(Shape::Field(k, Box::new(x.output(input)), Box::new(input))),
            Self::Case(_, _, _, r) => r.output(input),
        }
    }

    pub open spec fn typed(self, input: Shape) -> bool
        decreases self
    {
        match self {
            Self::Input | Self::Literal(_) => true,
            Self::Field(_, x, xs) => x.typed(input) && xs.typed(input),
            Self::Name(_, x) => x.typed(input),
            Self::Tag(k, x, cases) => x.typed(input) && cases.member(k) == Some(x.output(input)),
            Self::Get(k, x) => x.typed(input) && x.output(input).member(k) is Some,
            Self::Let(k, x, b) => x.typed(input)
                && b.typed(Shape::Field(k, Box::new(x.output(input)), Box::new(input))),
            Self::Case(t, k, l, r) => {
                let shape = t.output(input);
                let branch = shape.branch(k, input);
                t.typed(input) && shape.alternative(k) is Some
                    && l.typed(branch) && r.typed(input) && l.output(branch) == r.output(input)
            },
        }
    }

    pub open spec fn eval(self, frame: Value<A>) -> Value<A>
        decreases self
    {
        match self {
            Self::Input => frame,
            Self::Literal(x) => x,
            Self::Field(k, x, xs) => Value::Field(k, Box::new(x.eval(frame)), Box::new(xs.eval(frame))),
            Self::Name(id, x) => Value::Named(id, Box::new(x.eval(frame))),
            Self::Tag(tag, x, cases) => Value::Variant(tag, Box::new(x.eval(frame)), cases),
            Self::Get(k, x) => x.eval(frame).lookup(k),
            Self::Let(k, x, b) => b.eval(Value::Field(k, Box::new(x.eval(frame)), Box::new(frame))),
            Self::Case(t, k, l, r) => match t.eval(frame).payload(k) {
                Some(x) => l.eval(Value::Field(k, Box::new(x), Box::new(frame))),
                None => r.eval(frame),
            },
        }
    }

    pub open spec fn specialize(self, input: Shape) -> Tree<A>
        decreases self
    {
        match self {
            Self::Input => Tree::Frame,
            Self::Literal(x) => Tree::Constant(x),
            Self::Field(k, x, xs) => Tree::Pair(k, Box::new(x.specialize(input)), Box::new(xs.specialize(input))),
            Self::Name(id, x) => Tree::Pack(id, Box::new(x.specialize(input))),
            Self::Tag(tag, x, cases) => Tree::Inject(tag, Box::new(x.specialize(input)), cases),
            Self::Get(k, x) => Tree::Load(x.output(input).index(k), Box::new(x.specialize(input))),
            Self::Let(k, x, b) => Tree::Bind(k, Box::new(x.specialize(input)),
                Box::new(b.specialize(Shape::Field(k, Box::new(x.output(input)), Box::new(input))))),
            Self::Case(t, k, l, r) => Tree::Switch(Box::new(t.specialize(input)), k,
                Box::new(l.specialize(t.output(input).branch(k, input))), Box::new(r.specialize(input))),
        }
    }
}

impl<A> Tree<A> {
    pub open spec fn check(self, input: Shape) -> Option<Shape>
        decreases self
    {
        match self {
            Self::Frame => Some(input),
            Self::Constant(v) => Some(v.shape()),
            Self::Pair(k, x, xs) => match (x.check(input), xs.check(input)) {
                (Some(a), Some(b)) => Some(Shape::Field(k, Box::new(a), Box::new(b))),
                _ => None,
            },
            Self::Pack(id, x) => match x.check(input) { Some(t) => Some(Shape::Named(id, Box::new(t))), None => None },
            Self::Inject(k, x, cases) => match x.check(input) {
                Some(t) if cases.member(k) == Some(t) => Some(Shape::Variant(cases)),
                _ => None,
            },
            Self::Load(i, x) => match x.check(input) { Some(t) => t.at(i), _ => None },
            Self::Bind(k, x, b) => match x.check(input) {
                Some(t) => b.check(Shape::Field(k, Box::new(t), Box::new(input))),
                _ => None,
            },
            Self::Switch(t, k, l, r) => match t.check(input) {
                Some(s) if s.alternative(k) is Some && l.check(s.branch(k, input)) == r.check(input) =>
                    r.check(input),
                _ => None,
            },
        }
    }

    pub open spec fn run(self, frame: Value<A>) -> Value<A>
        decreases self
    {
        match self {
            Self::Frame => frame,
            Self::Constant(x) => x,
            Self::Pair(k, x, xs) => Value::Field(k, Box::new(x.run(frame)), Box::new(xs.run(frame))),
            Self::Pack(id, x) => Value::Named(id, Box::new(x.run(frame))),
            Self::Inject(tag, x, cases) => Value::Variant(tag, Box::new(x.run(frame)), cases),
            Self::Load(i, x) => x.run(frame).slot(i),
            Self::Bind(k, x, b) => b.run(Value::Field(k, Box::new(x.run(frame)), Box::new(frame))),
            Self::Switch(t, k, l, r) => match t.run(frame) {
                Value::Variant(tag, x, _) if tag == k => l.run(Value::Field(k, x, Box::new(frame))),
                _ => r.run(frame),
            },
        }
    }
}

pub proof fn check_specialization<A>(e: Term<A>, input: Shape)
    requires e.typed(input)
    ensures e.specialize(input).check(input) == Some(e.output(input))
    decreases e
{
    match e {
        Term::Field(_, x, xs) => { check_specialization(*x, input); check_specialization(*xs, input); }
        Term::Name(_, x) | Term::Tag(_, x, _) => check_specialization(*x, input),
        Term::Get(k, x) => { check_specialization(*x, input); x.output(input).offset(k); }
        Term::Let(k, x, b) => {
            check_specialization(*x, input);
            check_specialization(*b, Shape::Field(k, Box::new(x.output(input)), Box::new(input)));
        }
        Term::Case(t, k, l, r) => {
            check_specialization(*t, input);
            check_specialization(*l, t.output(input).branch(k, input));
            check_specialization(*r, input);
        }
        _ => (),
    }
}

pub proof fn specialize<A>(e: Term<A>, v: Value<A>)
    requires e.typed(v.shape())
    ensures
        e.eval(v).shape() == e.output(v.shape()),
        e.specialize(v.shape()).run(v) == e.eval(v)
    decreases e
{
    match e {
        Term::Field(_, x, xs) => { specialize(*x, v); specialize(*xs, v); }
        Term::Name(_, x) | Term::Tag(_, x, _) => specialize(*x, v),
        Term::Get(k, x) => { specialize(*x, v); projection(x.eval(v), k); }
        Term::Let(k, x, b) => {
            specialize(*x, v);
            specialize(*b, Value::Field(k, Box::new(x.eval(v)), Box::new(v)));
        }
        Term::Case(t, k, l, r) => {
            specialize(*t, v);
            if let Some(x) = t.eval(v).payload(k) {
                let branch = Value::Field(k, Box::new(x), Box::new(v));
                assert(branch.shape() == t.output(v.shape()).branch(k, v.shape()));
                specialize(*l, branch);
            } else { specialize(*r, v); }
        }
        _ => (),
    }
}

}
