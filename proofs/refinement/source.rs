use crate::data::{Def, Hir, HirOp, Sort};
use crate::env::*;
use crate::records::{Field, Row};
use crate::trace::{self, Event};
use crate::structure::{Shape, Value};
use vstd::prelude::*;

verus! {

impl Row {
    pub open spec fn insert(self, f: Field) -> Option<Row>
        decreases self
    {
        match self {
            Self::End => Some(Self::Cons(f, Box::new(Self::End))),
            Self::Cons(g, tail) => {
                if f.name == g.name { None }
                else if f.name < g.name { Some(Self::Cons(f, Box::new(self))) }
                else {
                    match tail.insert(f) {
                        Some(r) => Some(Self::Cons(g, Box::new(r))),
                        None => None,
                    }
                }
            },
        }
    }

    fn put(self, f: Field) -> (row: Option<Row>)
        ensures row == self.insert(f)
        decreases self
    {
        match self {
            Self::End => Some(Self::Cons(f, Box::new(Self::End))),
            Self::Cons(g, tail) => {
                if f.name == g.name { None }
                else if f.name < g.name {
                    Some(Self::Cons(f, Box::new(Self::Cons(g, tail))))
                } else {
                    match tail.put(f) {
                        Some(r) => Some(Self::Cons(g, Box::new(r))),
                        None => None,
                    }
                }
            },
        }
    }
}

// HIR operands are visited left to right. Rank survives canonicalization, even
// when the declaration layout and the evaluation order differ.
pub open spec fn fields(names: Seq<usize>, stack: Seq<usize>, base: int) -> Option<Row>
    decreases names.len()
{
    if names.len() == 0 { Some(Row::End) }
    else {
        match fields(names.drop_last(), stack, base) {
            None => None,
            Some(r) => r.insert(Field {
                name: names.last(),
                value: stack[base + names.len() - 1],
                rank: (names.len() - 1) as usize,
            }),
        }
    }
}

fn object(names: &Vec<usize>, stack: &Vec<usize>, base: usize) -> (row: Option<Row>)
    requires base + names.len() == stack.len()
    ensures row == fields(names@, stack@, base as int)
{
    let mut row = Some(Row::End);
    let mut i = 0;
    while i < names.len()
        invariant
            base + names.len() == stack.len(),
            i <= names.len(),
            row == fields(names@.take(i as int), stack@, base as int),
        decreases names.len() - i
    {
        assert(names@.take(i + 1).drop_last() =~= names@.take(i as int));
        assert(names@.take(i + 1).last() == names@[i as int]);
        row = match row {
            None => None,
            Some(r) => r.put(Field { name: names[i], value: stack[base + i], rank: i }),
        };
        i += 1;
    }
    assert(names@.take(i as int) =~= names@);
    row
}

pub struct State {
    pub scope: Bindings,
    pub stack: Vec<usize>,
    pub scopes: Vec<(usize, usize)>,
    pub code: Vec<Event>,
    pub returned: Option<usize>,
}

pub struct Frame {
    pub scope: Seq<(usize, usize)>,
    pub stack: Seq<usize>,
    pub scopes: Seq<(usize, usize)>,
    pub code: Seq<Event>,
    pub returned: Option<usize>,
}

impl View for State {
    type V = Frame;
    open spec fn view(&self) -> Frame {
        Frame {
            scope: self.scope@, stack: self.stack@, scopes: self.scopes@,
            code: self.code@, returned: self.returned,
        }
    }
}

pub open spec fn view(result: Option<State>) -> Option<Frame> {
    match result { None => None, Some(s) => Some(s@) }
}

impl Frame {
    pub open spec fn emit(self, count: int, op: Event) -> Option<Self> {
        Some(Self {
            stack: self.stack.take(self.stack.len() - count).push(self.code.len() as usize),
            code: self.code.push(op),
            ..self
        })
    }

    pub open spec fn step(self, op: HirOp) -> Option<Self> {
        let stack = self.stack;
        let n = stack.len();
        let base = if self.scopes.len() == 0 { 0 } else { self.scopes.last().1 as int };
        if self.returned is Some { None }
        else {
            match op {
                HirOp::Use(id) => match resolve(self.scope, id) {
                    Some(i) => Some(Self { stack: stack.push(i), ..self }),
                    None => None,
                },
                HirOp::Literal(b) => self.emit(0, Event::Literal(b)),
                HirOp::Object(names) if base + names.len() <= n =>
                    match fields(names@, stack, n - names.len()) {
                        Some(r) => self.emit(names.len() as int, Event::Allocate(r)),
                        None => None,
                    },
                HirOp::Get(name) if n > base => self.emit(1, Event::Project(stack.last(), name)),
                HirOp::Conditional if n >= base + 3 =>
                    self.emit(3, Event::Join(stack[n - 3], stack[n - 2], stack.last())),
                HirOp::OpenScope => Some(Self {
                    scopes: self.scopes.push((self.scope.len() as usize, n as usize)), ..self
                }),
                HirOp::CloseScope if self.scopes.len() > 0 && n == base + 1
                    && self.scopes.last().0 <= self.scope.len() => Some(Self {
                        scope: self.scope.take(self.scopes.last().0 as int),
                        scopes: self.scopes.drop_last(), ..self
                    }),
                HirOp::Bind(id) if n == base + 1 && resolve(self.scope, id) is None => Some(Self {
                    scope: self.scope.push((id, stack.last())), stack: stack.drop_last(), ..self
                }),
                HirOp::Return if n == 1 && self.scopes.len() == 0 => Some(Self { returned: Some(stack.last()), ..self }),
                _ => None,
            }
        }
    }
}

impl State {
    fn emit(mut self, count: usize, op: Event) -> (out: Option<State>)
        requires count <= self.stack.len()
        ensures view(out) == self@.emit(count as int, op)
    {
        self.stack.truncate(self.stack.len() - count);
        self.stack.push(self.code.len());
        self.code.push(op);
        Some(self)
    }

    fn step(mut self, op: &HirOp) -> (out: Option<State>)
        ensures view(out) == self@.step(*op)
    {
        if self.returned.is_some() { return None; }
        let n = self.stack.len();
        let base = match self.scopes.last() { Some((_, depth)) => *depth, None => 0 };
        let available = n.saturating_sub(base);
        match op {
            HirOp::Use(id) => match lookup(&self.scope, *id) {
                Some(i) => {
                    self.stack.push(i);
                    Some(self)
                },
                None => None,
            },
            HirOp::Literal(b) => self.emit(0, Event::Literal(*b)),
            HirOp::Object(names) if base <= n && names.len() <= available =>
                match object(names, &self.stack, n - names.len()) {
                    Some(r) => self.emit(names.len(), Event::Allocate(r)),
                    None => None,
                },
            HirOp::Get(name) if n > base => {
                let x = self.stack[n - 1];
                self.emit(1, Event::Project(x, *name))
            },
            HirOp::Conditional if available >= 3 => {
                let join = Event::Join(self.stack[n - 3], self.stack[n - 2], self.stack[n - 1]);
                self.emit(3, join)
            },
            HirOp::OpenScope => {
                self.scopes.push((self.scope.len(), n));
                Some(self)
            },
            HirOp::CloseScope if available == 1 => {
                let Some((depth, _)) = self.scopes.pop() else { return None; };
                if depth > self.scope.len() { return None; }
                self.scope.truncate(depth);
                Some(self)
            },
            HirOp::Bind(id) if available == 1 && lookup(&self.scope, *id).is_none() => {
                self.scope.push((*id, self.stack.pop().unwrap()));
                Some(self)
            },
            HirOp::Return if n == 1 && self.scopes.len() == 0 => {
                self.returned = Some(self.stack[0]);
                Some(self)
            },
            _ => None,
        }
    }
}

pub open spec fn parameters(params: Seq<Def>) -> Option<Frame>
    decreases params.len()
{
    if params.len() == 0 {
        Some(Frame {
            scope: Seq::empty(), stack: Seq::empty(), scopes: Seq::empty(),
            code: Seq::empty(), returned: None,
        })
    } else {
        match parameters(params.drop_last()) {
            Some(s) if params.last().ty == Sort::Bit && resolve(s.scope, params.last().id) is None => {
                let i = (params.len() - 1) as usize;
                Some(Frame {
                    scope: s.scope.push((params.last().id, i)),
                    code: s.code.push(Event::Argument(i)), ..s
                })
            },
            _ => None,
        }
    }
}

fn initial(params: &Vec<Def>) -> (out: Option<State>)
    ensures view(out) == parameters(params@)
{
    let mut state = Some(State {
        scope: Vec::new(), stack: Vec::new(), scopes: Vec::new(),
        code: Vec::new(), returned: None,
    });
    let mut i = 0;
    while i < params.len()
        invariant i <= params.len(), view(state) == parameters(params@.take(i as int))
        decreases params.len() - i
    {
        assert(params@.take(i + 1).drop_last() =~= params@.take(i as int));
        assert(params@.take(i + 1).last() == params@[i as int]);
        state = match state {
            Some(mut s) if matches!(params[i].ty, Sort::Bit)
                && lookup(&s.scope, params[i].id).is_none() => {
                s.scope.push((params[i].id, i));
                s.code.push(Event::Argument(i));
                Some(s)
            },
            _ => None,
        };
        i += 1;
    }
    assert(params@.take(i as int) =~= params@);
    state
}

pub open spec fn run(params: Seq<Def>, body: Seq<HirOp>) -> Option<Frame>
    decreases body.len()
{
    if body.len() == 0 { parameters(params) }
    else {
        match run(params, body.drop_last()) {
            Some(s) => s.step(body.last()),
            None => None,
        }
    }
}

pub open spec fn interpret(h: Hir) -> Option<Frame> {
    run(h.params@, h.body@)
}

pub open spec fn supported(h: Hir) -> bool {
    match interpret(h) {
        Some(s) => s.returned is Some && s.returned.unwrap() < s.code.len()
            && trace::signature(s.code, h.params.len()) is Some,
        None => false,
    }
}

pub fn interpret_hir(h: &Hir) -> (out: Option<State>)
    ensures view(out) == interpret(*h)
{
    let mut state = initial(&h.params);
    let mut i = 0;
    while i < h.body.len()
        invariant i <= h.body.len(), view(state) == run(h.params@, h.body@.take(i as int))
        decreases h.body.len() - i
    {
        assert(h.body@.take(i + 1).drop_last() =~= h.body@.take(i as int));
        assert(h.body@.take(i + 1).last() == h.body@[i as int]);
        state = match state {
            Some(s) => s.step(&h.body[i]),
            None => None,
        };
        i += 1;
    }
    assert(h.body@.take(i as int) =~= h.body@);
    state
}

pub fn admit(h: &Hir) -> (ok: bool)
    ensures ok == supported(*h)
{
    match interpret_hir(h) {
        Some(s) => match s.returned {
            Some(i) => i < s.code.len() && trace::check(&s.code, h.params.len()).is_some(),
            None => false,
        },
        None => false,
    }
}

pub open spec fn result(h: Hir, input: Seq<bool>) -> Value<bool>
    recommends supported(h), input.len() == h.params.len()
{
    let source = interpret(h).unwrap();
    trace::evaluate(source.code, input, false)[source.returned.unwrap() as int]
}

pub open spec fn result_type(h: Hir) -> Shape
    recommends supported(h)
{
    let s = interpret(h).unwrap();
    trace::signature(s.code, h.params.len()).unwrap()[s.returned.unwrap() as int].shape()
}

pub proof fn type_safety(h: Hir, input: Seq<bool>)
    requires supported(h), input.len() == h.params.len()
    ensures result(h, input).shape() == result_type(h), result_type(h) != Shape::Invalid
{
    let s = interpret(h).unwrap();
    trace::preservation(s.code, input, h.params.len());
    let values = trace::evaluate(s.code, input, false);
    let types = trace::signature(s.code, h.params.len()).unwrap();
    let i = s.returned.unwrap() as int;
    assert(values[i].shape() == types[i].shape());
}

}
