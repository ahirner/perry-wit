use crate::data::{Def, Hir, HirOp, Literal};
use crate::env::*;
use crate::records::{Data, Field, Row};
use crate::normal::normalize;
use crate::trace::{self, Call, Event, Inputs, World};
use crate::structure::Shape;
use vstd::prelude::*;

verus! {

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
        row = match row {
            None => None,
            Some(r) => r.put(Field { name: names[i], value: stack[base + i], rank: i }),
        };
        i += 1;
    }
    assert(names@.take(i as int) =~= names@);
    row
}

#[derive(Clone, Copy)]
pub enum Branch {
    Then,
    Else(usize),
}

#[derive(Clone, Copy)]
pub struct Arm {
    pub test: usize,
    pub guard: usize,
    pub scope: usize,
    pub stack: usize,
    pub branch: Branch,
}

pub struct State {
    pub scope: Bindings,
    pub stack: Vec<usize>,
    pub arms: Vec<Arm>,
    pub guard: usize,
    pub code: Vec<Event>,
}

pub struct Frame {
    pub scope: Seq<(usize, usize)>,
    pub stack: Seq<usize>,
    pub arms: Seq<Arm>,
    pub guard: usize,
    pub code: Seq<Event>,
}

impl View for State {
    type V = Frame;
    open spec fn view(&self) -> Frame {
        Frame {
            scope: self.scope@, stack: self.stack@, arms: self.arms@, guard: self.guard,
            code: self.code@,
        }
    }
}

pub open spec fn view(result: Option<State>) -> Option<Frame> {
    match result { None => None, Some(s) => Some(s@) }
}

impl Frame {
    pub open spec fn emit(self, count: int, op: Event) -> Self {
        Self {
            stack: self.stack.take(self.stack.len() - count).push(self.code.len() as usize),
            code: self.code.push(op),
            ..self
        }
    }

    pub open spec fn enter(self, arm: Arm) -> Self {
        let never = self.code.len() as usize;
        let guard = match arm.branch {
            Branch::Then => Event::Join(arm.test, arm.guard, never),
            Branch::Else(_) => Event::Join(arm.test, never, arm.guard),
        };
        Self {
            scope: self.scope.take(arm.scope as int),
            stack: self.stack.drop_last(),
            arms: self.arms.push(arm),
            guard: (never + 1) as usize,
            code: self.code.push(Event::Literal(Literal::Bit(false))).push(guard),
        }
    }

    pub open spec fn step(self, op: HirOp) -> Option<Self> {
        let stack = self.stack;
        let n = stack.len();
        let base = if self.arms.len() == 0 { 0 } else { self.arms.last().stack as int };
        match op {
            HirOp::Use(id) => match resolve(self.scope, id) {
                Some(i) => Some(Self { stack: stack.push(i), ..self }),
                None => None,
            },
            HirOp::Literal(x) => Some(self.emit(0, Event::Literal(x))),
            HirOp::Object(names) if base + names.len() <= n =>
                match fields(names@, stack, n - names.len()) {
                    Some(r) => Some(self.emit(names.len() as int, Event::Allocate(r))),
                    None => None,
                },
            HirOp::Get(name) if n > base => Some(self.emit(1, Event::Project(stack.last(), name))),
            HirOp::Operate(operator) if n > base =>
                Some(self.emit(1, Event::Operate(self.guard, operator, stack.last()))),
            HirOp::Then if n > base => Some(self.enter(Arm {
                test: stack.last(), guard: self.guard, scope: self.scope.len() as usize,
                stack: (n - 1) as usize, branch: Branch::Then,
            })),
            HirOp::Else if self.arms.len() > 0 && n == base + 1 => {
                let arm = self.arms.last();
                if arm.branch is Then && arm.scope <= self.scope.len() {
                    Some(Self { arms: self.arms.drop_last(), ..self }
                        .enter(Arm { branch: Branch::Else(stack.last()), ..arm }))
                } else { None }
            },
            HirOp::Conditional if self.arms.len() > 0 && n == base + 1 => {
                let arm = self.arms.last();
                match arm.branch {
                    Branch::Else(first) if arm.scope <= self.scope.len() => Some(Self {
                        scope: self.scope.take(arm.scope as int),
                        arms: self.arms.drop_last(), guard: arm.guard, ..self
                    }.emit(1, Event::Join(arm.test, first, stack.last()))),
                    _ => None,
                }
            },
            HirOp::Bind(id) if n == base + 1 && resolve(self.scope, id) is None => Some(Self {
                scope: self.scope.push((id, stack.last())), stack: stack.drop_last(), ..self
            }),
            _ => None,
        }
    }

    // The one value left on the stack once every arm is closed.
    pub open spec fn output(self) -> Option<usize> {
        if self.stack.len() == 1 && self.arms.len() == 0 && self.stack[0] < self.code.len() {
            Some(self.stack[0])
        } else { None }
    }
}

impl State {
    pub fn output(&self) -> (out: Option<usize>)
        ensures out == self@.output()
    {
        if self.stack.len() == 1 && self.arms.len() == 0 && self.stack[0] < self.code.len() {
            Some(self.stack[0])
        } else { None }
    }

    fn emit(mut self, count: usize, op: Event) -> (out: State)
        requires count <= self.stack.len()
        ensures out@ == self@.emit(count as int, op)
    {
        self.stack.truncate(self.stack.len() - count);
        self.stack.push(self.code.len());
        self.code.push(op);
        self
    }

    fn enter(mut self, arm: Arm) -> (out: State)
        requires self.stack.len() > 0, arm.scope <= self.scope.len()
        ensures out@ == self@.enter(arm)
    {
        let never = self.code.len();
        self.scope.truncate(arm.scope);
        self.stack.truncate(self.stack.len() - 1);
        self.arms.push(arm);
        self.code.push(Event::Literal(Literal::Bit(false)));
        self.guard = self.code.len();
        self.code.push(match arm.branch {
            Branch::Then => Event::Join(arm.test, arm.guard, never),
            Branch::Else(_) => Event::Join(arm.test, never, arm.guard),
        });
        self
    }

    fn step(mut self, op: &HirOp) -> (out: Option<State>)
        ensures view(out) == self@.step(*op)
    {
        let n = self.stack.len();
        let base = match self.arms.last() { Some(arm) => arm.stack, None => 0 };
        let available = n.saturating_sub(base);
        match op {
            HirOp::Use(id) => match lookup(&self.scope, *id) {
                Some(i) => {
                    self.stack.push(i);
                    Some(self)
                },
                None => None,
            },
            HirOp::Literal(x) => Some(self.emit(0, Event::Literal(*x))),
            HirOp::Object(names) if base <= n && names.len() <= available =>
                match object(names, &self.stack, n - names.len()) {
                    Some(r) => Some(self.emit(names.len(), Event::Allocate(r))),
                    None => None,
                },
            HirOp::Get(name) if n > base => {
                let x = self.stack[n - 1];
                Some(self.emit(1, Event::Project(x, *name)))
            },
            HirOp::Operate(operator) if n > base => {
                let operation = Event::Operate(self.guard, *operator, self.stack[n - 1]);
                Some(self.emit(1, operation))
            },
            HirOp::Then if n > base => {
                let arm = Arm {
                    test: self.stack[n - 1], guard: self.guard, scope: self.scope.len(),
                    stack: n - 1, branch: Branch::Then,
                };
                Some(self.enter(arm))
            },
            HirOp::Else if available == 1 => match self.arms.pop() {
                Some(arm) if matches!(arm.branch, Branch::Then) && arm.scope <= self.scope.len() => {
                    let first = self.stack[n - 1];
                    Some(self.enter(Arm { branch: Branch::Else(first), ..arm }))
                },
                _ => None,
            },
            HirOp::Conditional if available == 1 => match self.arms.pop() {
                Some(arm) if arm.scope <= self.scope.len() => match arm.branch {
                    Branch::Else(first) => {
                        let second = self.stack[n - 1];
                        self.scope.truncate(arm.scope);
                        self.guard = arm.guard;
                        Some(self.emit(1, Event::Join(arm.test, first, second)))
                    },
                    Branch::Then => None,
                },
                _ => None,
            },
            HirOp::Bind(id) if available == 1 && lookup(&self.scope, *id).is_none() => {
                let value = self.stack[n - 1];
                self.stack.truncate(n - 1);
                self.scope.push((*id, value));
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
            scope: Seq::empty(), stack: Seq::empty(), arms: Seq::empty(), guard: 0,
            code: Seq::empty(),
        })
    } else {
        match (parameters(params.drop_last()), params.last().ty.kind()) {
            (Some(s), Some(kind)) if resolve(s.scope, params.last().id) is None => {
                let i = (params.len() - 1) as usize;
                Some(Frame {
                    scope: s.scope.push((params.last().id, i)),
                    code: s.code.push(Event::Argument(i, kind)), ..s
                })
            },
            _ => None,
        }
    }
}

// Control always reaches the start of a function.
pub open spec fn start(params: Seq<Def>) -> Option<Frame> {
    match parameters(params) {
        Some(s) => Some(Frame {
            guard: s.code.len() as usize, code: s.code.push(Event::Literal(Literal::Bit(true))), ..s
        }),
        None => None,
    }
}

fn initial(params: &Vec<Def>) -> (out: Option<State>)
    ensures view(out) == start(params@)
{
    let mut state = State {
        scope: Vec::new(), stack: Vec::new(), arms: Vec::new(), guard: 0, code: Vec::new(),
    };
    let mut i = 0;
    while i < params.len()
        invariant i <= params.len(), parameters(params@.take(i as int)) == Some(state@)
        decreases params.len() - i
    {
        assert(params@.take(i + 1).drop_last() =~= params@.take(i as int));
        let kind = params[i].ty.scalar();
        match kind {
            Some(kind) if lookup(&state.scope, params[i].id).is_none() => {
                state.scope.push((params[i].id, i));
                state.code.push(Event::Argument(i, kind));
            },
            _ => {
                proof { unusable(params@, i + 1); }
                return None;
            },
        }
        i += 1;
    }
    assert(params@.take(i as int) =~= params@);
    state.guard = state.code.len();
    state.code.push(Event::Literal(Literal::Bit(true)));
    Some(state)
}

proof fn unusable(params: Seq<Def>, n: int)
    requires 0 <= n <= params.len(), parameters(params.take(n)) is None
    ensures parameters(params) is None
    decreases params.len() - n
{
    if n < params.len() {
        assert(params.drop_last().take(n) =~= params.take(n));
        unusable(params.drop_last(), n);
    } else {
        assert(params.take(n) =~= params);
    }
}

pub open spec fn run(params: Seq<Def>, body: Seq<HirOp>) -> Option<Frame>
    decreases body.len()
{
    if body.len() == 0 { start(params) }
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
        Some(s) => s.output() is Some && h.params.len() + s.code.len() <= usize::MAX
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
        Some(s) => s.output().is_some() && h.params.len() <= usize::MAX - s.code.len()
            && normalize(&s.code, h.params.len()).is_some(),
        None => false,
    }
}

pub open spec fn behavior(h: Hir, inputs: Inputs, world: World) -> (Seq<Call>, Data)
    recommends supported(h)
{
    let source = interpret(h).unwrap();
    let run = trace::evaluate(source.code, inputs, world);
    (run.calls, run.env[source.output().unwrap() as int])
}

spec fn result_type(h: Hir) -> Shape
    recommends supported(h)
{
    let s = interpret(h).unwrap();
    trace::signature(s.code, h.params.len()).unwrap()[s.output().unwrap() as int]
}

proof fn type_safety(h: Hir, inputs: Inputs, world: World)
    requires supported(h)
    ensures behavior(h, inputs, world).1.shape() == result_type(h)
{
    trace::preservation(interpret(h).unwrap().code, inputs, world, h.params.len());
}

}
