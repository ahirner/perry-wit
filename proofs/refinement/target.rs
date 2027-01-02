use crate::data::{Def, Linkage, Literal, Mir, MirOp, Slot, Sort};
use crate::env::*;
use crate::layout;
use crate::trace::{self, Call, Event, Inputs, World};
use crate::records::{Data, Row};
use crate::structure::Value;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub enum Pc {
    Running,
    Arm(usize),
    Join(usize, usize, usize, usize),
    Returned(usize),
}

#[derive(Clone, Copy)]
pub enum Path {
    Then(usize),
    Else(usize, usize),
    Return(usize),
}

#[derive(Clone, Copy)]
pub struct Fork {
    pub test: usize,
    pub guard: usize,
    pub depth: usize,
    pub path: Path,
}

pub struct State {
    pub pc: Pc,
    pub guard: usize,
    pub forks: Vec<Fork>,
    pub blocks: Vec<usize>,
    pub defined: Vec<usize>,
    pub live: Bindings,
    pub types: Vec<Sort>,
    pub code: Vec<Event>,
}

pub struct Frame {
    pub pc: Pc,
    pub guard: usize,
    pub forks: Seq<Fork>,
    pub blocks: Seq<usize>,
    pub defined: Seq<usize>,
    pub live: Seq<(usize, usize)>,
    pub types: Seq<Sort>,
    pub code: Seq<Event>,
}

impl View for State {
    type V = Frame;
    open spec fn view(&self) -> Frame {
        Frame {
            pc: self.pc, guard: self.guard, forks: self.forks@, blocks: self.blocks@,
            defined: self.defined@, live: self.live@, types: self.types@, code: self.code@,
        }
    }
}

pub open spec fn view(result: Option<State>) -> Option<Frame> {
    match result { None => None, Some(s) => Some(s@) }
}

impl Frame {
    pub open spec fn has(self, index: usize, ty: Sort) -> bool {
        index < self.types.len() && self.types[index as int] == ty
    }

    // Enter the next arm of a fork.
    pub open spec fn reach(self, fork: Fork) -> Self {
        let never = self.code.len() as usize;
        let arm = match fork.path {
            Path::Then(_) => Event::Join(fork.test, fork.guard, never),
            _ => Event::Join(fork.test, never, fork.guard),
        };
        Self {
            forks: self.forks.push(fork),
            guard: (never + 1) as usize,
            types: self.types.push(Sort::Bit).push(Sort::Bit),
            code: self.code.push(Event::Literal(Literal::Bit(false))).push(arm),
            ..self
        }
    }

    pub open spec fn define(self, def: Def, op: Event) -> Option<Self> {
        if self.defined.contains(def.id) || def.ty is Unsupported { None }
        else {
            Some(Self {
                defined: self.defined.push(def.id),
                live: self.live.push((def.id, self.code.len() as usize)),
                types: self.types.push(def.ty),
                code: self.code.push(op),
                ..self
            })
        }
    }

    pub open spec fn enter(self, label: usize, args: Seq<Def>) -> Option<Self> {
        let start = Self { pc: Pc::Running, blocks: self.blocks.push(label), ..self };
        if self.blocks.contains(label) { None }
        else {
            match self.pc {
                Pc::Arm(dst) if label == dst && args.len() == 0 => Some(start),
                Pc::Join(dst, c, a, b) if label == dst && args.len() == 1
                    && self.has(a, args[0].ty) && self.has(b, args[0].ty) =>
                        start.define(args[0], Event::Join(c, a, b)),
                _ => None,
            }
        }
    }

    pub open spec fn fork(self, id: usize, left: usize, right: usize) -> Option<Self> {
        match resolve(self.live, id) {
            Some(test) if self.has(test, Sort::Bit) => Some(Self { pc: Pc::Arm(left), ..self }.reach(
                Fork { test, guard: self.guard, depth: self.live.len() as usize, path: Path::Then(right) },
            )),
            _ => None,
        }
    }

    pub open spec fn transfer(self, dst: usize, id: usize) -> Option<Self> {
        if self.forks.len() == 0 { None }
        else {
            let fork = self.forks.last();
            let base = Self {
                live: self.live.take(fork.depth as int),
                forks: self.forks.drop_last(),
                ..self
            };
            match resolve(self.live, id) {
                Some(value) if fork.depth <= self.live.len() => match fork.path {
                    Path::Then(right) => Some(Self { pc: Pc::Arm(right), ..base }
                        .reach(Fork { path: Path::Else(dst, value), ..fork })),
                    Path::Else(join, first) if join == dst => Some(Self {
                        pc: Pc::Join(join, fork.test, first, value), guard: fork.guard, ..base
                    }),
                    _ => None,
                },
                _ => None,
            }
        }
    }
}

impl State {
    fn has(&self, index: usize, ty: Sort) -> (b: bool)
        ensures b == self@.has(index, ty)
    {
        index < self.types.len() && self.types[index].same(ty)
    }

    fn reach(&mut self, fork: Fork)
        ensures final(self)@ == old(self)@.reach(fork)
    {
        let never = self.code.len();
        self.types.push(Sort::Bit);
        self.types.push(Sort::Bit);
        self.code.push(Event::Literal(Literal::Bit(false)));
        self.guard = self.code.len();
        self.code.push(match fork.path {
            Path::Then(_) => Event::Join(fork.test, fork.guard, never),
            _ => Event::Join(fork.test, never, fork.guard),
        });
        self.forks.push(fork);
    }

    fn define(mut self, def: Def, op: Event) -> (out: Option<State>)
        ensures view(out) == self@.define(def, op)
    {
        if self.defined.contains(&def.id) || matches!(def.ty, Sort::Unsupported) {
            return None;
        }
        self.defined.push(def.id);
        self.live.push((def.id, self.code.len()));
        self.types.push(def.ty);
        self.code.push(op);
        Some(self)
    }

    fn enter(mut self, label: usize, args: &Vec<Def>) -> (out: Option<State>)
        ensures view(out) == self@.enter(label, args@)
    {
        if self.blocks.contains(&label) { return None; }
        self.blocks.push(label);
        let pc = self.pc;
        self.pc = Pc::Running;
        match pc {
            Pc::Arm(dst) if label == dst && args.len() == 0 => Some(self),
            Pc::Join(dst, c, a, b) if label == dst && args.len() == 1
                && self.has(a, args[0].ty) && self.has(b, args[0].ty) =>
                    self.define(args[0], Event::Join(c, a, b)),
            _ => None,
        }
    }

    fn fork(mut self, id: usize, left: usize, right: usize) -> (out: Option<State>)
        ensures view(out) == self@.fork(id, left, right)
    {
        match lookup(&self.live, id) {
            Some(test) if self.has(test, Sort::Bit) => {
                self.pc = Pc::Arm(left);
                let (guard, depth) = (self.guard, self.live.len());
                self.reach(Fork { test, guard, depth, path: Path::Then(right) });
                Some(self)
            },
            _ => None,
        }
    }

    // Discard branch-local definitions after reading the outgoing argument.
    // The global definition set still prevents rebinding an SSA identity.
    fn transfer(mut self, dst: usize, id: usize) -> (out: Option<State>)
        ensures view(out) == self@.transfer(dst, id)
    {
        let Some(fork) = self.forks.pop() else { return None; };
        let Some(value) = lookup(&self.live, id) else { return None; };
        if fork.depth > self.live.len() { return None; }
        self.live.truncate(fork.depth);
        self.pc = match fork.path {
            Path::Then(right) => {
                self.reach(Fork { path: Path::Else(dst, value), ..fork });
                Pc::Arm(right)
            },
            Path::Else(join, first) if join == dst => {
                self.guard = fork.guard;
                Pc::Join(join, fork.test, first, value)
            },
            _ => return None,
        };
        Some(self)
    }
}

impl Frame {
    pub open spec fn finish(self, value: usize, ty: Sort) -> Option<Self>
        decreases self.forks.len()
    {
        if self.forks.len() == 0 { Some(Self { pc: Pc::Returned(value), ..self }) }
        else {
            let fork = self.forks.last();
            if fork.depth > self.live.len() { None }
            else {
                let base = Self {
                    live: self.live.take(fork.depth as int),
                    forks: self.forks.drop_last(),
                    ..self
                };
                match fork.path {
                    Path::Then(other) => Some(Self { pc: Pc::Arm(other), ..base }
                        .reach(Fork { path: Path::Return(value), ..fork })),
                    Path::Return(first) => Self {
                        guard: fork.guard,
                        types: self.types.push(ty),
                        code: self.code.push(Event::Join(fork.test, first, value)),
                        ..base
                    }.finish(self.code.len() as usize, ty),
                    Path::Else(_, _) => None,
                }
            }
        }
    }

    pub open spec fn project(self, layouts: Seq<Vec<Slot>>, id: usize, name: usize, ty: Sort)
        -> Option<usize>
    {
        match resolve(self.live, id) {
            Some(i) if i < self.types.len() => match self.types[i as int] {
                Sort::Record(r) if r < layouts.len()
                    && layout::member(layouts[r as int]@, name) == Some(ty) => Some(i),
                _ => None,
            },
            _ => None,
        }
    }

    pub open spec fn step(self, m: Mir, op: MirOp) -> Option<Self> {
        match op {
            MirOp::Block(label, args) => self.enter(label, args@),
            _ if !(self.pc is Running) => None,
            MirOp::Constant(d, x) if d.ty.kind() == Some(trace::literal_kind(x)) =>
                self.define(d, Event::Literal(x)),
            MirOp::Alloc(d, args, order) => match d.ty {
                Sort::Record(r) if r < m.layouts.len() => {
                    let fields = m.layouts@[r as int]@;
                    match layout::slots(self.live, self.types, fields, args@, order@, 0) {
                        Some(row) => self.define(d, Event::Allocate(row)),
                        None => None,
                    }
                },
                _ => None,
            },
            MirOp::Open(d) if d.ty == Sort::Opaque => self.define(d, Event::Allocate(Row::End)),
            MirOp::View(d, id) if d.ty == Sort::Opaque => match resolve(self.live, id) {
                Some(i) => self.define(d, Event::View(i)),
                None => None,
            },
            MirOp::Operate(d, operator, id) => match resolve(self.live, id) {
                Some(i) => self.define(d, Event::Operate(self.guard, operator, i)),
                None => None,
            },
            MirOp::FieldGet(d, id, name) =>
                match self.project(m.layouts@, id, name, d.ty) {
                    Some(i) => self.define(d, Event::Project(i, name)),
                    None => None,
                },
            MirOp::CondBr(id, left, right) => self.fork(id, left, right),
            MirOp::Br(dst, id) => self.transfer(dst, id),
            MirOp::Return(id) => match resolve(self.live, id) {
                Some(i) if self.has(i, m.output) => self.finish(i, m.output),
                _ => None,
            },
            _ => None,
        }
    }
}

impl State {
    // Two terminal arms select a result without an explicit join block.
    fn finish(mut self, value: usize, ty: Sort) -> (out: Option<State>)
        ensures view(out) == self@.finish(value, ty)
        decreases self.forks.len()
    {
        let Some(fork) = self.forks.pop() else {
            self.pc = Pc::Returned(value);
            return Some(self);
        };
        if fork.depth > self.live.len() { return None; }
        self.live.truncate(fork.depth);
        match fork.path {
            Path::Then(other) => {
                self.reach(Fork { path: Path::Return(value), ..fork });
                self.pc = Pc::Arm(other);
                Some(self)
            },
            Path::Return(first) => {
                let result = self.code.len();
                self.guard = fork.guard;
                self.types.push(ty);
                self.code.push(Event::Join(fork.test, first, value));
                self.finish(result, ty)
            },
            Path::Else(_, _) => None,
        }
    }

    fn project(&self, layouts: &Vec<Vec<Slot>>, id: usize, name: usize, ty: Sort)
        -> (out: Option<usize>)
        ensures out == self@.project(layouts@, id, name, ty)
    {
        match lookup(&self.live, id) {
            Some(i) if i < self.types.len() => match self.types[i] {
                Sort::Record(r) if r < layouts.len()
                    && layout::declared(&layouts[r], name, ty) => Some(i),
                _ => None,
            },
            _ => None,
        }
    }

    fn step(self, m: &Mir, op: &MirOp) -> (out: Option<State>)
        ensures view(out) == self@.step(*m, *op)
    {
        match op {
            MirOp::Block(label, args) => self.enter(*label, args),
            _ if !matches!(self.pc, Pc::Running) => None,
            MirOp::Constant(d, x) if matches!(
                (d.ty, x), (Sort::Bit, Literal::Bit(_)) | (Sort::Opaque, Literal::Number(_) | Literal::Named(_))
            ) => self.define(*d, Event::Literal(*x)),
            MirOp::Alloc(d, args, order) => match d.ty {
                Sort::Record(r) if r < m.layouts.len() => {
                    let fields = &m.layouts[r];
                    match layout::allocate(&self.live, &self.types, fields, args, order) {
                        Some(row) => self.define(*d, Event::Allocate(row)),
                        None => None,
                    }
                },
                _ => None,
            },
            MirOp::Open(d) if matches!(d.ty, Sort::Opaque) => self.define(*d, Event::Allocate(Row::End)),
            MirOp::View(d, id) if matches!(d.ty, Sort::Opaque) => match lookup(&self.live, *id) {
                Some(i) => self.define(*d, Event::View(i)),
                None => None,
            },
            MirOp::Operate(d, operator, id) => match lookup(&self.live, *id) {
                Some(i) => {
                    let operation = Event::Operate(self.guard, *operator, i);
                    self.define(*d, operation)
                },
                None => None,
            },
            MirOp::FieldGet(d, id, name) =>
                match self.project(&m.layouts, *id, *name, d.ty) {
                    Some(i) => self.define(*d, Event::Project(i, *name)),
                    None => None,
                },
            MirOp::CondBr(id, left, right) => self.fork(*id, *left, *right),
            MirOp::Br(dst, id) => self.transfer(*dst, *id),
            MirOp::Return(id) => match lookup(&self.live, *id) {
                Some(i) if self.has(i, m.output) => self.finish(i, m.output),
                _ => None,
            },
            _ => None,
        }
    }
}

pub open spec fn positional(parameters: Seq<usize>, arity: nat) -> bool {
    parameters.len() == arity && forall|i: int| 0 <= i < arity ==> #[trigger] parameters[i] == i
}

fn in_order(parameters: &Vec<usize>, arity: usize) -> (ok: bool)
    ensures ok == positional(parameters@, arity as nat)
{
    if parameters.len() != arity { return false; }
    for i in 0..arity
        invariant
            parameters.len() == arity,
            forall|k: int| 0 <= k < i ==> #[trigger] parameters@[k] == k,
    {
        if parameters[i] != i { return false; }
    }
    true
}

// Each argument holds a source parameter, which for an export is the one at its position.
pub open spec fn bound(m: Mir, arity: nat) -> bool {
    &&& m.inputs.len() == m.args.len() && m.parameters.len() == m.args.len()
    &&& m.linkage is Export ==> positional(m.parameters@, arity)
}

// The source gives a value its kind and the target only chooses how to store it.
pub open spec fn input(m: Mir, params: Seq<Def>, i: int) -> Option<Event> {
    let k = m.parameters@[i];
    if k < params.len() && m.inputs@[i] == m.args@[i].ty {
        match params[k as int].ty.kind() { Some(kind) => Some(Event::Argument(k, kind)), None => None }
    } else { None }
}

pub open spec fn entry(m: Mir, params: Seq<Def>, n: int) -> Option<Frame>
    decreases n
{
    if !bound(m, params.len()) { None }
    else if n <= 0 {
        Some(Frame {
            pc: Pc::Running, guard: 0, forks: Seq::empty(), blocks: Seq::empty().push(m.entry), defined: Seq::empty(),
            live: Seq::empty(), types: Seq::empty(), code: Seq::empty(),
        })
    } else {
        match (entry(m, params, n - 1), input(m, params, n - 1)) {
            (Some(s), Some(argument)) => s.define(m.args@[n - 1], argument),
            _ => None,
        }
    }
}

pub open spec fn start(m: Mir, params: Seq<Def>) -> Option<Frame> {
    match entry(m, params, m.args.len() as int) {
        Some(s) => Some(Frame {
            guard: s.code.len() as usize, types: s.types.push(Sort::Bit),
            code: s.code.push(Event::Literal(Literal::Bit(true))), ..s
        }),
        None => None,
    }
}

fn initial(m: &Mir, params: &Vec<Def>) -> (out: Option<State>)
    ensures view(out) == start(*m, params@)
{
    if m.inputs.len() != m.args.len() || m.parameters.len() != m.args.len()
        || matches!(m.linkage, Linkage::Export) && !in_order(&m.parameters, params.len()) {
        return None;
    }
    let mut blocks = Vec::new();
    blocks.push(m.entry);
    let mut state = Some(State {
        pc: Pc::Running, guard: 0, forks: Vec::new(), blocks, defined: Vec::new(),
        live: Vec::new(), types: Vec::new(), code: Vec::new(),
    });
    let mut i = 0;
    while i < m.args.len()
        invariant
            i <= m.args.len(), bound(*m, params@.len()),
            view(state) == entry(*m, params@, i as int),
        decreases m.args.len() - i
    {
        let k = m.parameters[i];
        state = match state {
            Some(s) if k < params.len() && m.inputs[i].same(m.args[i].ty) => match params[k].ty.scalar() {
                Some(kind) => s.define(m.args[i], Event::Argument(k, kind)),
                None => None,
            },
            _ => None,
        };
        i += 1;
    }
    let Some(mut s) = state else { return None; };
    s.guard = s.code.len();
    s.types.push(Sort::Bit);
    s.code.push(Event::Literal(Literal::Bit(true)));
    Some(s)
}

pub open spec fn run(m: Mir, params: Seq<Def>, n: int) -> Option<Frame>
    decreases n
{
    if n <= 0 { start(m, params) }
    else {
        match run(m, params, n - 1) {
            Some(s) => s.step(m, m.body@[n - 1]),
            None => None,
        }
    }
}

pub open spec fn interpret(m: Mir, params: Seq<Def>) -> Option<Frame> {
    run(m, params, m.body.len() as int)
}

pub fn interpret_mir(m: &Mir, params: &Vec<Def>) -> (out: Option<State>)
    ensures view(out) == interpret(*m, params@)
{
    let mut state = initial(m, params);
    let mut i = 0;
    while i < m.body.len()
        invariant i <= m.body.len(), view(state) == run(*m, params@, i as int)
        decreases m.body.len() - i
    {
        state = match state {
            Some(s) => s.step(m, &m.body[i]),
            None => None,
        };
        i += 1;
    }
    state
}

pub open spec fn well_formed(m: Mir, params: Seq<Def>) -> bool {
    match interpret(m, params) {
        Some(s) => match s.pc {
            Pc::Returned(i) => i < s.code.len() && params.len() + s.code.len() <= usize::MAX
                && trace::signature(s.code, params.len() as usize) is Some,
            _ => false,
        },
        None => false,
    }
}

pub open spec fn behavior(m: Mir, params: Seq<Def>, inputs: Inputs, world: World) -> (Seq<Call>, Data)
    recommends well_formed(m, params)
{
    let target = interpret(m, params).unwrap();
    let run = trace::evaluate(target.code, inputs, world);
    match target.pc {
        Pc::Returned(i) => (run.calls, run.env[i as int]),
        _ => (run.calls, Value::End),
    }
}

}
