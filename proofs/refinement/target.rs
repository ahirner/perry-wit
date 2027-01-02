use crate::data::{Def, Mir, MirOp, Slot, Sort};
use crate::env::*;
use crate::layout;
use crate::trace::{self, Event};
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
    pub depth: usize,
    pub path: Path,
}

pub struct State {
    pub pc: Pc,
    pub forks: Vec<Fork>,
    pub blocks: Vec<usize>,
    pub defined: Vec<usize>,
    pub live: Bindings,
    pub types: Vec<Sort>,
    pub code: Vec<Event>,
}

pub struct Frame {
    pub pc: Pc,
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
            pc: self.pc, forks: self.forks@, blocks: self.blocks@,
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
            Some(test) if self.has(test, Sort::Bit) => Some(Self {
                pc: Pc::Arm(left),
                forks: self.forks.push(Fork {
                    test, depth: self.live.len() as usize, path: Path::Then(right),
                }),
                ..self
            }),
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
                    Path::Then(right) => Some(Self {
                        pc: Pc::Arm(right),
                        forks: base.forks.push(Fork { path: Path::Else(dst, value), ..fork }),
                        ..base
                    }),
                    Path::Else(join, first) if join == dst => Some(Self {
                        pc: Pc::Join(join, fork.test, first, value), ..base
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
                self.forks.push(Fork { test, depth: self.live.len(), path: Path::Then(right) });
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
                self.forks.push(Fork { path: Path::Else(dst, value), ..fork });
                Pc::Arm(right)
            },
            Path::Else(join, first) if join == dst => Pc::Join(join, fork.test, first, value),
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
                    Path::Then(other) => Some(Self {
                        pc: Pc::Arm(other),
                        forks: base.forks.push(Fork { path: Path::Return(value), ..fork }),
                        ..base
                    }),
                    Path::Return(first) => Self {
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
            MirOp::Constant(d, b) if d.ty == Sort::Bit => self.define(d, Event::Literal(b)),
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
            MirOp::Open(d) if d.ty == Sort::Open => self.define(d, Event::Allocate(Row::End)),
            MirOp::Box(d, id) if d.ty == Sort::Open => match resolve(self.live, id) {
                Some(i) if i < self.types.len() && self.types[i as int] is Record =>
                    self.define(d, Event::View(i)),
                _ => None,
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
                self.forks.push(Fork { path: Path::Return(value), ..fork });
                self.pc = Pc::Arm(other);
                Some(self)
            },
            Path::Return(first) => {
                let result = self.code.len();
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
            MirOp::Constant(d, b) if matches!(d.ty, Sort::Bit) => self.define(*d, Event::Literal(*b)),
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
            MirOp::Open(d) if matches!(d.ty, Sort::Open) => self.define(*d, Event::Allocate(Row::End)),
            MirOp::Box(d, id) if matches!(d.ty, Sort::Open) => match lookup(&self.live, *id) {
                Some(i) if i < self.types.len() && matches!(self.types[i], Sort::Record(_)) =>
                    self.define(*d, Event::View(i)),
                _ => None,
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

pub open spec fn entry(m: Mir, n: int) -> Option<Frame>
    decreases n
{
    if m.inputs.len() != m.args.len() { None }
    else if n <= 0 {
        Some(Frame {
            pc: Pc::Running, forks: Seq::empty(), blocks: Seq::empty().push(m.entry), defined: Seq::empty(),
            live: Seq::empty(), types: Seq::empty(), code: Seq::empty(),
        })
    } else {
        match entry(m, n - 1) {
            Some(s) if m.inputs@[n - 1] == Sort::Bit && m.args@[n - 1].ty == Sort::Bit =>
                s.define(m.args@[n - 1], Event::Argument((n - 1) as usize)),
            _ => None,
        }
    }
}

fn initial(m: &Mir) -> (out: Option<State>)
    ensures view(out) == entry(*m, m.args.len() as int)
{
    if m.inputs.len() != m.args.len() { return None; }
    let mut blocks = Vec::new();
    blocks.push(m.entry);
    let mut state = Some(State {
        pc: Pc::Running, forks: Vec::new(), blocks, defined: Vec::new(),
        live: Vec::new(), types: Vec::new(), code: Vec::new(),
    });
    let mut i = 0;
    while i < m.args.len()
        invariant
            i <= m.args.len() == m.inputs.len(),
            view(state) == entry(*m, i as int),
        decreases m.args.len() - i
    {
        state = match state {
            Some(s) if matches!(m.inputs[i], Sort::Bit) && matches!(m.args[i].ty, Sort::Bit) =>
                s.define(m.args[i], Event::Argument(i)),
            _ => None,
        };
        i += 1;
    }
    state
}

pub open spec fn run(m: Mir, n: int) -> Option<Frame>
    decreases n
{
    if n <= 0 { entry(m, m.args.len() as int) }
    else {
        match run(m, n - 1) {
            Some(s) => s.step(m, m.body@[n - 1]),
            None => None,
        }
    }
}

pub open spec fn interpret(m: Mir) -> Option<Frame> {
    run(m, m.body.len() as int)
}

pub fn interpret_mir(m: &Mir) -> (out: Option<State>)
    ensures view(out) == interpret(*m)
{
    let mut state = initial(m);
    let mut i = 0;
    while i < m.body.len()
        invariant i <= m.body.len(), view(state) == run(*m, i as int)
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

pub open spec fn well_formed(m: Mir) -> bool {
    match interpret(m) {
        Some(s) => match s.pc {
            Pc::Returned(i) => i < s.code.len() && trace::signature(s.code, m.inputs.len()) is Some,
            _ => false,
        },
        None => false,
    }
}

pub open spec fn result(m: Mir, input: Seq<bool>) -> Data
    recommends well_formed(m), input.len() == m.inputs.len()
{
    let target = interpret(m).unwrap();
    match target.pc {
        Pc::Returned(i) => trace::evaluate(target.code, input)[i as int],
        _ => Value::End,
    }
}

}
