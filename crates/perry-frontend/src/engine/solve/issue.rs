use super::transfer::Emission;
use super::{
    Idx,
    agenda::{Actual, Invocation},
    body::{Branch, Effect, Summary},
    root::{FramePlan, MemberInstruction},
};

use super::arithmetic::Expression;
use crate::engine::relation::{InstanceId, OriginId, Place, Register};
use crate::engine::types::{FuncIdentity, TyKind};
use perry_hir::ir::{BinaryOp, CompareOp, UnaryOp, UpdateOp};
use perry_mir::BinaryKind;
use perry_mir::capture::{self, Capture, Edge};
use perry_mir::movement::{Layouts, Movement, Use, Write};
use pliron::r#type::TypeHandle;

#[derive(Clone, Copy)]
pub(super) enum Entry<'a> {
    Initializer,
    Command,
    Adapter(&'a Summary, Option<TypeHandle>),
    Guest(&'a Summary, TypeHandle),
}

pub(super) enum Start {
    Sync,
    Task,
    AfterInitialization,
}

impl Entry<'_> {
    pub(super) fn signature(
        self,
        code: &[Summary],
        exported: bool,
        unit: TypeHandle,
    ) -> (Start, Option<TypeHandle>) {
        use Start::*;
        let pending = exported && code[0].asynchronous;
        let result = match self {
            Entry::Initializer => {
                return if pending {
                    (Task, Some(unit))
                } else {
                    (Sync, None)
                };
            }
            Entry::Guest(body, t) => return (if body.asynchronous { Task } else { Sync }, Some(t)),
            Entry::Adapter(body, t) if !body.asynchronous => return (Sync, t),
            Entry::Adapter(_, t) => t.unwrap_or(unit),
            Entry::Command => unit,
        };
        (
            if pending { AfterInitialization } else { Task },
            Some(result),
        )
    }
}

pub(super) struct Assignment {
    pub(super) place: Place,
    pub(super) movement: Movement,
    pub(super) mode: Use,
}

impl Assignment {
    pub(super) fn deliver<W: Write>(
        &self,
        mut w: W,
        v: W::Value,
        types: &perry_mir::RegisterTypes,
    ) -> Option<(Place, W::Value)> {
        if matches!(self.place, Place::Outside) {
            return None;
        }
        Some((
            self.place,
            self.movement.transfer(&mut w, v, types, self.mode).ok()?,
        ))
    }
}

use std::marker::Sized as Observation;

pub(super) trait Continuation {
    type Value: Observation + Copy;
    type Exit: Observation;

    fn storage(&self, v: Self::Value) -> TypeHandle;
    fn stop(self, v: Self::Value) -> Self::Exit;
}

pub(super) enum Progress<W: Continuation> {
    Continue(W, W::Value),
    End(W::Exit),
}

pub(super) fn resume<W: Continuation>(block: W, x: W::Value, never: TypeHandle) -> Progress<W> {
    if block.storage(x) == never {
        Progress::End(block.stop(x))
    } else {
        Progress::Continue(block, x)
    }
}

pub(super) fn traverse<W: Continuation, E, F: FnOnce(W, W::Value) -> Result<(W, W::Value), E>>(
    block: W,
    source: W::Value,
    never: TypeHandle,
    next: F,
) -> Result<Progress<W>, E> {
    let (block, source) = match resume(block, source, never) {
        Progress::Continue(b, v) => (b, v),
        Progress::End(exit) => return Ok(Progress::End(exit)),
    };
    let (body, element) = next(block, source)?;
    Ok(resume(body, element, never))
}

pub(super) trait FunctionReader {
    type Value: Observation;
    fn read(&mut self, source: Register, optional: bool) -> Self::Value;
    fn require(self, value: Self::Value) -> Self::Value;
}

pub(super) struct Callable {
    source: Register,
    optional: bool,
}

impl Callable {
    pub(super) fn load<W: FunctionReader>(self, mut writer: W) -> W::Value {
        let value = writer.read(self.source, self.optional);
        writer.require(value)
    }
}

pub(super) trait CallWriter {
    type Value: Observation;
    type Context: Layouts;
    fn call(self, ctx: &mut Self::Context, target: InstanceId, ty: TypeHandle) -> Self::Value;
    fn start(self, ctx: &mut Self::Context, target: InstanceId, ty: TypeHandle) -> Self::Value;
}

pub(super) struct Applied<'a> {
    pub(super) call: Invocation<'a>,
    pub(super) caller: &'a FramePlan,
    pub(super) callee: &'a FramePlan,
    pub(super) types: &'a super::TypeTable,
}

pub(super) enum Argument {
    Omitted(Register, TypeHandle),
    Value(Register, Assignment),
    Spread(Register, usize, Assignment),
}

impl Applied<'_> {
    pub(super) fn argument(&self, i: usize) -> Argument {
        let (formal, actual) = self.call.argument(i);
        let location = &self.callee.registers[formal as usize];
        let target = location.site.storage;
        let place = Place::Local(formal);
        match actual {
            Actual::Omitted => Argument::Omitted(formal, target),
            Actual::Spread(..)
                if matches!(location.addressing, super::root::Addressing::Undefined) =>
            {
                Argument::Omitted(formal, target)
            }
            Actual::Spread(r, j) => Argument::Spread(
                r,
                j,
                Assignment {
                    place,
                    movement: Movement {
                        source: self.types.registers().dynamic,
                        target,
                    },
                    mode: Use::Read { direct: true },
                },
            ),
            Actual::Value(r) => Argument::Value(
                r,
                Assignment {
                    place,
                    movement: Movement {
                        source: self.caller.registers[r as usize].site.storage,
                        target,
                    },
                    mode: Use::Store,
                },
            ),
        }
    }

    pub(super) fn rest(&self) -> Option<super::root::Traversal<'_>> {
        use super::root::{Iterand, Traversal};
        let list = self.call.site.spread?;
        self.call.body.rest?;
        let n = self.call.body.arity;
        let prefix = self.call.prefix();
        Some(Traversal::new(
            Iterand::Arguments(self.call.caller.local(list)),
            self.callee.owner.local(n),
            perry_mir::site::Extent::Snapshot,
            (n as usize).saturating_sub(prefix),
        ))
    }

    pub(super) fn receive<W: CallWriter>(
        &self,
        writer: W,
        ctx: &mut W::Context,
    ) -> (W::Value, Option<Assignment>) {
        let target = self.callee.owner;
        let ty = self.callee.result.storage;
        let pending = self.call.returns_promise();
        let types = self.types.registers();
        let reply = if pending || ty != types.never {
            let r = self.call.site.result;
            let movement = Movement {
                source: if pending { ctx.promise(ty) } else { ty },
                target: self.caller.registers[r as usize].site.storage,
            };
            Some(Assignment {
                place: Place::Local(r),
                movement,
                mode: Use::Store,
            })
        } else {
            None
        };
        let result = if pending {
            writer.start(ctx, target, ty)
        } else {
            writer.call(ctx, target, ty)
        };
        (result, reply)
    }
}

pub(super) type Instruction<'a> =
    Effect<MemberInstruction, Applied<'a>, Assignment, Calculation, TyKind, Callable>;

#[derive(Clone, Copy)]
pub(super) enum Domain {
    Number,
    Int32,
    BigInt,
    String,
    Direct,
    Dynamic,
}

use std::marker::Sized as Trace;

pub(super) enum Action<V> {
    Operand(Domain, V),
    Numeric(V),
    Unit(Domain),
    Native(BinaryKind, V, V),
    Change(bool, V),
}

pub(super) trait ArithmeticWriter: Trace {
    type Value: Copy;
    fn write(&mut self, op: Action<Self::Value>) -> Self::Value;
}

pub(super) fn advance<W: ArithmeticWriter>(
    w: &mut W,
    op: UpdateOp,
    d: Domain,
    x: W::Value,
) -> (W::Value, W::Value) {
    if let Domain::Dynamic = d {
        let before = w.write(Action::Numeric(x));
        let next = w.write(Action::Change(matches!(op, UpdateOp::Increment), before));
        return (before, next);
    }
    let before = w.write(Action::Operand(d, x));
    let one = w.write(Action::Unit(d));
    let kind = match op {
        UpdateOp::Increment => BinaryKind::Add,
        UpdateOp::Decrement => BinaryKind::Sub,
    };
    (before, w.write(Action::Native(kind, before, one)))
}

pub(super) struct Calculation {
    pub(super) expression: Expression,
    pub(super) domain: Domain,
    pub(super) result: TypeHandle,
}

impl FramePlan {
    fn calculation(&self, t: &perry_mir::RegisterTypes, e: Expression, r: Register) -> Calculation {
        use Domain::*;
        use Expression::*;
        let result = self.registers[r as usize].site.storage;
        let domain = match e {
            Compare(op, x, y) => {
                let a = self.registers[x as usize].site.storage;
                let b = self.registers[y as usize].site.storage;
                let equality = matches!(
                    op,
                    CompareOp::Eq | CompareOp::Ne | CompareOp::LooseEq | CompareOp::LooseNe
                );
                if a == b
                    && a != t.dynamic
                    && (equality
                        || a == t.string
                        || a == t.integer
                        || a == t.number
                        || a == t.bigint)
                {
                    Direct
                } else if (a == t.integer || a == t.number) && (b == t.integer || b == t.number) {
                    Number
                } else {
                    Dynamic
                }
            }
            Magnitude(_) => BigInt,
            Constant(_) | Counter(..) | FunctionCase(..) | Property(_) | Service(..)
            | Realm(..) | Registry | Narrow(..) | Inspect(_) | Print(..) | Run(..) => Direct,
            Imul(..) => Int32,
            DateNow | Position | Math(..) | Binary(BinaryOp::UShr, ..) | Unary(UnaryOp::Pos, _) => {
                Number
            }
            Unary(UnaryOp::Not, _) => Direct,
            _ if result == t.bigint => BigInt,
            _ if result == t.dynamic => Dynamic,
            Binary(BinaryOp::Add, ..) if result == t.string => String,
            Unary(UnaryOp::BitNot, _)
            | Binary(
                BinaryOp::BitAnd
                | BinaryOp::BitOr
                | BinaryOp::BitXor
                | BinaryOp::Shl
                | BinaryOp::Shr,
                ..,
            ) => Int32,
            _ => Number,
        };
        Calculation {
            expression: e,
            domain,
            result,
        }
    }
}

impl Branch {
    pub(super) fn carry(self, c: Capture, escaped: bool) -> Option<capture::Instruction<()>> {
        let action = capture::Access::Cross(match self {
            Self::Loop(Some(k)) => Edge::First(k),
            Self::Advance(Some(k)) => Edge::Back(k),
            _ => return None,
        });
        let inst = c.command(action, escaped);
        match inst.op {
            capture::Operation::Carry(_) => Some(inst),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Captured {
    pub(super) owner: InstanceId,
    pub(super) slot: Register,
    pub(super) storage: TypeHandle,
    pub(super) installation: capture::Installation,
}

pub(super) struct Instructions<'a> {
    dispatch: Emission<'a>,
    plan: &'a FramePlan,
    pc: usize,
}

impl<'a> Instructions<'a> {
    pub(super) fn new(dispatch: Emission<'a>, owner: InstanceId) -> Self {
        let plan = dispatch.frames.body(owner);
        Self {
            dispatch,
            plan,
            pc: 0,
        }
    }

    fn summary(&self) -> &'a Summary {
        &self.dispatch.code[self.plan.template.index()]
    }

    pub(super) fn inputs(&mut self) -> &'a [Effect] {
        if self.pc != 0 {
            return &[];
        }
        let source = self.summary();
        let n = source.entry.min(source.effects.len());
        self.pc = n;
        source.effects.split_at(n).0
    }

    pub(super) fn environment(&self) -> Option<(OriginId, super::TemplateId, Self)> {
        if self.summary().environment.is_empty() {
            return None;
        }
        let frames = self.dispatch.frames;
        let (owner, pc) = self.plan.receiver?.0;
        let actor = *frames.groups.get(owner as usize)?.as_slice().first()?;
        let i = *frames.positions.get(actor.index())?;
        let plan = frames.plans.get(i)?;
        let parent = Self::new(self.dispatch, plan.owner);
        let Effect::Allocate(_, ty) = *parent.summary().effects.get(pc as usize)? else {
            return None;
        };
        let TyKind::Func(FuncIdentity::Capturing(t)) = self.dispatch.types.kind(ty) else {
            return None;
        };
        if t.0 != self.plan.template.0 {
            return None;
        }
        Some((OriginId((plan.owner.0, pc)), t, parent))
    }

    pub(super) fn captured(&self, r: Register) -> Option<Captured> {
        let owner = self.plan.owner;
        let storage = self.plan.registers.get(r as usize)?.site.storage;
        let environment = &self.summary().environment;
        for i in 0..environment.len() {
            let binding = environment[i];
            if binding.inner == r {
                let (_origin, template, parent) = self.environment()?;
                if parent.plan.template.0 >= template.0 {
                    return None;
                }
                return parent.captured(binding.outer);
            }
        }
        for i in 0..self.plan.captures.len() {
            let b = self.plan.captures[i];
            if b.slot == r {
                return Some(Captured {
                    owner,
                    slot: r,
                    storage,
                    installation: b.installation(),
                });
            }
        }
        Some(Captured {
            owner,
            slot: r,
            storage,
            installation: capture::Installation::Snapshot,
        })
    }

    pub(super) fn next(&mut self) -> Option<(u32, Instruction<'a>)> {
        let pc = self.pc;
        let source = self.summary();
        let e = *source.effects.get(pc)?;
        self.pc += 1;
        let op = match e {
            Effect::Callable(x, y, test) => Effect::Callable(
                Callable {
                    source: x,
                    optional: self.plan.registers[x as usize].optional,
                },
                y,
                test,
            ),
            Effect::Invoke(j) => {
                let caller = self.plan.owner;
                let id = InstanceId(self.plan.calls[j] as u32);
                let callee = self.dispatch.frames.body(id);
                let template = callee.template;
                let call = Invocation {
                    caller,
                    site: &source.calls[j],
                    template,
                    body: &self.dispatch.code[template.index()],
                };
                Effect::Invoke(Applied {
                    call,
                    caller: self.plan,
                    callee,
                    types: self.dispatch.types,
                })
            }
            Effect::Access(m) => Effect::Access(self.plan.member(self.dispatch.types, m)),
            Effect::Control(b) => Effect::Control(b),
            Effect::Resume(x, how, r) => Effect::Resume(x, how, r),
            Effect::CheckBinding(r) => Effect::CheckBinding(r),
            Effect::Copy(r, place) => {
                let source = self.plan.registers[r as usize].site.storage;
                let target = match place {
                    Place::Local(k) => self.plan.registers[k as usize].site.storage,
                    Place::Result => self.plan.result.storage,
                    Place::Exception(_) => {
                        let t = self.dispatch.types.registers();
                        if source == t.exception
                            || source == t.string
                            || source == t.boolean
                            || source == t.number
                            || source == t.bigint
                        {
                            source
                        } else {
                            t.dynamic
                        }
                    }
                    Place::Outside => self.dispatch.types.dynamic(),
                };
                let movement = Movement { source, target };
                let mode = match place {
                    Place::Local(k) => Use::read(&self.plan.registers[k as usize].site.access),
                    _ => Use::Store,
                };
                Effect::Copy(
                    r,
                    Assignment {
                        place,
                        movement,
                        mode,
                    },
                )
            }
            Effect::Compute(e, r) => Effect::Compute(
                self.plan.calculation(self.dispatch.types.registers(), e, r),
                r,
            ),
            Effect::Allocate(r, t) => Effect::Allocate(r, self.dispatch.types.kind(t)),
        };
        Some((pc as u32, op))
    }
}
