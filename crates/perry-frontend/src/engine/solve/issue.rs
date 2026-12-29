use super::transfer::Emission;
use super::{
    Idx,
    agenda::{Actual, Invocation},
    body::{Branch, Effect, Summary},
    root::{FramePlan, MemberInstruction},
};

use super::arithmetic::Expression;
use crate::engine::relation::{InstanceId, OriginId, Place, Register};
use crate::engine::types::{FuncIdentity, PropertiesId, TyKind};
use perry_hir::ir::{BinaryOp, CompareOp, UnaryOp};
use perry_mir::capture::{self, Capture, Edge};
use perry_mir::movement::{Layouts, Movement, Packing, Write};
use pliron::r#type::TypeHandle;

pub(super) struct Assignment {
    pub(super) place: Place,
    pub(super) movement: Movement,
    pub(super) packing: Option<Packing>,
}

pub(super) enum Landing<V> {
    Local(Register, V),
    Return(V),
    Throw(V),
}

impl Assignment {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires
        self.place is Exception ==> self.packing.is_some(),
        self.packing matches Some(p) ==> p.admits(v.image(),self.movement.target),
        ensures self.lands(v,out)))]
    pub(super) fn deliver<W: Write>(&self, w: W, v: W::Value) -> Option<Landing<W::Value>> {
        let v = self.packing?.write(w, v, self.movement.target)?;
        match self.place {
            Place::Local(k) => Some(Landing::Local(k, v)),
            Place::Result => Some(Landing::Return(v)),
            Place::Exception => Some(Landing::Throw(v)),
            _ => None,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use std::marker::Sized as Observation;

pub(super) trait CallWriter {
    type Value: Observation;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.term()==Term::Call(target,ty)))]
    fn call(self, target: InstanceId, ty: TypeHandle) -> Self::Value;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.term()==Term::Start(target,ty)))]
    fn start(&mut self, target: InstanceId, ty: TypeHandle) -> Self::Value;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.term()==Term::Forward(Box::new(promise.term()))))]
    fn forward(self, promise: Self::Value) -> Self::Value;
}

pub(super) struct Applied<'a> {
    pub(super) call: Invocation<'a>,
    pub(super) caller: &'a FramePlan,
    pub(super) callee: &'a FramePlan,
    pub(super) types: &'a super::TypeTable,
}

pub(super) struct Argument {
    pub(super) formal: Register,
    pub(super) target: TypeHandle,
    pub(super) actual: Actual,
    pub(super) packing: Option<Packing>,
}

impl Applied<'_> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.delivers(out.term())))]
    pub(super) fn receive<W: CallWriter>(&self, mut writer: W) -> W::Value {
        let target = self.callee.owner;
        let ty = self.callee.result.storage;
        if !self.call.body.asynchronous {
            return writer.call(target, ty);
        }
        let promise = writer.start(target, ty);
        proof_decl! {reveal_with_fuel(Term::observe,2);}
        if self.call.returns_promise() {
            promise
        } else {
            writer.forward(promise)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),i<self.call.length(),ensures
        self.supplied(*layouts,i,out)))]
    pub(super) fn argument(&self, layouts: &impl Layouts, i: usize) -> Argument {
        let (formal, actual) = self.call.argument(i);
        let target = self.callee.registers[formal as usize].site.storage;
        let packing = match actual {
            Actual::Omitted => None,
            Actual::Value(r) | Actual::Spread(r, _) => {
                let source = self.caller.registers[r as usize].site.storage;
                Movement { source, target }.packing(layouts, self.types.registers())
            }
        };
        Argument {
            formal,
            target,
            actual,
            packing,
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),ensures
        self.continuation(*layouts,out)))]
    pub(super) fn reply(&self, layouts: &impl Layouts) -> Option<Assignment> {
        let r = self.call.site.result;
        let ty = self.callee.result.storage;
        let source = if self.call.returns_promise() {
            layouts.promise(ty)
        } else if ty == self.types.registers().never {
            return None;
        } else {
            ty
        };
        let movement = Movement {
            source,
            target: self.caller.registers[r as usize].site.storage,
        };
        Some(Assignment {
            place: Place::Local(r),
            movement,
            packing: movement.packing(layouts, self.types.registers()),
        })
    }
}

pub(super) enum Allocation {
    Record(PropertiesId),
    Closure(FuncIdentity),
    Array,
    Witness(TyKind),
}

pub(super) type Instruction<'a> =
    Effect<MemberInstruction, Applied<'a>, Assignment, Calculation, Allocation>;

#[derive(Clone, Copy)]
pub(super) enum Domain {
    Number,
    Int32,
    BigInt,
    String,
    Direct,
    Dynamic,
}

pub(super) struct Calculation {
    pub(super) expression: Expression,
    pub(super) domain: Domain,
    pub(super) result: TypeHandle,
}

impl FramePlan {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires Effect::Compute(e,r).defined(self.registers@.len()),
        ensures out.agrees(*self,*t,e,r)))]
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
            Narrow(..) | Inspect(_) | Print(..) | Run(..) => Direct,
            Imul(..) => Int32,
            DateNow | Math(..) | Binary(BinaryOp::UShr, ..) | Unary(UnaryOp::Pos, _) => Number,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.preserves(c,escaped,out)))]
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
    plans: &'a super::transfer::Bodies,
    plan: &'a FramePlan,
    source: &'a Summary,
    pc: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Instructions<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires dispatch.ready(),dispatch.planned(*plans), owner.0<dispatch.frames.items@.len(),
        ensures out.starts(&dispatch,plans,owner),out.valid()))]
    pub(super) fn new(
        dispatch: Emission<'a>,
        plans: &'a super::transfer::Bodies,
        owner: InstanceId,
    ) -> Self {
        let plan = plans.body(owner);
        let template = dispatch.frames.items[plan.owner.index()].template;
        let source = &dispatch.code[template.index()];
        Self {
            dispatch,
            plans,
            plan,
            source,
            pc: 0,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),ensures self.opens(out)))]
    fn receiver(&self) -> Option<(OriginId, super::TemplateId)> {
        let f = self.dispatch.frames;
        let (owner, pc) = self.plan.receiver?.original(&f.origins)?.0;
        let actor = f.groups.get(&owner)?.first()?;
        let i = *self.plans.positions.get(actor.index())?;
        let body = self.plans.plans.get(i)?;
        Some((
            OriginId((body.owner.0, pc)),
            f.items[self.plan.owner.index()].template,
        ))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),
        ensures self.provides(match out {Some((o,t,_))=>Some((o,t)),None=>None}),
            out matches Some((o,t,b)) ==> self.emits(o,t,b)))]
    pub(super) fn environment(&self) -> Option<(OriginId, super::TemplateId, Self)> {
        if self.source.environment.is_empty() {
            return None;
        }
        let (origin, template) = self.receiver()?;
        let (i, pc) = origin.0;
        let body = &self.dispatch.code[self.dispatch.frames.items[i as usize].template.index()];
        let Effect::Allocate(_, ty) = *body.effects.get(pc as usize)? else {
            return None;
        };
        let TyKind::Func(FuncIdentity::Capturing(t)) = self.dispatch.types.kind(ty) else {
            return None;
        };
        if t.0 != template.0 {
            return None;
        }
        Some((
            origin,
            template,
            Self::new(self.dispatch, self.plans, InstanceId(i)),
        ))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),
        ensures self.carries(r,out),decreases self.level()))]
    pub(super) fn captured(&self, r: Register) -> Option<Captured> {
        let owner = self.plan.owner;
        let storage = self.plan.registers.get(r as usize)?.site.storage;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |j:int| 0<=j<i ==> (#[trigger] self.source.environment@[j]).inner!=r))]
        for i in 0..self.source.environment.len() {
            let binding = self.source.environment[i];
            if binding.inner == r {
                let (_origin, template, parent) = self.environment()?;
                proof_decl! {assert(self.emits(_origin,template,parent));}
                if self.dispatch.frames.items[parent.plan.owner.index()]
                    .template
                    .0
                    >= template.0
                {
                    return None;
                }
                return parent.captured(binding.outer);
            }
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |j:int| 0<=j<i ==> (#[trigger] self.plan.captures@[j]).slot!=r))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(),ensures
        final(self).valid(),old(self).advances(*final(self),*layouts,out)))]
    pub(super) fn next(&mut self, layouts: &impl Layouts) -> Option<(u32, Instruction<'a>)> {
        let pc = self.pc;
        let e = *self.source.effects.get(pc)?;
        self.pc += 1;
        let op = match e {
            Effect::Callable(x, y) => Effect::Callable(x, y),
            Effect::Invoke(j) => {
                let caller = self.plan.owner;
                let table = &self.dispatch.frames.items;
                let id = InstanceId(table[caller.index()].calls[j] as u32);
                let template = table[id.index()].template;
                let call = Invocation {
                    adapter: self.source.adapter,
                    caller,
                    site: &self.source.calls[j].inputs,
                    template,
                    body: &self.dispatch.code[template.index()],
                };
                let callee = self.plans.body(id);
                Effect::Invoke(Applied {
                    call,
                    caller: self.plan,
                    callee,
                    types: self.dispatch.types,
                })
            }
            Effect::Access(m) => Effect::Access(self.plan.member(self.dispatch.types, m)),
            Effect::Control(b) => Effect::Control(b),
            Effect::CheckBinding(r) => Effect::CheckBinding(r),
            Effect::Gather(part, src, dst) => Effect::Gather(part, src, dst),
            Effect::Counter(x, k, r) => Effect::Counter(x, k, r),
            Effect::Copy(r, place) => {
                let source = self.plan.registers[r as usize].site.storage;
                let target = match place {
                    Place::Local(k) => self.plan.registers[k as usize].site.storage,
                    Place::Result => self.plan.result.storage,
                    Place::Exception => {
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
                let types = self.dispatch.types.registers();
                let packing = match place {
                    Place::Local(k) => movement.reading(
                        layouts,
                        types,
                        &self.plan.registers[k as usize].site.access,
                    ),
                    _ => movement.packing(layouts, types),
                };
                Effect::Copy(
                    r,
                    Assignment {
                        place,
                        movement,
                        packing,
                    },
                )
            }
            Effect::Compute(e, r) => Effect::Compute(
                self.plan.calculation(self.dispatch.types.registers(), e, r),
                r,
            ),
            Effect::Advance(op, x, y) => Effect::Advance(op, x, y),
            Effect::Literal(r, v) => Effect::Literal(r, v),
            Effect::Allocate(r, t) => Effect::Allocate(
                r,
                match self.dispatch.types.kind(t) {
                    TyKind::Func(f) => Allocation::Closure(f),
                    TyKind::RecordLiteral(p) => Allocation::Record(p),
                    TyKind::ListLiteral => Allocation::Array,
                    other => Allocation::Witness(other),
                },
            ),
        };
        Some((pc as u32, op))
    }
}
