use super::{
    Idx, InstanceId,
    agenda::Dispatch,
    body::{Branch, Call, Effect, Summary},
    root::{FramePlan, MemberInstruction},
};

use crate::engine::relation::Place;
use perry_mir::capture::{self, Capture, Edge};
use perry_mir::movement::{Layouts, Movement, Packing};

pub(super) struct Assignment {
    pub(super) place: Place,
    pub(super) movement: Movement,
    pub(super) packing: Option<Packing>,
}

pub(super) type Instruction<'a> = Effect<MemberInstruction, (&'a Call, InstanceId), Assignment>;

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

pub(super) struct Instructions<'a> {
    types: &'a super::TypeTable,
    plan: &'a FramePlan,
    source: &'a Summary,
    targets: &'a [InstanceId],
    pc: usize,
}

impl<'a> Dispatch<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.ready(), plan.aligned(self),
        ensures out.starts(self,plan),out.valid()))]
    pub(super) fn instructions(&self, plan: &'a FramePlan) -> Instructions<'a> {
        let template = self.frames.items[plan.owner.index()];
        let source = &self.code[template.index()];
        let end = plan.first + source.calls.len();
        Instructions {
            types: self.types,
            plan,
            source,
            targets: &self.frames.targets[plan.first..end],
            pc: 0,
        }
    }
}

impl<'a> Instructions<'a> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(),ensures
        final(self).valid(),old(self).advances(*final(self),*layouts,out)))]
    pub(super) fn next(&mut self, layouts: &impl Layouts) -> Option<(u32, Instruction<'a>)> {
        let pc = self.pc;
        let e = *self.source.effects.get(pc)?;
        self.pc += 1;
        let op = match e {
            Effect::Invoke(j) => Effect::Invoke((&self.source.calls[j], self.targets[j])),
            Effect::Access(m) => Effect::Access(self.plan.member(m)),
            Effect::Control(b) => Effect::Control(b),
            Effect::Copy(r, place) => {
                let source = self.plan.registers[r as usize].site.storage;
                let target = match place {
                    Place::Local(k) => self.plan.registers[k as usize].site.storage,
                    Place::Result => self.plan.result.storage,
                    Place::Exception => self.types.registers().exception,
                    Place::Receiver | Place::Outside | Place::Undefined => self.types.dynamic(),
                };
                let movement = Movement { source, target };
                let packing = movement.packing(layouts, self.types.registers());
                Effect::Copy(
                    r,
                    Assignment {
                        place,
                        movement,
                        packing,
                    },
                )
            }
            Effect::Module(id, p) => Effect::Module(id, p),
            Effect::Compute(e, r) => Effect::Compute(e, r),
            Effect::Advance(op, x, y) => Effect::Advance(op, x, y),
            Effect::Literal(r, v) => Effect::Literal(r, v),
            Effect::Allocate(r, t) => Effect::Allocate(r, t),
        };
        Some((pc as u32, op))
    }
}
