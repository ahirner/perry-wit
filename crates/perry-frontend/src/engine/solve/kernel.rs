use super::{
    IdxVec, InstanceId, InventoryId, TemplateId, TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    specialize::Frames,
    transfer::Transfer,
};
use crate::engine::relation::Binding;

#[derive(Default)]
pub(super) struct Kernel {
    pub(super) registers: IdxVec<InstanceId, Binding<InventoryId>>,
    pub(super) frames: Frames,
    pub(super) agenda: Agenda,
    pub(super) rows: Transfer,
}

pub(super) enum Closure {
    Specialized,
    Guarded,
}

impl Kernel {
    #[cfg_attr(verus_keep_ghost,verus_spec(id=>
        requires old(self).room(),old(self).rows.start(old(self).agenda,types),code.defined(),
        ensures old(self).introduced(*final(self),template,code,types,id)
    ))]
    pub(super) fn enter(
        &mut self,
        template: TemplateId,
        code: &Summary,
        types: &TypeTable,
    ) -> Option<InstanceId> {
        let binding = self.rows.install(&mut self.agenda, code, types)?;
        let id = self.frames.allocate(template);
        self.registers.push(binding);
        Some(id)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(code@,types),
        ensures old(self).completed(*final(self),code,types,out)
    ))]
    pub(super) fn close(
        &mut self,
        code: &IdxVec<TemplateId, Option<Summary>>,
        types: &TypeTable,
    ) -> Option<Closure> {
        if !self.frames.expand(code) {
            return None;
        }
        proof_decl! { old(self).frames.work(self.frames,code@); }
        if self.frames.guarded {
            return Some(Closure::Guarded);
        }
        proof_decl! {
            old(self).frames.routes(self.frames,code@);
            let ghost mut stages=seq![(self.rows,self.agenda)];
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i==self.registers@.len(),self.bound(code@),
            self.rows.start(self.agenda,types),self.rows.can_row(), old(self).activated(*self,code@,types,stages)
        ))]
        for i in self.registers.len()..self.frames.items.len() {
            let id = self.frames.items.id_at(i);
            let template = self.frames.items[id].template;
            let body = code[template].as_ref().unwrap();
            let Some(binding) = self.rows.install(&mut self.agenda, body, types) else {
                return Some(Closure::Guarded);
            };
            self.registers.push(binding);
            proof_decl! { stages=stages.push((self.rows,self.agenda)); }
        }
        proof_decl! { let ghost active=*self; }
        let undefined = self.rows.allocate();
        proof_decl! { let ghost g=self.rows; active.rows.vacant(g,self.agenda,types,undefined); }
        let dispatch = Dispatch {
            registers: &self.registers,
            frames: &self.frames,
            code,
            undefined,
        };
        if !self.rows.execute(&mut self.agenda, &dispatch, types) {
            return None;
        }
        proof_decl! {assert(old(self).run(*self,code,types,active,stages,g,undefined));}
        Some(Closure::Specialized)
    }
}
