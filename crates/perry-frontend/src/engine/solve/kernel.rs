use super::{
    InstanceId, Slot, TemplateId, TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    root::{Contract, ExportRoot},
    specialize::Frames,
    transfer::Transfer,
};
use crate::engine::relation::OriginId;

#[derive(Default)]
pub(super) struct Kernel {
    boundary: u32,
    contracts: Vec<Option<Contract>>,
    pub(super) frames: Frames,
    pub(super) agenda: Agenda,
    pub(super) rows: Transfer,
}

pub(super) enum Closure {
    Specialized(Vec<ExportRoot>),
    Guarded,
}

impl Kernel {
    #[cfg_attr(verus_keep_ghost, verus_spec(id=>requires old(self).can_enter(),
        ensures old(self).introduced(*final(self),template,contract,id)))]
    pub(super) fn enter(&mut self, template: TemplateId, contract: Option<Contract>) -> InstanceId {
        self.contracts.push(contract);
        self.frames.allocate(template)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(z=>requires old(self).boundary()<u32::MAX,
        ensures z==(old(self).boundary(),u32::MAX), *final(self)==(Self{boundary:(z.0+1) as u32,..*old(self)})))]
    fn external(&mut self) -> (u32, u32) {
        let n = self.boundary;
        self.boundary += 1;
        (n, u32::MAX)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(slot=>requires old(self).boundary()<u32::MAX,
        ensures slot.0==(old(self).boundary(),u32::MAX),final(self).boundary()==old(self).boundary()+1))]
    pub(super) fn slot(&mut self) -> Slot {
        Slot(self.external())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(id=>requires old(self).boundary()<u32::MAX,
        ensures id.0==(old(self).boundary(),u32::MAX),final(self).boundary()==old(self).boundary()+1))]
    pub(super) fn object(&mut self) -> OriginId {
        OriginId(self.external())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(code@,types),
        ensures old(self).completed(*final(self),code,types,free@,out)
    ))]
    pub(super) fn close(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        free: &[bool],
    ) -> Option<Closure> {
        if !self.frames.expand(code) {
            return None;
        }
        if self.frames.guarded {
            return Some(Closure::Guarded);
        }
        proof_decl! {old(self).frames.routes(self.frames,code@);}
        let dispatch = Dispatch {
            frames: &self.frames,
            contracts: &self.contracts,
            types,
            code,
        };
        if !dispatch.submit(&mut self.agenda) {
            return None;
        }
        proof_decl! {let ghost batch=self.agenda;}
        self.rows.finish(&mut self.agenda, types);
        proof_decl! { let ghost closed=self.rows; }
        let roots = self.rows.exports(&self.contracts, types, free);
        let out = Some(Closure::Specialized(roots));
        proof_decl! {
            assert(old(self).run(*self,code,types,batch,closed,free@,out)) by {reveal(Kernel::run);}
        }
        out
    }
}
