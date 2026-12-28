use super::{
    InstanceId, TemplateId, TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    root::{Contract, ExportRoot},
    specialize::{Expansion, Frames},
    transfer::Transfer,
};

#[derive(Default)]
pub(super) struct Kernel {
    #[cfg(test)]
    pub(super) fixture: u32,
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
        if let Expansion::Exhausted = self.frames.expand(code)? {
            return Some(Closure::Guarded);
        }
        let dispatch = Dispatch {
            frames: &self.frames,
            contracts: &self.contracts,
            types,
            code,
        };
        dispatch.submit(&mut self.agenda);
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
