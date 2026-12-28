use super::{
    TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    root::FramePlan,
    specialize::{Expansion, Frames},
    transfer::Transfer,
};

#[derive(Default)]
pub(super) struct Kernel {
    #[cfg(test)]
    pub(super) fixture: u32,
    pub(super) frames: Frames,
    pub(super) agenda: Agenda,
    pub(super) rows: Transfer,
}

pub(super) enum Closure {
    Specialized(Vec<FramePlan>),
    Guarded,
}

impl Kernel {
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
            types,
            code,
        };
        dispatch.submit(&mut self.agenda);
        proof_decl! {let ghost batch=self.agenda;}
        self.rows.finish(&mut self.agenda, types);
        proof_decl! { let ghost closed=self.rows; }
        let plans = self.rows.plan(&dispatch, free);
        let out = Some(Closure::Specialized(plans));
        proof_decl! {
            assert(old(self).run(*self,code,types,batch,closed,free@,out)) by {reveal(Kernel::run);}
        }
        out
    }
}
