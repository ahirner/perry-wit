use super::{
    TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    root::FramePlan,
    specialize::{Expansion, Frames},
    transfer::Transfer,
};

use crate::engine::construction::Interner;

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
        ensures out matches Ok(c) ==> old(self).completed::<I>(*final(self),code,types,c)
    ))]
    pub(super) fn close<I: Interner>(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        render: I,
    ) -> Result<Option<Closure>, I::Error> {
        match self.frames.expand(code) {
            Some(Expansion::Exhausted) => return Ok(Some(Closure::Guarded)),
            None => return Ok(None),
            _ => {}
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
        let plans = self.rows.plan(&dispatch, render)?;
        let out = Some(Closure::Specialized(plans));
        proof_decl! {
            assert(old(self).run::<I>(*self,code,types,batch,closed,out)) by {reveal(Kernel::run);}
        }
        Ok(out)
    }
}
