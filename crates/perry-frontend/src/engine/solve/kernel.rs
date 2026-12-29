use super::{
    TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    root::FramePlan,
    specialize::{Expansion, Frames},
    transfer::Transfer,
};

use crate::engine::types::Storage;
use perry_mir::Carrier;
use pliron::r#type::TypeHandle;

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
        requires old(self).ready(code@,types),forall |s| render.requires((s,)),
        ensures match out {
            Ok(c)=>old(self).completed(*final(self),code,types,free@,super::transfer::layouts(render),c),
            Err(e)=>exists |x| render.ensures((x,),Err(e)),
        }
    ))]
    pub(super) fn close<E, F: FnMut(Carrier<Storage>) -> Result<TypeHandle, E>>(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        free: &[bool],
        render: F,
    ) -> Result<Option<Closure>, E> {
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
        let plans = self.rows.plan(&dispatch, free, render)?;
        let out = Some(Closure::Specialized(plans));
        proof_decl! {
            assert(old(self).run(*self,code,types,batch,closed,free@,super::transfer::layouts(render),out)) by {reveal(Kernel::run);}
        }
        Ok(out)
    }
}
