use super::{
    InstanceId, TypeTable,
    index::{Checks, Index},
    member::Object,
};
use crate::engine::relation::{OriginId, Register};
use perry_mir::capture::{Capture, Mode, Scope};

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) struct Uses {
    pub(super) reads: bool,
    pub(super) writes: bool,
    pub(super) passes: bool,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Observer {
    pub(super) allocation: u32,
    pub(super) uses: Uses,
}

pub(super) struct Binding {
    pub(super) slot: Register,
    pub(super) scope: Scope,
    pub(super) initialized: bool,
    pub(super) rebound: bool,
    pub(super) repeated: bool,
    pub(super) observers: Vec<Observer>,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) enum Exposure {
    #[default]
    Internal,
    Return(Register),
    Unrestricted,
}

impl Binding {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires index.valid(t),checks.lifetimes(*index,t),
        ensures self.selects(index@,t,frame,exposure,out)))]
    pub(super) fn select(
        &self,
        frame: InstanceId,
        exposure: Exposure,
        index: &Index,
        checks: &Checks,
        t: &TypeTable,
    ) -> Capture {
        let mut local = true;
        let mut stable = self.initialized && !self.rebound;
        let mut inline = !self.repeated;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            local==self.confined(index@,t,frame,i as int),
            stable==self.constant(i as int),inline==self.owns(i as int)
        ))]
        for i in 0..self.observers.len() {
            let observer = self.observers[i];
            let object = Object::Local(OriginId((frame.0, observer.allocation)));
            local &= index.confined(object, checks, t);
            stable &= !observer.uses.writes;
            inline &= !observer.uses.passes;
        }
        let mode = if self.observers.is_empty() {
            Mode::Shared
        } else if stable {
            Mode::Snapshot
        } else if local {
            Mode::Frame
        } else if inline && self.observers.len() == 1 {
            Mode::Owner(self.observers[0].allocation)
        } else if matches!(exposure, Exposure::Return(_)) {
            Mode::OnEscape
        } else {
            Mode::Shared
        };
        let capture = Capture {
            slot: self.slot,
            scope: self.scope,
            mode,
        };
        proof_decl! { capture.simulation(); }
        capture
    }
}
