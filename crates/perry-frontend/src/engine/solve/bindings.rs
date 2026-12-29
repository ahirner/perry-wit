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
    pub(super) uses: Uses,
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

#[derive(Clone, Copy)]
pub(super) enum Event {
    Declare { value: bool, repeated: bool },
    Read,
    Assign,
    Update,
    Observe(Observer, bool),
    Forward(Uses),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Binding {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.slot==slot,out.records(Seq::empty())))]
    pub(super) fn new(slot: Register) -> Self {
        proof_decl! {reveal(Seq::filter);}
        Self {
            slot,
            scope: Scope::Activation,
            initialized: false,
            uses: Uses {
                reads: false,
                writes: false,
                passes: false,
            },
            repeated: false,
            observers: Vec::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==old(self).slot,final(self).slot==out,final(self).scope==old(self).scope,
        forall |h:Seq<Event>| #[trigger] old(self).records(h) ==> final(self).records(h.push(event))
    ))]
    pub(super) fn record(&mut self, event: Event) -> Register {
        match event {
            Event::Declare { value, repeated } => {
                self.uses.writes |= value && (repeated || !self.observers.is_empty());
                if self.observers.is_empty() {
                    self.initialized = true;
                }
            }
            Event::Read => self.uses.reads = true,
            Event::Assign => self.uses.writes = true,
            Event::Update => {
                self.uses.reads = true;
                self.uses.writes = true;
            }
            Event::Observe(o, repeated) => {
                self.repeated |= repeated;
                self.observers.push(o);
            }
            Event::Forward(uses) => {
                self.uses.passes = true;
                self.uses.writes |= uses.writes;
            }
        }
        proof_decl! {
            broadcast use Seq::<_>::lemma_filter_push;
            assert forall |h:Seq<Event>| #[trigger] old(self).records(h) implies self.records(h.push(event)) by {
                old(self).append(event,h);
                broadcast use {Seq::<_>::lemma_filter_contains_rev,Seq::<_>::lemma_filter_pred,Seq::<_>::lemma_index_contains};
                let start=h.filter(|v:Event| v is Declare || v is Observe);
                if start.len()>0 && start[0] is Observe {
                    assert(h.contains(start[0]));
                    h.lemma_filter_contains(|v:Event|v is Observe,h.index_of(start[0]));
                }
                crate::law::extend(h,event,|e:Event|e is Read || e is Update);
                crate::law::extend(h,event,|e:Event|e is Forward);
                crate::law::extend(h,event,|e:Event|e is Assign || e is Update ||
                    (e matches Event::Forward(u) && u.writes) || e matches Event::Declare {value:true,repeated:true});
                crate::law::extend(h,event,|e:Event|e matches Event::Observe(_,true));
                assert(later(h.push(event)) ==> self.uses.writes);
                assert(self.observers@ =~= observers(h.push(event)).map_values(|e:Event|match e {Event::Observe(o,_)=>o,_=>arbitrary()}));
            }
        }
        self.slot
    }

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
        let mut stable = self.initialized && !self.uses.writes;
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
