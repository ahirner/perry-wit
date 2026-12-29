use super::{
    InstanceId, TypeTable,
    index::{Index, Lifetimes},
    member::Object,
};
use crate::engine::relation::{OriginId, Register};
use perry_mir::capture::{Capture, Edge, Mode, Reservation, Scope};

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
    pub(super) window: Reservation,
    pub(super) uses: Uses,
    pub(super) repeated: bool,
    pub(super) observers: Vec<Observer>,
}

#[derive(Clone, Copy)]
pub(super) enum Event {
    Declare { value: bool, repeated: bool },
    Read,
    Assign,
    Update(Option<Register>),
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
            window: Reservation {
                enter: 0,
                initialize: None,
            },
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
        !(event is Observe) ==> final(self).observers==old(self).observers,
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
            Event::Update(head) => {
                self.uses.reads = true;
                let fresh = match head {
                    Some(k) => self.scope.advances(Edge::Back(k)),
                    None => false,
                };
                self.uses.writes |= !fresh;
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
            broadcast use {Seq::<_>::lemma_filter_push,crate::law::after,crate::law::extend};
            assert forall |h:Seq<Event>| #[trigger] old(self).records(h) implies self.records(h.push(event)) by {
                assert(later(h.push(event)) ==> self.uses.writes);
                assert(self.observers@ =~= observers(h.push(event)));
            }
        }
        self.slot
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires index.valid(t),checks.valid(*index,t),
        ensures self.selects(index@,t,frame,out)))]
    pub(super) fn select(
        &self,
        frame: InstanceId,
        index: &Index,
        checks: &Lifetimes,
        t: &TypeTable,
    ) -> Capture {
        let mut local = true;
        let mut deferred = true;
        let mut stable = self.initialized && !self.uses.writes;
        let mut inline = !self.repeated;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            local==self.confined(index@,t,frame,i as int,true),
            deferred==self.confined(index@,t,frame,i as int,false),
            stable==self.constant(i as int),inline==self.owns(i as int)
        ))]
        for i in 0..self.observers.len() {
            let observer = self.observers[i];
            let object = Object::Local(OriginId((frame.0, observer.allocation)));
            let (confined, until_return) = index.lifetime(object, checks, t);
            local &= confined;
            deferred &= until_return;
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
        } else if inline && deferred {
            Mode::OnEscape
        } else {
            Mode::Shared
        };
        let capture = Capture {
            slot: self.slot,
            scope: self.scope,
            mode,
            reservation: if self.initialized {
                None
            } else {
                Some(self.window)
            },
        };
        proof_decl! {
            capture.simulation();
            assert(capture.mode is OnEscape ==> self.delay(index@,t,frame,self.observers@.len() as int));
        }
        capture
    }
}
