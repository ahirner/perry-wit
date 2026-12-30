use crate::engine::relation::Register;
use perry_mir::capture::{Edge, Reservation, Scope};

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
        proof_decl! {reveal(Seq::filter);reveal(Binding::records);}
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
            reveal(Binding::records);
            broadcast use {Seq::<_>::lemma_filter_push,crate::law::after,crate::law::extend};
            assert forall |h:Seq<Event>| #[trigger] old(self).records(h) implies self.records(h.push(event)) by {
                assert(later(h.push(event)) ==> self.uses.writes);
                assert(self.observers@ =~= observers(h.push(event)));
            }
        }
        self.slot
    }
}
