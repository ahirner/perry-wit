use super::body::Branch;
use crate::engine::relation::Register;
use perry_mir::capture::{Capture, Field, Reservation, Scope};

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

impl Binding {
    pub(super) fn new(slot: Register) -> Self {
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
                    Some(k) => matches!(self.scope, Scope::Iteration(i) if i == k),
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
        self.slot
    }
}

impl Branch {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.renews(c,out)))]
    pub(super) fn carry(self, c: Capture) -> Option<(Register, &'static [Field])> {
        match self {
            Self::Loop(Some(k)) | Self::Advance(Some(k)) => {
                if matches!(c.scope, Scope::Iteration(i) if i == k) {
                    Some((c.slot, c.installation().fields()))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}
