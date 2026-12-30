//! What a function can write, for itself and for its callers.
use super::property::{Edit, Property};
use super::{IdxVec, InstanceId, LocalId, Ty};
use crate::engine::types::ExprIdx;

/// The object that a write changes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Place {
    /// The object that the type names.
    Object(Ty),
    /// What the caller passes for a parameter of unknown type.
    Parameter(u32),
    Receiver,
    /// An object that the function created itself.
    Fresh,
    /// Any object that dynamic code can hold.
    Dynamic,
}

/// What a write stores.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Stored {
    /// The slot has received the value.
    Placed,
    Type(Ty),
    Parameter(u32),
}

impl Stored {
    pub(super) fn ty(self) -> Ty {
        match self {
            Self::Type(ty) => ty,
            Self::Placed | Self::Parameter(_) => Ty::DYNAMIC,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Write {
    Edit(Place, Edit, Stored),
    Local(LocalId),
    /// Code that this function does not know can run and change anything that it can reach.
    Reentry,
}

/// When a function writes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum When {
    BeforeReturn,
    InLaterJob,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Actual {
    pub(super) place: Place,
    /// The property that the argument names as a key.
    pub(super) key: Property,
    pub(super) stored: Stored,
}

impl Actual {
    pub(super) const UNKNOWN: Self = Self {
        place: Place::Dynamic,
        key: Property::Any,
        stored: Stored::Type(Ty::DYNAMIC),
    };
}

#[derive(PartialEq, Eq)]
pub(super) struct Call {
    pub(super) caller: InstanceId,
    /// The expression that waits for the call. A later job runs a call without one.
    pub(super) site: Option<ExprIdx>,
    pub(super) when: When,
    pub(super) callee: InstanceId,
    pub(super) receiver: Place,
    pub(super) args: Vec<Actual>,
}

impl Call {
    fn actual(&self, position: u32) -> Actual {
        match self.args.get(position as usize) {
            Some(&actual) => actual,
            None => Actual::UNKNOWN,
        }
    }

    /// What `write` of the callee changes for the caller.
    pub(super) fn import(&self, write: Write) -> Option<Write> {
        let Write::Edit(place, (change, key), stored) = write else {
            return Some(write);
        };
        let place = match place {
            Place::Fresh => return None,
            Place::Parameter(position) => self.actual(position).place,
            Place::Receiver => self.receiver,
            Place::Object(_) | Place::Dynamic => place,
        };
        let key = match key {
            Property::Argument(position) => self.actual(position).key,
            _ => key,
        };
        let stored = match stored {
            Stored::Parameter(position) => self.actual(position).stored,
            _ => stored,
        };
        Some(Write::Edit(place, (change, key), stored))
    }
}

/// Beyond this many writes, a function stands for code that can change anything.
const DISTINCT_WRITES: usize = 64;

impl Write {
    /// Whether the write changes what the caller chooses, which unknown code cannot stand for.
    fn supplied(self) -> bool {
        matches!(self, Self::Edit(Place::Parameter(_) | Place::Receiver, ..))
    }
}

#[derive(Default)]
struct Writes(Vec<Write>);

impl Writes {
    fn stands_for(&self, write: Write) -> bool {
        !write.supplied() && self.0.contains(&Write::Reentry)
    }

    fn insert(&mut self, write: Write) {
        let write = if self.0.len() >= DISTINCT_WRITES && !write.supplied() {
            Write::Reentry
        } else {
            write
        };
        if write == Write::Reentry {
            self.0.retain(|held| held.supplied());
        }
        self.0.push(write);
    }
}

#[derive(Default)]
struct Summary {
    before_return: Writes,
    in_later_jobs: Writes,
    callers: Vec<usize>,
}

impl Summary {
    /// The writes that cover one at `when`.
    fn covering(&self, when: When) -> impl Iterator<Item = &Writes> {
        let later = (when == When::InLaterJob).then_some(&self.in_later_jobs);
        std::iter::once(&self.before_return).chain(later)
    }

    fn all(&self) -> impl Iterator<Item = (Write, When)> {
        let now = self
            .before_return
            .0
            .iter()
            .map(|&write| (write, When::BeforeReturn));
        now.chain(
            self.in_later_jobs
                .0
                .iter()
                .map(|&write| (write, When::InLaterJob)),
        )
    }
}

/// What an addition to the effects tells the solver.
#[derive(Default)]
pub(super) struct Added {
    /// Writes to record on the objects that they change. The solver can know them already.
    pub(super) writes: Vec<(InstanceId, Write)>,
    /// The functions that write more before they return.
    pub(super) grown: Vec<InstanceId>,
}

/// The writes of every function, which cover those of the functions that it calls.
#[derive(Default)]
pub(super) struct Effects {
    functions: IdxVec<InstanceId, Summary>,
    calls: Vec<Call>,
}

impl Effects {
    pub(super) fn register(&mut self) {
        self.functions.push(Summary::default());
    }

    pub(super) fn before_return(&self, function: InstanceId) -> &[Write] {
        &self.functions[function].before_return.0
    }

    pub(super) fn all(&self, function: InstanceId) -> impl Iterator<Item = Write> {
        self.functions[function].all().map(|(write, _)| write)
    }

    pub(super) fn call(&self, id: usize) -> &Call {
        &self.calls[id]
    }

    pub(super) fn len(&self) -> usize {
        self.calls.len()
    }

    /// Adds a write to `function` and to its callers, and lists what each of them writes.
    pub(super) fn include(
        &mut self,
        function: InstanceId,
        (write, when): (Write, When),
        added: &mut Added,
    ) {
        let mut pending = vec![(function, write, when)];
        while let Some((function, write, when)) = pending.pop() {
            let summary = &mut self.functions[function];
            if summary
                .covering(when)
                .any(|writes| writes.0.contains(&write))
            {
                continue;
            }
            added.writes.push((function, write));
            if summary
                .covering(when)
                .any(|writes| writes.stands_for(write))
            {
                continue;
            }
            match when {
                When::BeforeReturn => {
                    summary.before_return.insert(write);
                    added.grown.push(function);
                }
                When::InLaterJob => summary.in_later_jobs.insert(write),
            }
            for &id in &summary.callers {
                let call = &self.calls[id];
                if let Some(write) = call.import(write) {
                    pending.push((call.caller, write, when.max(call.when)));
                }
            }
        }
    }

    /// Lets the caller write what the callee writes. `site` lists the calls of one expression.
    pub(super) fn link(&mut self, call: Call, site: &mut Vec<usize>, added: &mut Added) -> bool {
        if site.iter().any(|&id| self.calls[id] == call) {
            return false;
        }
        let id = self.calls.len();
        site.push(id);
        let (caller, callee, job) = (call.caller, call.callee, call.when);
        let writes: Vec<_> = (self.functions[callee].all())
            .filter_map(|(write, when)| Some((call.import(write)?, when.max(job))))
            .collect();
        self.calls.push(call);
        self.functions[callee].callers.push(id);
        for write in writes {
            self.include(caller, write, added);
        }
        true
    }
}
