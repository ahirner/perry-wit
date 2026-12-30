use super::property::{Edit, Property};
use super::{IdxVec, InstanceId, LocalId, Ty};
use crate::engine::types::ExprIdx;

/// The object that a write changes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Write {
    Edit(Place, Edit, Stored),
    Local(LocalId),
    /// Code that this function does not know can run and change anything that it can reach.
    Reentry,
}

/// When a function writes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum When {
    BeforeReturn,
    InLaterJob,
}

impl When {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.after(call)))]
    fn after(self, call: Self) -> Self {
        match call {
            Self::BeforeReturn => self,
            Self::InLaterJob => call,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct Actual {
    pub(super) place: Place,
    /// The property that the argument names as a key.
    pub(super) key: Property,
    pub(super) stored: Stored,
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns unknown()))]
fn unknown() -> Actual {
    Actual {
        place: Place::Dynamic,
        key: Property::Any,
        stored: Stored::Type(Ty::DYNAMIC),
    }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns passed(self.args@, position)))]
    fn actual(&self, position: u32) -> Actual {
        if (position as usize) < self.args.len() {
            self.args[position as usize]
        } else {
            unknown()
        }
    }

    /// What `write` of the callee changes for the caller.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.passes(write)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures adds(old(pending)@.to_set(), final(pending)@.to_set(), self.caller), self.brings(write, when, final(pending)@.to_set())))]
    fn forward(&self, write: Write, when: When, pending: &mut Vec<(InstanceId, Write, When)>) {
        if let Some(write) = self.import(write) {
            pending.push((self.caller, write, when.after(self.when)));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures adds(old(pending)@.to_set(), final(pending)@.to_set(), self.caller), forall |w: Write| #[trigger] writes@.contains(w) ==> self.brings(w, when, final(pending)@.to_set())))]
    fn forward_all(
        &self,
        writes: &[Write],
        when: When,
        pending: &mut Vec<(InstanceId, Write, When)>,
    ) {
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant adds(old(pending)@.to_set(), pending@.to_set(), self.caller), forall |w: Write| #[trigger] writes@.take(it.index@).contains(w) ==> self.brings(w, when, pending@.to_set())))]
        for &write in writes {
            self.forward(write, when, pending);
        }
    }
}

/// Beyond this many writes, a function stands for code that can change anything.
const DISTINCT_WRITES: usize = 64;

impl Write {
    /// Whether the write changes what the caller chooses, which unknown code cannot stand for.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.supplied()))]
    fn supplied(self) -> bool {
        matches!(
            self,
            Self::Edit(Place::Parameter(_) | Place::Receiver, _, _)
        )
    }
}

struct Writes(Vec<Write>);

impl Writes {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.0@.contains(write)))]
    fn holds(&self, write: Write) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant !self.0@.take(it.index@).contains(write)))]
        for &held in &self.0 {
            if held == write {
                return true;
            }
        }
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns covered(self.0@, write)))]
    fn covers(&self, write: Write) -> bool {
        self.holds(write) || !write.supplied() && self.holds(Write::Reentry)
    }
}

/// What a function writes before it returns, and in later jobs.
struct Summary {
    before_return: Writes,
    in_later_jobs: Writes,
    callers: Vec<usize>,
}

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(held => ensures held ==> self.covered(write, when)))]
    fn holds(&self, write: Write, when: When) -> bool {
        self.before_return.holds(write)
            || matches!(when, When::InLaterJob) && self.in_later_jobs.holds(write)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.covered(write, when)))]
    fn covers(&self, write: Write, when: When) -> bool {
        self.before_return.covers(write)
            || matches!(when, When::InLaterJob) && self.in_later_jobs.covers(write)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(stored => ensures final(self).extends(*old(self), stored, when), stored == write || stored is Reentry && !write.supplied()))]
    fn insert(&mut self, write: Write, when: When) -> Write {
        let writes = match when {
            When::BeforeReturn => &mut self.before_return.0,
            When::InLaterJob => &mut self.in_later_jobs.0,
        };
        let stored = if writes.len() >= DISTINCT_WRITES && !write.supplied() {
            Write::Reentry
        } else {
            write
        };
        writes.push(stored);
        stored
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
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).closed(), ensures final(self).closed(), final(self).extends(*old(self)), final(self).size() == old(self).size() + 1))]
    pub(super) fn register(&mut self) {
        self.functions.push(Summary {
            before_return: Writes(Vec::new()),
            in_later_jobs: Writes(Vec::new()),
            callers: Vec::new(),
        });
    }

    /// Adds a write to `function` and to its callers, and lists what each of them writes.
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).closed(), function.at() < old(self).size(), ensures final(self).closed(), final(self).extends(*old(self)), final(self).covers(function, write.0, write.1)))]
    pub(super) fn include(
        &mut self,
        function: InstanceId,
        write: (Write, When),
        added: &mut Added,
    ) {
        self.settle(vec![(function, write.0, write.1)], added);
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).owes(owed@.to_set()), ensures final(self).closed(), final(self).extends(*old(self)), forall |f: InstanceId, w: Write, t: When| owed@.to_set().contains((f, w, t)) ==> #[trigger] final(self).covers(f, w, t)))]
    fn settle(&mut self, owed: Vec<(InstanceId, Write, When)>, added: &mut Added) {
        let mut pending = owed;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.owes(pending@.to_set()), self.extends(*old(self)), forall |x: Owed| #[trigger] owed@.to_set().contains(x) ==> self.meets(pending@.to_set(), x)))]
        while let Some((function, write, when)) = pending.pop() {
            self.add(function, write, when, &mut pending, added);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires function.at() < old(self).size(), old(self).owes(old(pending)@.to_set().insert((function, write, when))), ensures final(self).owes(final(pending)@.to_set()), final(self).extends(*old(self)), final(self).covers(function, write, when), forall |x: Owed| #[trigger] old(pending)@.to_set().contains(x) ==> final(pending)@.to_set().contains(x)))]
    fn add(
        &mut self,
        function: InstanceId,
        write: Write,
        when: When,
        pending: &mut Vec<(InstanceId, Write, When)>,
        added: &mut Added,
    ) {
        if self.functions[function].holds(write, when) {
            return;
        }
        added.writes.push((function, write));
        if self.functions[function].covers(write, when) {
            return;
        }
        let write = self.insert(function, write, when);
        if matches!(when, When::BeforeReturn) {
            added.grown.push(function);
        }
        self.tell_callers(function, write, when, pending);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(stored => requires function.at() < old(self).size(), ensures final(self).inserts(*old(self), function, stored, when), stored == write || stored is Reentry && !write.supplied()))]
    fn insert(&mut self, function: InstanceId, write: Write, when: When) -> Write {
        self.functions[function].insert(write, when)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.linked(old(pending)@.to_set()), function.at() < self.size(), ensures self.linked(final(pending)@.to_set()), self.told(function, write, when, self.of(function).callers@.len() as int, final(pending)@.to_set()), forall |x: Owed| old(pending)@.to_set().contains(x) ==> #[trigger] final(pending)@.to_set().contains(x)))]
    fn tell_callers(
        &self,
        function: InstanceId,
        write: Write,
        when: When,
        pending: &mut Vec<(InstanceId, Write, When)>,
    ) {
        let callers = &self.functions[function].callers;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant self.linked(pending@.to_set()), self.told(function, write, when, it.index@, pending@.to_set()), forall |x: Owed| old(pending)@.to_set().contains(x) ==> #[trigger] pending@.to_set().contains(x)))]
        for &caller in callers {
            self.calls[caller].forward(write, when, pending);
        }
    }

    /// Lets the caller write what the callee writes.
    #[cfg_attr(verus_keep_ghost, verus_spec(id => requires old(self).closed(), call.caller.at() < old(self).size(), call.callee.at() < old(self).size(), ensures final(self).closed(), final(self).extends(*old(self))))]
    pub(super) fn link(&mut self, call: Call, added: &mut Added) -> usize {
        let mut pending = Vec::new();
        let callee = &self.functions[call.callee];
        call.forward_all(&callee.before_return.0, When::BeforeReturn, &mut pending);
        call.forward_all(&callee.in_later_jobs.0, When::InLaterJob, &mut pending);
        let id = self.attach(call);
        self.settle(pending, added);
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(id => requires old(self).linked(Set::empty()), call.caller.at() < old(self).size(), call.callee.at() < old(self).size(), ensures final(self).linked(Set::empty()), final(self).calls@ == old(self).calls@.push(call), id == old(self).calls@.len(), final(self).size() == old(self).size(), forall |f: InstanceId, t: When| #[trigger] final(self).of(f).at(t) == old(self).of(f).at(t)))]
    fn attach(&mut self, call: Call) -> usize {
        let id = self.calls.len();
        self.functions[call.callee].callers.push(id);
        self.calls.push(call);
        id
    }
}

#[cfg(not(verus_keep_ghost))]
impl Effects {
    pub(super) fn before_return(&self, function: InstanceId) -> &[Write] {
        &self.functions[function].before_return.0
    }

    pub(super) fn all(&self, function: InstanceId) -> impl Iterator<Item = Write> {
        let summary = &self.functions[function];
        let writes = summary.before_return.0.iter();
        writes.chain(&summary.in_later_jobs.0).copied()
    }

    pub(super) fn call(&self, id: usize) -> &Call {
        &self.calls[id]
    }

    pub(super) fn len(&self) -> usize {
        self.calls.len()
    }
}
