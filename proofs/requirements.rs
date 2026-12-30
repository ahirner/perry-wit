use crate::law::{Order, least};
verus! {
broadcast use { vstd::seq_lib::lemma_seq_contains_after_push, crate::law::tail_contains };
impl Order for Width {
    open(crate) spec fn le(self, b: Self) -> bool {
        match (self, b) { (_, Self::Mixed) => true, (Self::Fixed(x), Self::Fixed(y)) => x.limits().le(y.limits()), _ => false }
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
impl Order for Demand {
    open(crate) spec fn le(self, b: Self) -> bool {
        self is None || b is Original || (!(self is Original) && !(b is None) && (self is Observed ==> b is Observed) && self.requirement().le(b.requirement()))
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
pub(super) open spec fn fixed(domains: Seq<Option<Integer>>, p: usize) -> Option<Integer> { if p < domains.len() { domains[p as int] } else { None } }
impl Queue {
    pub(super) closed spec fn jobs(self) -> Set<Job> { self.queued@ }
    /// Each job is queued once, and calls that wait for an argument apart from the others.
    pub(super) closed spec fn sound(self) -> bool {
        &&& self.pending@.no_duplicates() && self.waiting@.no_duplicates()
        &&& forall |j: Job| #![trigger self.queued@.contains(j)] #![trigger self.pending@.contains(j)] #![trigger self.waiting@.contains(j)]
            self.pending@.contains(j) == (self.queued@.contains(j) && !(j is Unreached)) && self.waiting@.contains(j) == (self.queued@.contains(j) && j is Unreached)
    }
    pub(super) open spec fn adds(self, z: Self, job: Job) -> bool { z.sound() && z.jobs() =~= self.jobs().insert(job) }
    /// A waiting call comes after all other jobs, and the queue runs dry only when nothing is left.
    pub(super) open spec fn serves(self, z: Self, job: Option<Job>) -> bool {
        z.sound() && match job {
            Some(j) => self.jobs().contains(j) && z.jobs() =~= self.jobs().remove(j) && (j is Unreached ==> forall |k: Job| #[trigger] self.jobs().contains(k) ==> k is Unreached),
            None => self.jobs() =~= Set::empty(),
        }
    }
    /// A change that the port observes runs its operation again if the first pass is beyond it, and no other one. A new shape reaches the parameter.
    pub(super) open spec fn routes(self, z: Self, id: usize, edge: Dependency, started: (usize, usize), a: ValueState, b: ValueState, specialize: bool, out: bool) -> bool {
        let link = edge.port is Input || edge.port is Output;
        let due = (specialize || !link) && (a.facts != b.facts && !(edge.port is Demand || edge.port is Output) || a.demand != b.demand && !(edge.port is Operand));
        let again = due && (id < started.0 || id == started.0 && edge.constraint < started.1);
        &&& z.sound() && self.jobs().subset_of(z.jobs()) && out == (due && link)
        &&& again ==> z.jobs().contains(Job::Operation(id, edge.constraint))
        &&& forall |j: Job| #[trigger] z.jobs().contains(j) ==> self.jobs().contains(j) || again && j == Job::Operation(id, edge.constraint) || j is Argument
        &&& edge.port matches Port::Input(i, _) ==> a.facts.shape != b.facts.shape ==> z.jobs().contains(Job::Argument(id, edge.constraint, i))
    }
    pub(super) open spec fn requests(self, z: Self, child: usize, p: usize, domains: Seq<Option<Integer>>, d: Demand, e: Demand, incoming: Demand) -> bool {
        &&& z.sound() && self.jobs().subset_of(z.jobs()) && (e != d ==> z.jobs().contains(Job::ResultDemand(child, p)))
        &&& if fixed(domains, p) is Some { e == d } else { least(d, incoming, e) }
    }
}
}
