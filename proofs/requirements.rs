use crate::law::{Order, least};
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive, vstd::seq_lib::lemma_seq_contains_after_push, crate::law::tail_contains };
impl Order for Width {
    open(crate) spec fn le(self, b: Self) -> bool {
        match (self, b) { (_, Self::Mixed) => true, (Self::Fixed(x), Self::Fixed(y)) => x.range().le(y.range()), _ => false }
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
impl Demand {
    pub(crate) open spec fn width(self) -> Option<Width> { match self { Self::Truncated(w) => Some(w), Self::Observed(w) => w, _ => None } }
}
impl Order for Demand {
    open(crate) spec fn le(self, b: Self) -> bool {
        self is None || b is Original || (!(self is Original) && !(b is None) && (self is Observed ==> b is Observed) && self.width().le(b.width()))
    }
    proof fn ordered(self, b: Self, c: Self) { self.width().ordered(b.width(), c.width()); }
}
pub(super) open spec fn with(jobs: Seq<Job>, job: Option<Job>) -> Seq<Job> {
    match job { Some(j) if !jobs.contains(j) => jobs.push(j), _ => jobs }
}
impl Queue {
    pub(super) closed spec fn jobs(self) -> Seq<Job> { self.pending@ }
    pub(super) closed spec fn waiting(self) -> Seq<Job> { self.waiting@ }
    /// Pending jobs come first. The queue runs dry only when nothing waits either.
    pub(super) open spec fn serves(self, z: Self, job: Option<Job>) -> bool {
        match job {
            Some(j) if self.jobs().len() > 0 => self.jobs() =~= seq![j] + z.jobs() && z.waiting() == self.waiting(),
            Some(j) => self.waiting() =~= seq![j] + z.waiting() && z.jobs().len() == 0,
            None => self.jobs().len() == 0 && self.waiting().len() == 0 && z.jobs().len() == 0 && z.waiting().len() == 0,
        }
    }
    pub(super) closed spec fn sound(self) -> bool {
        &&& self.pending@.no_duplicates() && self.waiting@.no_duplicates()
        &&& forall |j: Job| #![trigger self.queued@.contains(j)] #![trigger self.pending@.contains(j)] #![trigger self.waiting@.contains(j)]
            self.pending@.contains(j) == (self.queued@.contains(j) && !(j is Unreached)) && self.waiting@.contains(j) == (self.queued@.contains(j) && j is Unreached)
    }
    pub(super) open spec fn routes(self, z: Self, id: usize, edge: Dependency, started: (usize, usize), a: ValueState, b: ValueState, specialize: bool, out: bool) -> bool {
        let data = a.facts != b.facts;
        let demand = a.demand != b.demand;
        let link = edge.port is Input || edge.port is Output;
        let due = (specialize || !link) && ((data && !(edge.port is Demand || edge.port is Output)) || (demand && !(edge.port is Operand)));
        let earlier = id < started.0 || (id == started.0 && edge.constraint < started.1);
        let rerun = |queue: bool| if queue { Some(Job::Operation(id, edge.constraint)) } else { None };
        let argument = match edge.port {
            Port::Input(i, _) if a.facts.shape != b.facts.shape => Some(Job::Argument(id, edge.constraint, i)),
            _ => None,
        };
        &&& z.sound() && out == (due && link)
        &&& z.jobs() == with(with(self.jobs(), rerun(due && earlier)), argument) || !crate::work() && z.jobs() == with(with(self.jobs(), rerun(due)), argument)
    }
    pub(super) open spec fn requests(self, z: Self, child: usize, p: usize, domains: Seq<Option<Integer>>, d: Demand, e: Demand, incoming: Demand) -> bool {
        if fixed(domains, p).is_some() { z == self && e == d }
        else { z.sound() && least(d, incoming, e) && z.jobs() == with(self.jobs(), if e != d { Some(Job::ResultDemand(child, p)) } else { None }) }
    }
}
pub(super) open spec fn fixed(domains: Seq<Option<Integer>>, p: usize) -> Option<Integer> { if p < domains.len() { domains[p as int] } else { None } }
}
