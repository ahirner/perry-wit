use crate::work;
use vstd::std_specs::hash::{builds_valid_hashers, obeys_key_model, hash_set_inv};
verus! {
pub trait Transition<T, I>: Sized {
    spec fn valid(&self) -> bool;
    spec fn rank(&self) -> nat;
    spec fn step(&self, z: &Self, input: I, change: Change<T>) -> bool;
}

pub open spec fn advanced<T, I, F: Transition<T, I>>(a: &F, b: &F, i: I, c: Change<T>) -> bool {
    &&& b.valid() && a.step(b, i, c)
    &&& a.rank() <= b.rank()
    &&& a.rank() < b.rank() ==> c is Forward
    &&& work() && c is Forward ==> a.rank() < b.rank()
}

pub trait Active<T>: Sized {
    spec fn active(&self) -> Option<Set<T>>;
    spec fn lawful() -> bool;
}
impl<T> Active<T> for () {
    open spec fn active(&self) -> Option<Set<T>> { None }
    open spec fn lawful() -> bool { true }
}
impl<T: Eq + Hash, S> Active<T> for HashSet<T, S> {
    open spec fn active(&self) -> Option<Set<T>> { if hash_set_inv(self) { Some(self@) } else { None } }
    open spec fn lawful() -> bool {
        obeys_key_model::<T>() && vstd::laws_eq::obeys_concrete_eq::<T>() && builds_valid_hashers::<S>()
    }
}

pub open spec fn update<T, M: Active<T>>(a: &M, b: &M, t: T, insert: bool, changed: bool) -> bool {
    if let Some(s) = a.active() {
        &&& changed == (insert != s.contains(t))
        &&& b.active() == Some(if insert { s.insert(t) } else { s.remove(t) })
    } else { changed && b.active().is_none() }
}

pub ghost enum Event<T> { Submit, Insert(T), Poll(Option<T>) }

impl<T, M> Worklist<T, M> {
    pub closed spec fn jobs(self) -> Seq<T> { self.pending@ }
    pub closed spec fn trace(self) -> Seq<Event<T>> { self.events@ }
    pub closed spec fn count(self, p: spec_fn(Event<T>) -> bool) -> nat { self.trace().filter(p).len() }
    pub open spec fn starts(self, key: Option<T>) -> nat {
        self.count(|e| match e {
            Event::Poll(Some(t)) => key.is_none() || key == Some(t), _ => false,
        })
    }
    pub open spec fn empty(self) -> bool {
        self.jobs().len() == 0 && self.trace().len() == 0 && forall |k| #[trigger] self.starts(k) == 0
    }
}

pub broadcast proof fn stack<T>() ensures #[trigger] <() as Marks<T>>::STACK {}
pub broadcast proof fn fifo<T: Eq + Hash, S: BuildHasher + Default>()
    ensures !(#[trigger] <HashSet<T, S> as Marks<T>>::STACK) {}

broadcast use {
    Seq::<_>::lemma_filter_push, Seq::<_>::lemma_push_to_set_commute,
    crate::coverage::prepend, crate::coverage::tail,
};

impl<T: Copy, M: Marks<T>> Worklist<T, M> {
    pub closed spec fn ready(self) -> bool {
        if M::STACK { self.marks.active().is_none() }
        else { self.jobs().no_duplicates() && self.marks.active() =~~= Some(self.jobs().to_set()) }
    }
    pub open spec fn used(self, key: Option<T>) -> nat {
        let pending = if let Some(t) = key { self.jobs().to_set().contains(t) as nat } else { self.jobs().len() };
        self.starts(key) + pending
    }

    // A strict change permits one offer. A marked job may absorb it while pending.
    pub open spec fn progress(self, z: Self, submissions: int, changes: int, misses: int) -> bool {
        let count = |p: spec_fn(Event<T>) -> bool| z.count(p) - self.count(p);
        &&& count(|e| e is Submit) == submissions
        &&& count(|e| e is Insert) == changes
        &&& count(|e| e == Event::Poll(None)) == misses
        &&& if M::STACK {
            self.starts(None) <= z.starts(None) && z.used(None) == self.used(None) + changes
        } else {
            forall |k: T| #[trigger] z.used(Some(k)) <= self.used(Some(k)) + changes
        }
    }

    pub open spec fn admitted(self, z: Self, t: Option<T>, submitted: bool) -> bool {
        let start = if submitted { self.trace().push(Event::Submit) } else { self.trace() };
        &&& z.ready() && self.progress(z, submitted as int, t.is_some() as int, 0)
        &&& forall |k| #[trigger] z.starts(k) == self.starts(k)
        &&& z.trace() == if let Some(job) = t { start.push(Event::Insert(job)) } else { start }
        &&& if let Some(job) = t {
            &&& z.jobs() == if M::STACK { seq![job] + self.jobs() }
                else if self.jobs().contains(job) { self.jobs() } else { self.jobs().push(job) }
            &&& z.jobs().to_set() =~= self.jobs().to_set().insert(job)
            &&& z.jobs().to_set().contains(job)
            &&& self.jobs().no_duplicates() && !self.jobs().to_set().contains(job) ==> z.jobs().no_duplicates()
        } else { z.jobs() == self.jobs() }
    }

    pub open spec fn submitted<I, F: Transfer<T, I>>(self, z: Self, a: &F, b: &F, i: I, changed: bool) -> bool {
        exists |c: Change<T>| #[trigger] advanced(a, b, i, c) && changed == !(c is Unchanged)
            && self.admitted(z, if let Change::Forward(job) = c { Some(job) } else { None }, true)
    }

    pub open spec fn served(self, z: Self, out: Option<T>) -> bool {
        &&& z.ready() && self.progress(z, 0, 0, out.is_none() as int)
        &&& z.trace() == self.trace().push(Event::Poll(out))
        &&& forall |k| #[trigger] z.starts(k) == self.starts(k) + (out.is_some() && (k.is_none() || k == out)) as nat
        &&& if let Some(job) = out {
            &&& self.jobs().to_set().contains(job) && !z.jobs().contains(job) && z.jobs().no_duplicates()
            &&& z.jobs().to_set() == self.jobs().to_set().remove(job)
            &&& self.jobs() == seq![job] + z.jobs()
        } else { self.jobs().len() == 0 && z.jobs() == self.jobs() }
    }
}

impl Position {
    pub closed spec fn offset(self) -> usize { self.0 }
}
impl Reads {
    pub closed spec fn positions(self) -> Seq<usize> { self.log@ }
    pub open spec fn traversed(self, start: Seq<usize>, n: nat) -> bool {
        self.positions() =~= start + Seq::new(n, |i: int| i as usize)
    }
}
}
