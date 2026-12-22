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

pub ghost enum Event<T> { Submit, Insert(T), Poll(Option<T>) }

impl<T, S, const MARKS: usize> Worklist<T, S, MARKS> {
    pub closed spec fn jobs(self) -> Seq<T> { self.pending@ }
    pub closed spec fn trace(self) -> Seq<Event<T>> { self.events@ }
    pub closed spec fn starts(self, key: Option<T>) -> nat {
        self.trace().filter(|e| e matches Event::Poll(Some(t)) && (key.is_none() || key == Some(t))).len()
    }
    pub open spec fn empty(self) -> bool {
        &&& self.jobs() == seq![] && self.trace() == seq![]
        &&& forall |k| #[trigger] self.starts(k) == 0
    }
}

broadcast use {
    vstd::seq_lib::lemma_seq_skip_contains,
    Seq::<_>::lemma_filter_push,
    vstd::seq_lib::lemma_seq_concat_contains_all_elements, vstd::seq_lib::lemma_seq_contains_after_push,
};

impl<T: Copy + Eq + Hash, S: BuildHasher + Default, const MARKS: usize> Worklist<T, S, MARKS> {
    pub open spec fn lawful() -> bool {
        MARKS > 0 ==> obeys_key_model::<T>() && vstd::laws_eq::obeys_concrete_eq::<T>() && builds_valid_hashers::<S>()
    }
    pub closed spec fn ready(self) -> bool {
        MARKS == 0 || (MARKS == 1 && hash_set_inv(&self.marks[0]) &&
            self.jobs().no_duplicates() && self.marks[0]@ =~= self.jobs().to_set())
    }
    pub open spec fn usable(self) -> bool { self.ready() && Self::lawful() }
    pub open spec fn used(self, key: Option<T>) -> nat {
        let pending = if let Some(t) = key { self.jobs().to_set().contains(t) as nat } else { self.jobs().len() };
        self.starts(key) + pending
    }

    // A strict change permits one offer. A marked job may absorb it while pending.
    pub open spec fn progress(self, z: Self, submissions: int, changes: int, misses: int) -> bool {
        let count = |p: spec_fn(Event<T>) -> bool| z.trace().filter(p).len() - self.trace().filter(p).len();
        &&& count(|e| e is Submit) == submissions
        &&& count(|e| e is Insert) == changes
        &&& count(|e| e == Event::Poll(None)) == misses
        &&& if MARKS == 0 {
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
            &&& z.jobs() == if MARKS == 0 { seq![job] + self.jobs() } else { crate::coverage::add(self.jobs(), job) }
            &&& z.jobs().to_set() =~= self.jobs().to_set().insert(job) && z.jobs().to_set().contains(job)
            &&& self.jobs().no_duplicates() && !self.jobs().to_set().contains(job) ==> z.jobs().no_duplicates()
        } else { z.jobs() == self.jobs() }
    }

    pub open spec fn submitted<I, F: Transfer<T, I>>(self, z: Self, a: &F, b: &F, i: I, c: Change<T>) -> bool {
        advanced(a, b, i, c)
            && self.admitted(z, if let Change::Forward(job) = c { Some(job) } else { None }, true)
    }

    pub open spec fn served(self, z: Self, out: Option<T>) -> bool {
        &&& z.ready() && self.progress(z, 0, 0, out.is_none() as int)
        &&& forall |k| #[trigger] z.starts(k) == self.starts(k) + (out.is_some() && (k.is_none() || k == out)) as nat
        &&& z.trace() == self.trace().push(Event::Poll(out))
        &&& if let Some(job) = out {
            &&& self.jobs().to_set().contains(job) && !z.jobs().contains(job) && z.jobs().no_duplicates()
            &&& z.jobs().to_set() =~= self.jobs().to_set().remove(job)
            &&& self.jobs() =~= seq![job] + z.jobs()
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
impl<T> ReadSlice<'_, T> {
    pub closed spec fn items(self) -> Seq<T> { self.0@ }
    pub closed spec fn reads(self) -> Reads { self.1 }
}
}
