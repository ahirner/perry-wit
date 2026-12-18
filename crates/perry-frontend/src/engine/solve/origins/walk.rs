use super::Members;
#[cfg(not(verus_keep_ghost))]
pub(super) use super::sets::Sets;
#[cfg(not(verus_keep_ghost))]
use super::{OriginId, OriginNode, OriginSetId, OriginWord};
use perry_mir::scan::Scan;
struct Window {
    at: usize,
    end: usize,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires sets.universe().valid(), sets.universe().contains_key(id), start<=sets.universe().words(id).len(),
    ensures sets.universe().window(id,start as nat,out),
))]
#[inline]
fn window<S: Sets>(sets: &S, id: OriginSetId, start: usize) -> Window {
    let mut key = id;
    let mut offset = start;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant sets.universe().descended(id,start as nat,key,offset as nat),
        decreases sets.universe().height(key),
    ))]
    loop {
        match sets.node(key) {
            OriginNode::Words { start: at, end } => {
                let block = Window {
                    at: at + offset,
                    end,
                };
                proof! {sets.universe().found(id,start as nat,key,offset as nat,block);}
                return block;
            }
            OriginNode::Fork { left, right, .. } => {
                proof! {assert(sets.universe().contains_key(left));}
                let width = sets.node(left).len();
                proof! {sets.universe().descend(id,start as nat,key,offset as nat,left,right,width);}
                if offset < width {
                    key = left;
                } else {
                    key = right;
                    offset -= width;
                }
            }
        }
    }
}

pub(super) struct Walk {
    active: OriginWord,
    rest: Option<OriginSetId>,
    span: Window,
    horizon: usize,
    loads: Scan,
    #[cfg(test)]
    pub(super) probes: usize,
}

impl Members {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures forall|u:Universe| #[trigger] canonical(u,self) ==> out.starts(u,self),
    ))]
    #[inline]
    pub(super) fn walk(self) -> Walk {
        let (active, rest) = match self {
            Self::One(id) => (OriginWord::one(id), None),
            Self::Empty => (OriginWord::empty(), None),
            Self::Set(id) => (OriginWord::empty(), Some(id)),
        };
        Walk {
            active,
            rest,
            span: Window { at: 0, end: 0 },
            horizon: 0,
            loads: Scan::new(),
            #[cfg(test)]
            probes: 0,
        }
    }
}

impl Walk {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.probes()==self.probes()))]
    pub(super) fn into_loads(self) -> Scan {
        self.loads
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(sets.universe()),
        ensures old(self).took(*final(self),sets.universe(),out),
    ))]
    #[inline]
    pub(super) fn next<S: Sets>(&mut self, sets: &S) -> Option<OriginId> {
        if !self.present(sets) {
            return None;
        }
        self.active.pop()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(sets.universe()),
        ensures old(self).prepared(*final(self),sets.universe(),out),
    ))]
    #[inline]
    fn present<S: Sets>(&mut self, sets: &S) -> bool {
        if !self.active.is_empty() {
            return true;
        }
        if !self.load(sets) {
            return false;
        }
        proof! {old(self).carry(*self,sets.universe());}
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(sets.universe()),
        ensures old(self).shifted(*final(self),sets.universe(),out),
    ))]
    #[inline]
    fn load<S: Sets>(&mut self, sets: &S) -> bool {
        #[cfg(test)]
        {
            self.probes += 1;
        }
        if self.span.at == self.span.end {
            if let Some(id) = self.rest {
                self.span = window(sets, id, self.horizon);
            }
            if self.span.at == self.span.end {
                self.loads.at(self.horizon);
                return false;
            }
            self.horizon += self.span.end - self.span.at;
        }
        proof! {old(self).refilled(*self,sets.universe());}
        self.active = *self.loads.read(sets.pool(), self.span.at);
        self.span.at += 1;
        proof! {old(self).consumed(*self,sets.universe());}
        true
    }
}

impl Walk {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(sets.universe()),old(prior).ready(sets.universe()),
        ensures old(self).advanced(*old(prior),*final(self),*final(prior),sets.universe(),out),
    ))]
    pub(super) fn addition<S: Sets>(&mut self, prior: &mut Self, sets: &S) -> Option<OriginId> {
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant old(self).pending(*old(prior),*self,*prior,sets.universe()),
                    crate::coverage::costed() ==> old(prior).prior_reads(*prior,sets.universe()),
            decreases self.scans(sets.universe()),self.active.remaining(),
        ))]
        loop {
            proof_decl! { let ghost start=*self; }
            if !self.present(sets) {
                return None;
            }
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant old(self).pending(*old(prior),*self,*prior,sets.universe()),
                    crate::coverage::costed() ==> old(prior).prior_reads(*prior,sets.universe()),
                    self.active.remaining()>0,
                    self.scans(sets.universe())<=start.scans(sets.universe()),
                    start.active.remaining()>0 || self.scans(sets.universe())<start.scans(sets.universe()),
                ensures prior.scans(sets.universe())==0 || (prior.active.remaining()>0 && prior.active.block()>=self.active.block()),
                decreases prior.scans(sets.universe()),
            ))]
            while prior.rest.is_some() && prior.active.behind(self.active) {
                proof_decl! { let ghost prev=*prior; }
                if !prior.load(sets) {
                    prior.rest = None;
                    prior.horizon = 0;
                    break;
                }
                proof! {prev.carry(*prior,sets.universe());}
            }
            self.active.exclude(prior.active);
            if let Some(id) = self.active.pop() {
                return Some(id);
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Difference {
    pub(super) current: Members,
    pub(super) prior: Members,
}

pub(super) enum Step {
    Done,
    Scan,
    Split(Difference, Difference),
}

#[derive(Clone, Copy)]
struct Fork {
    id: OriginSetId,
    pivot: u32,
    left: OriginSetId,
    right: OriginSetId,
}

impl Members {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires within(sets.universe(),self,RADIX_HEIGHT),
        ensures match out {None=>width(sets.universe(),self)<=LEAF_WORDS,
            Some(f)=>self==Members::Set(f.id) && f.in_tree(sets.universe())},
    ))]
    fn fork<S: Sets>(self, sets: &S) -> Option<Fork> {
        let Self::Set(id) = self else {
            return None;
        };
        match sets.node(id) {
            OriginNode::Fork {
                left, right, pivot, ..
            } => Some(Fork {
                id,
                left,
                right,
                pivot,
            }),
            OriginNode::Words { .. } => None,
        }
    }
}

impl Fork {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.pivot.trailing_zeros()<=bit<RADIX_HEIGHT,
        ensures self.pivot.trailing_zeros()==bit ==> out.0!=Members::Empty && out.1!=Members::Empty,
            forall|u:Universe| #[trigger] self.in_tree(u) ==>
                partitioned(u,Members::Set(self.id),(bit+1) as u32,out.0,out.1),
    ))]
    fn halves(self, bit: u32) -> (Members, Members) {
        proof! {
            assert forall|u:Universe| #[trigger] self.in_tree(u) implies
                self.bisected(u,(bit+1) as u32) by {u.bisect(self.id,self.left,self.right,self.pivot,(bit+1) as u32);}
        }
        if self.pivot.trailing_zeros() == bit {
            (Members::Set(self.left), Members::Set(self.right))
        } else if self.pivot & (1 << bit) == 0 {
            (Members::Set(self.id), Members::Empty)
        } else {
            (Members::Empty, Members::Set(self.id))
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires sets.universe().valid(), sets.universe().contains_key(id),
    ensures out==(sets.universe().items(id)==set![single]),
        crate::coverage::costed() ==> final(checks).probes()==old(checks).probes()+(sets.universe().words(id).len()==1) as nat,
))]
fn singleton<S: Sets>(sets: &S, id: OriginSetId, single: OriginId, checks: &mut Scan) -> bool {
    let word = OriginWord::one(single);
    proof! {one_block(sets.universe(),id,single,word);}
    let OriginNode::Words { start, end } = sets.node(id) else {
        return false;
    };
    end - start == 1 && *checks.read(sets.pool(), start) == word
}

impl Difference {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.legal(sets.universe(),RADIX_HEIGHT),
        ensures self.planned(sets.universe(),self.rank(sets.universe()),out),
            crate::coverage::costed() ==> final(checks).probes()==old(checks).probes()+self.comparison(sets.universe()),
    ))]
    pub(super) fn partition<S: Sets>(self, sets: &S, checks: &mut Scan) -> Step {
        if self.current == self.prior || self.current == Members::Empty {
            return Step::Done;
        }
        match (self.current, self.prior) {
            (Members::One(x), Members::Set(k)) | (Members::Set(k), Members::One(x)) => {
                if singleton(sets, k, x, checks) {
                    return Step::Done;
                }
            }
            (Members::Set(_), Members::Set(_)) => {
                if let (Some(new), Some(old)) = (self.current.fork(sets), self.prior.fork(sets)) {
                    let bit = new.pivot.trailing_zeros().max(old.pivot.trailing_zeros());
                    let (a, b) = new.halves(bit);
                    let (p, q) = old.halves(bit);
                    let left = Self {
                        current: a,
                        prior: p,
                    };
                    let right = Self {
                        current: b,
                        prior: q,
                    };
                    proof! {self.split(sets.universe(),self.rank(sets.universe()),(bit+1) as u32,left,right);}
                    return Step::Split(left, right);
                }
            }
            _ => {}
        }
        proof! {self.small(sets.universe(),self.rank(sets.universe()));}
        Step::Scan
    }
}
