use crate::scan::{Position, Scan};
use std::collections::VecDeque;

#[cfg(not(verus_keep_ghost))]
pub trait Address<I> {}
#[cfg(not(verus_keep_ghost))]
impl<I, T> Address<I> for T {}

pub trait Key: Copy + Address<Self::Index> {
    type Index;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=> requires usize::BITS==64,
        ensures out==self.address(), forall|other:Self| #[trigger] other.address()==out ==> other==self,))]
    fn index(self) -> Self::Index;
}

#[cfg(not(verus_keep_ghost))]
pub trait MarkModel<T> {}
#[cfg(not(verus_keep_ghost))]
impl<T, B> MarkModel<T> for B {}

pub trait Marks<T: Key>: MarkModel<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures updated(*old(self),*final(self),index.offset(),true,out),
    ))]
    fn enable(&mut self, index: Position<T::Index>) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures updated(*old(self),*final(self),index.offset(),false,out),
    ))]
    fn disable(&mut self, index: Position<T::Index>) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures forall|r:T| #[trigger] r.address()==index ==> out==self.active().contains(r),
    ))]
    fn marked(&self, index: T::Index) -> bool;
}

/// Coalesce duplicate offers. Waves can cancel entries and reactivate them at
/// the tail. A FIFO consumes one job at a time and never holds cancellations.
pub struct Worklist<T: Key, B, const WAVES: bool> {
    order: VecDeque<T>,
    scheduled: B,
    canceled: usize,
    marks: Scan<T::Index>,
    pushes: Scan,
    pops: Scan,
    restores: Scan,
    submissions: Scan<T>,
}

#[cfg(not(verus_keep_ghost))]
impl<T: Key, B: Marks<T> + Default, const W: bool> Default for Worklist<T, B, W> {
    fn default() -> Self {
        Self::new(B::default())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Key, B: Marks<T>, const W: bool> Worklist<T, B, W> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires scheduled.active().is_empty(),usize::BITS==64,
        ensures out.empty(),
    ))]
    pub fn new(scheduled: B) -> Self {
        proof! { vacant(scheduled.active()); }
        Self {
            scheduled,
            order: VecDeque::new(),
            canceled: 0,
            marks: Scan::new(),
            pushes: Scan::new(),
            pops: Scan::new(),
            restores: Scan::new(),
            submissions: Scan::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires usize::BITS==64,
        ensures old(self).moves(*final(self),1,0,0,0),final(self).order==old(self).order,
            final(self).canceled==old(self).canceled,final(self).scheduled.active()==if on {old(self).scheduled.active().insert(job)} else {old(self).scheduled.active().remove(job)},
            out==(old(self).scheduled.active().contains(job)!=on),
    ))]
    fn set(&mut self, job: T, on: bool) -> bool {
        let index = self.marks.probe(job.index());
        let change = if on {
            self.scheduled.enable(index)
        } else {
            self.scheduled.disable(index)
        };
        proof! { assigned(old(self).scheduled,self.scheduled,job,on,change); }
        change
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(), ensures old(self).enqueued(*final(self),job),
    ))]
    pub fn insert(&mut self, job: T) {
        let job = self.submissions.probe(job).index();
        let fresh = self.set(job, true);
        if fresh {
            self.pushes.push(&mut self.order, job, false);
        }
        proof! { old(self).inserted(*self,job,fresh); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==self.resident()))]
    pub fn slots(&self) -> usize {
        self.order.len()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=> requires self.ready(),ensures out==(self.live().len()==0)))]
    pub fn is_empty(&self) -> bool {
        self.slots() == 0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=> requires self.ready(),ensures out==self.live().contains(job)))]
    pub fn contains(&self, job: T) -> bool {
        self.scheduled.marked(job.index())
    }
}

impl<T: Key, B: Marks<T>> Worklist<T, B, false> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires old(self).ready(), ensures old(self).popped(*final(self),out),
    ))]
    pub(crate) fn pop(&mut self) -> Option<T> {
        let job = self.pops.pop(&mut self.order, false)?;
        self.set(job, false);
        proof! {old(self).removed(*self,job);}
        Some(job)
    }
}

impl<T: Key, B: Marks<T>> Worklist<T, B, true> {
    // Dequeue from the back so the last scheduling position wins.
    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).well(), ensures old(self).packed(*final(self)),
    ))]
    fn pack(&mut self) {
        let mut left = self.order.len();
        proof! {self.begin();}
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant old(self).packing(*self,left as int), decreases left,
        ))]
        while left > 0 {
            proof_decl! { let ghost before=*self; }
            if let Some(job) = self.pops.pop(&mut self.order, true) {
                let active = self.set(job, false);
                if active {
                    self.pushes.push(&mut self.order, job, true);
                }
                proof! {old(self).picked(before,*self,left as int,job,active);}
            }
            left -= 1;
        }
        self.canceled = 0;
        proof! {old(self).finished(*self);}
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(),
        ensures space() ==> final(self).stale()<=final(self).live().len(),
            old(self).canceled_job(*final(self),job),
    ))]
    pub fn cancel(&mut self, job: T) {
        proof! {cleared(self.order@,self.scheduled.active(),job);}
        if self.set(job, false) {
            let entries = self.order.len();
            self.canceled += 1;
            if self.canceled > entries / 2 {
                self.pack();
                let mut i = 0;
                proof! {self.restoring_start();}
                #[cfg_attr(verus_keep_ghost,verus_spec(
                    invariant old(self).restoring(*self,i as int,job), decreases self.order.len()-i,
                ))]
                while i < self.order.len() {
                    let pending = self.restores.queued(&self.order, i);
                    self.set(pending, true);
                    proof! {crate::coverage::prefix(self.order@,i as int);}
                    i += 1;
                }
                proof! {self.restored(i as int);}
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(), ensures old(self).drained(*final(self),final(wave)@),
    ))]
    pub fn drain(&mut self, wave: &mut VecDeque<T>) {
        wave.clear();
        self.pack();
        std::mem::swap(&mut self.order, wave);
        proof! {vacant(self.scheduled.active());}
    }
}
