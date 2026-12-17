#[cfg(not(verus_keep_ghost))]
use core::marker::Copy as Order;
#[cfg(not(verus_keep_ghost))]
use core::marker::Copy as Unique;

pub(crate) trait Rank: Order {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=> ensures out==self.ordinal()))]
    fn rank(self) -> u64;
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait Entries<T> {}
#[cfg(not(verus_keep_ghost))]
impl<T, S> Entries<T> for S {}

pub(crate) trait List<T>: Entries<T> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==self.contents()))]
    fn items(&self) -> &[T];

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires index<=old(self).contents().len(),
        ensures final(self).contents()==old(self).contents().insert(index as int,value),
    ))]
    fn insert_at(&mut self, index: usize, value: T);
}

impl<T> List<T> for Vec<T> {
    fn items(&self) -> &[T] {
        self.as_slice()
    }
    fn insert_at(&mut self, index: usize, value: T) {
        self.insert(index, value);
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires ordered(items@),
    ensures match out {
        Ok(i)=>i<items.len() && items@[i as int].ordinal()==rank
            && (forall|j:int|0<=j<i ==> #[trigger] items@[j].ordinal()<rank)
            && (forall|j:int|i<j<items.len() ==> rank<#[trigger] items@[j].ordinal()),
        Err(i)=>i<=items.len() && (forall|j:int|0<=j<i ==> #[trigger] items@[j].ordinal()<rank)
            && (forall|j:int|i<=j<items.len() ==> rank<#[trigger] items@[j].ordinal()),
    },
))]
pub(crate) fn locate<T: Rank>(items: &[T], rank: u64) -> Result<usize, usize> {
    let mut lo = 0;
    let mut hi = items.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo<=hi<=items.len(),ordered(items@),
            forall|i:int| 0<=i<lo ==> #[trigger] items@[i].ordinal()<rank,
            forall|i:int| hi<=i<items.len() ==> rank<#[trigger] items@[i].ordinal(),
        decreases hi-lo,
    ))]
    while lo < hi {
        let middle = lo + (hi - lo) / 2;
        let key = items[middle].rank();
        if key < rank {
            proof! {
                assert forall|i:int| 0<=i<=middle implies #[trigger] items@[i].ordinal()<rank by {
                    assert(items@[middle as int].ordinal()==key);
                }
            }
            lo = middle + 1;
        } else if key > rank {
            proof! {
                assert forall|i:int| middle<=i<items.len() implies rank<#[trigger] items@[i].ordinal() by {
                    assert(items@[middle as int].ordinal()==key);
                }
            }
            hi = middle;
        } else {
            return Ok(middle);
        }
    }
    Err(lo)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires ordered(items@),
    ensures out.is_ok()==items@.contains(value), match out {
        Ok(i)=>registered(items@,items@,value,i),
        Err(i)=>i<=items.len() && registered(items@,items@.insert(i as int,value),value,i),
    },
))]
pub(crate) fn search<T: Rank + Unique>(items: &[T], value: T) -> Result<usize, usize> {
    let rank = value.rank();
    let index = locate(items, rank);
    proof! {
        match index {
            Ok(i)=>found(items@,i,value),
            Err(i)=>positioned(items@,i as int,value),
        }
    }
    index
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires ordered(old(values).contents()),
    ensures registered(old(values).contents(),final(values).contents(),value,out),
))]
pub(crate) fn include<T: Rank + Unique, S: List<T>>(values: &mut S, value: T) -> usize {
    match search(values.items(), value) {
        Ok(i) => i,
        Err(i) => {
            values.insert_at(i, value);
            i
        }
    }
}
