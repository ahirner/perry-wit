use std::collections::VecDeque;

/// A key issued for one access, including an unsuccessful lookup.
pub struct Position<K = usize>(K);

impl<K> Position<K> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.offset()))]
    pub fn index(self) -> K {
        self.0
    }
}

/// Compare corresponding entries of signatures in a candidate set.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub(crate) struct Comparisons {
    pub(crate) rows: Scan,
    pub(crate) fields: Scan,
}

pub struct Scan<K = usize> {
    #[cfg(verus_keep_ghost)]
    trace: Ghost<Seq<K>>,
    #[cfg(not(verus_keep_ghost))]
    marker: std::marker::PhantomData<fn(K)>,
}

#[cfg(not(verus_keep_ghost))]
impl<K> Default for Scan<K> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<K> Scan<K> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.log()==seq![]))]
    pub fn new() -> Self {
        Self {
            #[cfg(verus_keep_ghost)]
            trace: verus_exec_expr!(Ghost(Seq::empty())),
            #[cfg(not(verus_keep_ghost))]
            marker: std::marker::PhantomData,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.log()==self.log()+_tail.log()))]
    pub fn then(self, _tail: Self) -> Self {
        Self {
            #[cfg(verus_keep_ghost)]
            trace: verus_exec_expr!(Ghost(self.log() + _tail.log())),
            #[cfg(not(verus_keep_ghost))]
            marker: std::marker::PhantomData,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.offset()==key,final(self).log()==old(self).log().push(key),
    ))]
    pub fn probe(&mut self, key: K) -> Position<K> {
        proof! {self.trace@=self.trace@.push(key);}
        Position(key)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Scan<()> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.offset()==value,final(self).probes()==old(self).probes()+1,
    ))]
    pub fn borrow<'a, T>(&mut self, value: &'a T) -> Position<&'a T> {
        self.probe(());
        Position(value)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Scan {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.offset()==i,old(self).issued(*final(self),i),
    ))]
    pub fn at(&mut self, i: usize) -> Position {
        let position = self.probe(i);
        proof! {old(self).issue(*self,i);}
        position
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures out==values.len(),old(self).issued(*final(self),out),
    ))]
    pub(crate) fn extent<T>(&mut self, values: &[T]) -> usize {
        self.at(values.len()).index()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires i<values.len(),
        ensures *out==values@[i as int],old(self).issued(*final(self),i),
    ))]
    pub(crate) fn read<'a, T>(&mut self, values: &'a [T], i: usize) -> &'a T {
        &values[self.at(i).index()]
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires i<left.len(),i<right.len(),
        ensures out==(left@[i as int],right@[i as int]),old(self).issued(*final(self),i),
    ))]
    pub(crate) fn pair<T: Copy>(&mut self, left: &[T], right: &[T], i: usize) -> (T, T) {
        let j = self.at(i).index();
        (left[j], right[j])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires i<queue.len(),
        ensures out==queue@[i as int],old(self).issued(*final(self),i),
    ))]
    pub(crate) fn queued<T: Copy>(&mut self, queue: &VecDeque<T>, i: usize) -> T {
        queue[self.at(i).index()]
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures old(self).issued(*final(self),old(queue).len()),
            if old(queue)@.len()==0 {out.is_none() && *final(queue)==*old(queue)}
            else if back {out==Some(old(queue)@.last()) && final(queue)@==old(queue)@.drop_last()}
            else {out==Some(old(queue)@[0]) && final(queue)@==old(queue)@.skip(1)},
    ))]
    pub(crate) fn pop<T>(&mut self, queue: &mut VecDeque<T>, back: bool) -> Option<T> {
        if self.at(queue.len()).index() == 0 {
            None
        } else if back {
            queue.pop_back()
        } else {
            queue.pop_front()
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).probes()==old(self).probes()+1,
            final(queue)@==if front {seq![item]+old(queue)@} else {old(queue)@.push(item)},
    ))]
    pub(crate) fn push<T>(&mut self, queue: &mut VecDeque<T>, item: T, front: bool) {
        self.at(if front { 0 } else { queue.len() });
        if front {
            queue.push_front(item);
        } else {
            queue.push_back(item);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures final(self).probes()==old(self).probes()+1,
            if old(stack)@.len()==0 {out.is_none() && *final(stack)==*old(stack)}
            else {out==Some(old(stack)@.last()) && final(stack)@==old(stack)@.drop_last()},
    ))]
    pub fn pop_last<T>(&mut self, stack: &mut Vec<T>) -> Option<T> {
        if self.at(stack.len()).index() == 0 {
            None
        } else {
            stack.pop()
        }
    }
}
