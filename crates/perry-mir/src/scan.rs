/// A position issued for one lookup, including an unsuccessful probe.
pub struct Position(usize);

impl Position {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.offset()))]
    pub fn index(self) -> usize {
        self.0
    }
}

/// Compare corresponding entries of signatures in a candidate set.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub(crate) struct Comparisons {
    pub(crate) rows: Scan,
    pub(crate) fields: Scan,
}

pub struct Scan {
    #[cfg(verus_keep_ghost)]
    trace: Ghost<Seq<usize>>,
}

#[cfg(not(verus_keep_ghost))]
impl Default for Scan {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Scan {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.log()==seq![]))]
    pub fn new() -> Self {
        Self {
            #[cfg(verus_keep_ghost)]
            trace: verus_exec_expr!(Ghost(Seq::empty())),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.offset()==i,old(self).issued(*final(self),i),
    ))]
    pub fn at(&mut self, i: usize) -> Position {
        proof! {self.trace@=self.trace@.push(i); old(self).issue(*self,i);}
        Position(i)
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
}
