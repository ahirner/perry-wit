/// One position in an ordered traversal. The callee consumes it, including for a miss.
pub struct Position(usize);

impl Position {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.offset()))]
    pub fn index(self) -> usize {
        self.0
    }
}

pub struct Reads {
    #[cfg(verus_keep_ghost)]
    log: Ghost<Seq<usize>>,
}

impl Reads {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures Self::EMPTY.positions() == seq![]))]
    pub const EMPTY: Self = Self {
        #[cfg(verus_keep_ghost)]
        log: verus_exec_expr!(Ghost(Seq::empty())),
    };

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.offset() == index, final(self).positions() == old(self).positions().push(index)))]
    pub fn at(&mut self, index: usize) -> Position {
        proof! { self.log@ = self.log@.push(index); }
        Position(index)
    }
}

/// Keeps the input and its read positions together, so callers cannot bypass a read by indexing.
pub struct ReadSlice<'a, T>(&'a [T], Reads);

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.items() == values@, out.reads().positions() == seq![]))]
pub fn read_slice<T>(values: &[T]) -> ReadSlice<'_, T> {
    ReadSlice(values, Reads::EMPTY)
}

impl<T: Copy> ReadSlice<'_, T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires i < old(self).items().len(),
        ensures final(self).items() == old(self).items(), out == old(self).items()[i as int],
            final(self).reads().positions() == old(self).reads().positions().push(i)))]
    pub fn get(&mut self, i: usize) -> T {
        self.0[self.1.at(i).index()]
    }
}
