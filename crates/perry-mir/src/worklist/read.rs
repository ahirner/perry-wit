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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Reads {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.positions() == seq![]))]
    fn default() -> Self {
        Self {
            #[cfg(verus_keep_ghost)]
            log: verus_exec_expr!(Ghost(Seq::empty())),
        }
    }
}

impl Reads {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.offset() == index, final(self).positions() == old(self).positions().push(index),
    ))]
    pub fn at(&mut self, index: usize) -> Position {
        proof! { self.log@ = self.log@.push(index); }
        Position(index)
    }
}
