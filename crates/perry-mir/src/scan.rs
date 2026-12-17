/// A position issued for one lookup, including an unsuccessful probe.
pub struct Position(usize);

impl Position {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.offset()))]
    pub fn index(self) -> usize {
        self.0
    }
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
}
