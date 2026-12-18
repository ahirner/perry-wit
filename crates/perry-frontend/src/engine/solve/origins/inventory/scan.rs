/// A key issued for one access, including an unsuccessful lookup.
pub(crate) struct Position<K = usize>(K);

impl<K> Position<K> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.offset()))]
    pub(crate) fn index(self) -> K {
        self.0
    }
}

pub(crate) struct Scan<K = usize> {
    #[cfg(verus_keep_ghost)]
    trace: Ghost<Seq<K>>,
    #[cfg(not(verus_keep_ghost))]
    marker: std::marker::PhantomData<fn(K)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<K> Scan<K> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.log()==seq![]))]
    pub(crate) fn new() -> Self {
        Self {
            #[cfg(verus_keep_ghost)]
            trace: verus_exec_expr!(Ghost(Seq::empty())),
            #[cfg(not(verus_keep_ghost))]
            marker: std::marker::PhantomData,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.offset()==key,final(self).log()==old(self).log().push(key),
    ))]
    pub(crate) fn probe(&mut self, key: K) -> Position<K> {
        proof! {self.trace@=self.trace@.push(key);}
        Position(key)
    }
}
