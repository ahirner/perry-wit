use vstd::std_specs::iter::IteratorSpec;

verus! {
impl<V> Rows<V> {
    pub(crate) closed spec fn rows(&self) -> Seq<Vec<V>> { (*self.0)@ }
}

impl<V> Pass<V> {
    pub(crate) closed spec fn rows(&self) -> Seq<Vec<V>> { (*self.rows)@ }
    pub(crate) closed spec fn opened_rows(&self) -> Seq<usize> { self.reads.positions() }
    pub(crate) open spec fn start(self, table: Rows<V>) -> bool {
        self.rows() == table.rows() && self.opened_rows() == seq![]
    }
    #[verifier::prophetic]
    pub(crate) open spec fn opened<'a, J: Iterator<Item = &'a V>>(
        &self, z: Self, i: usize, out: Option<J>,
    ) -> bool where V: 'a {
        &&& z.rows() == self.rows()
        &&& crate::work() ==> z.opened_rows() == self.opened_rows().push(i)
        &&& out.is_some() == (i < self.rows().len())
        &&& out matches Some(it) ==> it.obeys_prophetic_iter_laws() && it.decrease().is_some()
            && it.remaining().len() <= usize::MAX
            && it.remaining() == self.values(i).as_ref()
    }
    pub(crate) open spec fn values(&self, i: usize) -> Seq<V> {
        if i < self.rows().len() { self.rows()[i as int]@ } else { seq![] }
    }
}
}
