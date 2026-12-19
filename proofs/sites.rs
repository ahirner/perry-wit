use vstd::std_specs::iter::IteratorSpec;

verus! {
impl<R> Rows<R> {
    pub(crate) closed spec fn rows(&self) -> Seq<R> { (*self.0)@ }
}

impl<R> Pass<R> {
    pub(crate) closed spec fn rows(&self) -> Seq<R> { (*self.rows)@ }
    pub(crate) closed spec fn opened_rows(&self) -> Seq<usize> { self.reads.positions() }
    pub(crate) open spec fn start(self, table: Rows<R>) -> bool {
        self.rows() == table.rows() && self.opened_rows() == seq![]
    }
    #[verifier::prophetic]
    pub(crate) open spec fn can_open<'a, I, F: FnOnce(&'a R) -> I>(self, i: usize, f: F) -> bool where R: 'a {
        i < self.rows().len() ==> f.requires((&self.rows()[i as int],))
    }
    #[verifier::prophetic]
    pub(crate) open spec fn opened<'a, I: Iterator, F: FnOnce(&'a R) -> I, J: Iterator<Item=I::Item>>(
        &self, z: Self, i: usize, f: F, out: Option<J>,
    ) -> bool where R: 'a {
        &&& z.rows() == self.rows()
        &&& crate::work() ==> z.opened_rows() == self.opened_rows().push(i)
        &&& out.is_some() == (i < self.rows().len())
        &&& out matches Some(it) ==> exists |raw: I| #[trigger] f.ensures((&self.rows()[i as int],), raw)
            && it.obeys_prophetic_iter_laws() == raw.obeys_prophetic_iter_laws()
            && it.decrease() == raw.decrease() && it.remaining() == raw.remaining()
    }
}
impl<V> Pass<Vec<V>> {
    pub(crate) open spec fn values(&self, i: usize) -> Seq<V> {
        if i < self.rows().len() { self.rows()[i as int]@ } else { seq![] }
    }
}
}
