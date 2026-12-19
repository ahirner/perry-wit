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
    pub(crate) open spec fn opened<'a, J: Iterator>(
        &self, z: Self, i: usize, out: Option<J>,
    ) -> bool where R: 'a, &'a R: IntoIterator<Item = J::Item> {
        let open = <&'a R as IntoIterator>::into_iter;
        &&& z.rows() == self.rows()
        &&& crate::work() ==> z.opened_rows() == self.opened_rows().push(i)
        &&& out.is_some() == (i < self.rows().len())
        &&& out matches Some(it) ==> exists |raw: <&'a R as IntoIterator>::IntoIter|
            #[trigger] open.ensures((&self.rows()[i as int],), raw)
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
