verus! {
impl<V, R> Rows<V, R> {
    pub(crate) closed spec fn rows(&self) -> Seq<Box<[V]>> { (*self.0)@ }
}

impl<V> Rows<V, Reads> {
    pub(crate) closed spec fn opened_rows(&self) -> Seq<usize> { self.1.positions() }
    pub(crate) open spec fn start(self, table: Rows<V>) -> bool {
        self.rows() == table.rows() && self.opened_rows() == seq![]
    }
    pub(crate) open spec fn opened(&self, z: Self, i: usize, out: Option<&[V]>) -> bool {
        &&& z.rows() == self.rows()
        &&& crate::work() ==> z.opened_rows() == self.opened_rows().push(i)
        &&& out.is_some() == (i < self.rows().len())
        &&& out matches Some(row) ==> row@ == self.values(i)
    }
    pub(crate) open spec fn values(&self, i: usize) -> Seq<V> {
        if i < self.rows().len() { (*self.rows()[i as int])@ } else { seq![] }
    }
}
}
