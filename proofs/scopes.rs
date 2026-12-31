verus! {
broadcast use Seq::<_>::lemma_take_len;
/// A `var` is an error where a block around it declares its name, except as the plain parameter of a `catch` (ECMAScript 14.2.1 and B.3.4).
/// A function is a `var` too if a `var` could replace it and no parameter has its name (B.3.2.1).
impl Declared {
    pub(super) open spec fn permits(self, replaced: Option<usize>) -> bool {
        !(self.by is Lexical) && (self.by is Function ==> replaced == Some(self.block)) && (self.by is Parameter ==> replaced is None)
    }
}
}
