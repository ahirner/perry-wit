verus! {
broadcast use Seq::<_>::lemma_take_len;
/// A `var` is an error where a block around it declares its name, except as the plain parameter of a `catch` (ECMAScript 14.2.1 and B.3.4).
/// A function is a `var` too if a `var` could replace it and no parameter has its name (B.3.2.1).
pub(super) open spec fn var_allowed(declared: Seq<Declared>, replaced: Option<usize>) -> bool {
    forall |i: int| 0 <= i < declared.len() ==> {
        let d = #[trigger] declared[i];
        !(d.by is Lexical) && (d.by is Function ==> replaced == Some(d.block)) && (d.by is Parameter ==> replaced is None)
    }
}
}
