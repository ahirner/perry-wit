verus! {
/// A `var` is an error where a block around it declares its name, except as the plain parameter of
/// a `catch` (ECMAScript 14.2.1 and B.3.4). `declared` holds the declarations of that one name.
pub(super) open spec fn var_allowed(declared: Seq<Declared>) -> bool {
    forall |i: int| 0 <= i < declared.len() ==> !(#[trigger] declared[i].by is Function || declared[i].by is Lexical)
}
/// The declarations that remain if a `var` replaces the functions of `block`.
pub(super) open spec fn replaced(declared: Seq<Declared>, block: usize) -> Seq<Declared> {
    declared.filter(|d: Declared| !(d.depth == block && d.by is Function))
}
/// A function in `block` is a `var` too if a `var` could replace it and no parameter has its name
/// (ECMAScript B.3.2.1).
pub(super) open spec fn also_var(declared: Seq<Declared>, block: usize) -> bool {
    var_allowed(replaced(declared, block)) && forall |i: int| 0 <= i < declared.len() ==> !(#[trigger] declared[i].by is Parameter)
}
}
