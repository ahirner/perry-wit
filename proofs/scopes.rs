verus! {
use rule::*;
broadcast use rule::one_by_one;

pub(crate) mod rule {
use super::*;

pub(crate) open spec fn hides(d: Declared) -> bool { d.by is Function || d.by is Lexical }
/// A `var` is an error where a block around it declares its name, except as the plain parameter of
/// a `catch` (ECMAScript 14.2.1 and B.3.4). `declared` holds the declarations of that one name.
pub(crate) open spec fn var_allowed(declared: Seq<Declared>) -> bool {
    forall |i: int| 0 <= i < declared.len() ==> !hides(#[trigger] declared[i])
}
pub(crate) open spec fn own(d: Declared, block: usize) -> bool { d.block == block && d.by is Function }
/// A function in `block` is a `var` too if a `var` could replace it and no parameter has its name
/// (ECMAScript B.3.2.1).
pub(crate) open spec fn also_var(declared: Seq<Declared>, block: usize) -> bool {
    var_allowed(declared.filter(|d: Declared| !own(d, block))) && forall |i: int| 0 <= i < declared.len() ==> !(#[trigger] declared[i].by is Parameter)
}
pub(crate) open spec fn bars(d: Declared, block: usize) -> bool { d.by is Parameter || hides(d) && !own(d, block) }
pub(crate) broadcast proof fn one_by_one(declared: Seq<Declared>, block: usize)
    ensures #[trigger] also_var(declared, block) <==> forall |i: int| 0 <= i < declared.len() ==> !bars(#[trigger] declared[i], block)
{
    let kept = |d: Declared| !own(d, block);
    declared.filter_lemma(kept);
    let rest = declared.filter(kept);
    assert forall |i: int| 0 <= i < declared.len() && kept(#[trigger] declared[i]) implies rest.contains(declared[i]) by {}
    assert forall |i: int| 0 <= i < rest.len() implies declared.contains(#[trigger] rest[i]) by { declared.lemma_filter_contains_rev(kept, rest[i]); }
}
}
}
