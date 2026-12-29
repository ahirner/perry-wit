verus! {
#[verifier::prophetic]
pub(crate) open spec fn filled<T, F: Fn() -> T>(a: Seq<T>, i: int, x: T, init: F) -> bool {
    if i < a.len() { x == a[i] } else { init.ensures((), x) }
}
#[verifier::prophetic]
pub(crate) open spec fn extended<T, F: Fn() -> T>(a: Seq<T>, b: Seq<T>, init: F, except: int) -> bool {
    a.len() <= b.len() && forall |i: int| 0 <= i < b.len() && i != except ==> filled(a, i, #[trigger] b[i], init)
}
}
