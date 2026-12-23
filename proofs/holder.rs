verus! {
pub(super) open spec fn nearest(v: Json, n: Name, inherited: bool) -> Option<(Json, Entry)> decreases rank(v) {
    if !live(v) { None }
    else if own(v, n).is_some() { Some((v, own(v, n).unwrap())) }
    else if !inherited || view_element(v, n) || rank(parent(v)) >= rank(v) { None }
    else { nearest(parent(v), n, inherited) }
}
}
