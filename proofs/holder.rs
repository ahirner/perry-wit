verus! {
pub(super) open spec fn nearest(v: Json, n: Name, inherited: bool) -> Lookup decreases rank(v) {
    if !live(v) { Lookup::Missing }
    else if own(v, n).is_some() { Lookup::Found(v, own(v, n).unwrap()) }
    else if !inherited { Lookup::Missing }
    else if view_element(v, n) { Lookup::InvalidIndex(v) }
    else if rank(parent(v)) >= rank(v) { Lookup::Missing }
    else { nearest(parent(v), n, inherited) }
}
}
