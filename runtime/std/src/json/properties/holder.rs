use super::{
    read::{local, nullish, prototype},
    *,
};

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures found == if readable(value, name) { nearest(value, name, inherited) } else { None }))]
pub(super) fn lookup_holder(value: Json, name: Name, inherited: bool) -> Option<(Json, Entry)> {
    if !checked(value, Access::Read(name)) {
        return None;
    }
    let mut holder = value;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant nearest(value, name, inherited) == nearest(holder, name, inherited), decreases rank(holder)))]
    while nullish(tag(holder)).is_none() {
        if let Some(entry) = local(holder, name) {
            return Some((holder, entry));
        }
        if !inherited || names_view_element(holder, name) {
            return None;
        }
        holder = prototype(holder);
    }
    None
}
