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

/// The nearest `name` property if it is data that code cannot replace through an accessor and
/// holds a string.
#[cfg_attr(verus_keep_ghost, verus_spec(label => requires readable(value, name) || !live(value), ensures label == match nearest(value, name, true) { Some((holder, entry)) => if entry.is_text() && !overridden(holder, entry.attributes) { entry.data() } else { None }, None => None }))]
pub(super) fn string_label(value: Json, name: Name) -> Option<Json> {
    if nullish(tag(value)).is_some() {
        return None;
    }
    let (holder, entry) = lookup_holder(value, name, true)?;
    let label = entry.data_value()?;
    if tag(label) == STRING && !is_override(holder, entry.attributes) {
        Some(label)
    } else {
        None
    }
}
