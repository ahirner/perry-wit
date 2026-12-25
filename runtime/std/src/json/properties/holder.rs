use super::{
    read::{local, nullish, prototype},
    *,
};

pub(super) enum Lookup {
    Found(Json, Entry),
    InvalidIndex(Json),
    Missing,
}

impl Lookup {
    pub(super) fn entry(self) -> Option<Entry> {
        match self {
            Self::Found(_, entry) => Some(entry),
            _ => None,
        }
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures found == if readable(value, name) { nearest(value, name, inherited) } else { Lookup::Missing }))]
pub(super) fn lookup_holder(value: Json, name: Name, inherited: bool) -> Lookup {
    if !checked(value, Access::Read(name)) {
        return Lookup::Missing;
    }
    let mut holder = value;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant nearest(value, name, inherited) == nearest(holder, name, inherited), decreases rank(holder)))]
    while nullish(tag(holder)).is_none() {
        if let Some(entry) = local(holder, name) {
            return Lookup::Found(holder, entry);
        }
        if !inherited {
            return Lookup::Missing;
        }
        if names_view_element(holder, name) {
            return Lookup::InvalidIndex(holder);
        }
        holder = prototype(holder);
    }
    Lookup::Missing
}

/// The nearest `name` property if it is data that code cannot replace through an accessor and
/// holds a string.
#[cfg_attr(verus_keep_ghost, verus_spec(label => requires readable(value, name) || !live(value), ensures label == match nearest(value, name, true) { Lookup::Found(holder, entry) => if entry.is_text() && !overridden(holder, entry.attributes) { entry.data() } else { None }, _ => None }))]
pub(super) fn string_label(value: Json, name: Name) -> Option<Json> {
    if nullish(tag(value)).is_some() {
        return None;
    }
    let Lookup::Found(holder, entry) = lookup_holder(value, name, true) else {
        return None;
    };
    let label = entry.data_value()?;
    if tag(label) == STRING && !is_override(holder, entry.attributes) {
        Some(label)
    } else {
        None
    }
}
