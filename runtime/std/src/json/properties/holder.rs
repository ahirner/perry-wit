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
