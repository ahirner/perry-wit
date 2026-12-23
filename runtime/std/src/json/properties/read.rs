use core::ptr::null_mut;
use perry_rt_sys::json::{
    kind::*,
    member::{ACCESSOR, ENUMERABLE, NATIVE_FIELD},
};

/// A guest graph node. A null pointer represents JavaScript undefined.
pub(crate) type Json = *mut u8;

pub(crate) fn is_object(kind: u32) -> bool {
    use perry_rt_sys::json::ValueClass;
    matches!(
        ValueClass::from_tag(kind),
        Some(ValueClass::Object | ValueClass::Function)
    )
}

pub(crate) fn nullish(kind: u32) -> Option<&'static str> {
    Some(perry_rt_sys::json::Absent::from_json(kind)?.text())
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(super) slot: Json,
    pub(crate) attributes: u32,
}

pub(crate) const ERROR_STACK: u32 = ACCESSOR | NATIVE_FIELD;

impl Entry {
    pub(crate) fn is_data(self) -> bool {
        self.attributes & ACCESSOR == 0
    }

    pub(super) fn is_error_stack(self) -> bool {
        !self.is_data() && self.attributes & NATIVE_FIELD != 0
    }
}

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

#[derive(Clone, Copy)]
pub(crate) enum Read {
    Own,
    Data,
    Resolve,
}

impl Read {
    pub(crate) fn data(inherited: bool) -> Self {
        if inherited { Self::Data } else { Self::Own }
    }
}

pub(super) trait Memory<N: Copy> {
    fn tag(&self, v: Json) -> u32;
    fn payload(&self, v: Json, write: bool) -> Json;
    fn key_from(&self, key: Json) -> N;
    fn named<const L: usize>(&self, n: N, bytes: &[u8; L]) -> bool;
    fn find(&self, v: Json, n: N) -> Option<Entry>;
    fn storage(&self, v: Json) -> Json;
    fn fields(&self, v: Json) -> Json;
    fn builtin(&self, v: Json, n: N) -> Option<Json>;
    fn indexed(&self, v: Json, n: N) -> bool;
    fn link(&self, v: Json) -> Option<Json>;
    fn intrinsic_parent(&self, v: Json) -> Json;

    fn prototype(&self, v: Json) -> Json {
        if nullish(self.tag(v)).is_some() {
            return null_mut();
        }
        match self.link(v) {
            Some(parent) => parent,
            None => self.intrinsic_parent(v),
        }
    }

    fn checked(&mut self, v: Json, n: N) -> bool;
    fn description(&self, v: Json) -> Json;
    fn error_stack(&self, v: Json, entry: Entry) -> Json;
    fn key_error(&mut self, v: Json, base: &str, write: bool);

    fn check_key_base(&mut self, value: Json, key: Json, write: bool) {
        let Some(base) = nullish(self.tag(value)) else {
            return;
        };
        if is_object(self.tag(key)) {
            self.key_error(value, base, write);
        }
    }

    fn stored_entry(&self, storage: Json, name: N) -> Option<Entry> {
        let entry = self.find(storage, name)?;
        if self.tag(entry.slot) == ABSENT {
            None
        } else {
            Some(entry)
        }
    }

    fn local(&self, value: Json, name: N) -> Option<Entry> {
        let kind = self.tag(value);
        let metadata = kind == FUNCTION
            && (self.named(name, b"length")
                || self.named(name, b"name")
                || self.named(name, b"prototype"));
        let storage = if metadata {
            self.fields(value)
        } else {
            self.storage(value)
        };
        let mut attributes = ENUMERABLE;
        if let Some(entry) = self.stored_entry(storage, name) {
            if !matches!(kind, VIEW | ARRAY)
                || !entry.is_data()
                || entry.attributes & NATIVE_FIELD == 0
            {
                return Some(entry);
            }
            attributes = entry.attributes;
        }
        let slot = self.builtin(value, name)?;
        Some(Entry { slot, attributes })
    }

    #[inline(always)]
    fn lookup_holder(&mut self, value: Json, name: N, inherited: bool) -> Lookup {
        if !self.checked(value, name) {
            return Lookup::Missing;
        }
        let mut holder = value;
        while nullish(self.tag(holder)).is_none() {
            if let Some(entry) = self.local(holder, name) {
                return Lookup::Found(holder, entry);
            }
            if !inherited {
                break;
            }
            if self.indexed(holder, name) {
                return Lookup::InvalidIndex(holder);
            }
            holder = self.prototype(holder);
        }
        Lookup::Missing
    }

    fn part(&self, slot: Json, write: bool) -> Json {
        if self.tag(slot) == MEMBER {
            self.payload(slot, write)
        } else if write {
            null_mut()
        } else {
            slot
        }
    }

    fn member_value(&self, slot: Json) -> Json {
        let value = self.part(slot, false);
        if matches!(self.tag(value), ABSENT | UNDEFINED) {
            null_mut()
        } else {
            value
        }
    }

    fn accessor(&self, pair: Json, write: bool) -> Json {
        if self.tag(pair) != MEMBER {
            return null_mut();
        }
        self.member_value(self.payload(pair, write))
    }

    fn data_value(&self, entry: Entry) -> Option<Json> {
        if entry.is_data() {
            Some(self.member_value(entry.slot))
        } else {
            None
        }
    }

    /// A miss leaves key conversion, virtual properties and getter calls to ordinary lookup.
    fn own_data(&self, value: Json, key: Json) -> Json {
        if self.tag(value) != OBJECT || !matches!(self.tag(key), STRING | SYMBOL) {
            return null_mut();
        }
        let Some(entry) = self.stored_entry(value, self.key_from(key)) else {
            return null_mut();
        };
        self.data_value(entry).unwrap_or(null_mut())
    }

    // Specialize own-only reads without linking prototype traversal.
    #[inline(always)]
    fn read(&mut self, value: Json, name: N, mode: Read) -> Json {
        if self.tag(value) == SYMBOL && self.named(name, b"description") {
            return self.description(value);
        }
        let Lookup::Found(holder, entry) =
            self.lookup_holder(value, name, !matches!(mode, Read::Own))
        else {
            return null_mut();
        };
        if let Some(data) = self.data_value(entry) {
            data
        } else if entry.is_error_stack() {
            self.error_stack(holder, entry)
        } else if matches!(mode, Read::Resolve) && self.accessor(entry.slot, false).addr() != 0 {
            entry.slot
        } else {
            null_mut()
        }
    }

    fn property_read(&mut self, value: Json, key: Json, resolve: bool) -> Json {
        let mode = if resolve { Read::Resolve } else { Read::Data };
        self.read(value, self.key_from(key), mode)
    }
}
