use core::ptr::null_mut;
use perry_rt_sys::json::{
    kind::*,
    member::{ACCESSOR, ENUMERABLE, NATIVE_FIELD},
};

/// A guest graph node. A null pointer represents JavaScript undefined.
pub(crate) type Json = *mut u8;

#[cfg_attr(verus_keep_ghost, verus_spec(returns object(kind)))]
pub(crate) fn is_object(kind: u32) -> bool {
    use perry_rt_sys::json::ValueClass;
    matches!(
        ValueClass::from_tag(kind),
        Some(ValueClass::Object | ValueClass::Function)
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.is_some() == matches!(kind, NULL | ABSENT | UNDEFINED)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns !self.is_accessor()))]
    pub(crate) fn is_data(self) -> bool {
        self.attributes & ACCESSOR == 0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.stack()))]
    pub(super) fn is_error_stack(self) -> bool {
        !self.is_data() && self.attributes & NATIVE_FIELD != 0
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Read {
    Own,
    Data,
    Resolve,
}

impl Read {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns if inherited { Self::Data } else { Self::Own }))]
    pub(crate) fn data(inherited: bool) -> Self {
        if inherited { Self::Data } else { Self::Own }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) trait Model<N> {}
#[cfg(not(verus_keep_ghost))]
impl<N, T> Model<N> for T {}

pub(super) trait Memory<N: Copy>: Model<N> {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.heap().tag)(v)))]
    fn tag(&self, v: Json) -> u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(p => requires (self.heap().tag)(v) == MEMBER, ensures p == (self.heap().payload)(v, write)))]
    fn payload(&self, v: Json, write: bool) -> Json;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.heap().key)(key)))]
    fn key_from(&self, key: Json) -> N;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns ((self.heap().name)(n) == Some(bytes@))))]
    fn named<const L: usize>(&self, n: N, bytes: &[u8; L]) -> bool;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.heap().raw)(v, n)))]
    fn find(&self, v: Json, n: N) -> Option<Entry>;
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == (self.heap().storage)(v), (self.heap().tag)(v) == OBJECT ==> out == v))]
    fn storage(&self, v: Json) -> Json;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.heap().fields)(v)))]
    fn fields(&self, v: Json) -> Json;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.heap().builtin)(v, n)))]
    fn builtin(&self, v: Json, n: N) -> Option<Json>;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.heap().barrier)(v, n)))]
    fn indexed(&self, v: Json, n: N) -> bool;
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.heap().live(v),
        ensures out == (self.heap().link)(v), out matches Some(p) ==> (self.heap().height)(p) < (self.heap().height)(v)))]
    fn link(&self, v: Json) -> Option<Json>;
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.heap().live(v), (self.heap().link)(v).is_none(),
        ensures out == (self.heap().intrinsic)(v), (self.heap().height)(out) < (self.heap().height)(v)))]
    fn intrinsic_parent(&self, v: Json) -> Json;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == self.heap().parent(v),
        self.heap().live(v) ==> (self.heap().height)(out) < (self.heap().height)(v)))]
    fn prototype(&self, v: Json) -> Json {
        if nullish(self.tag(v)).is_some() {
            return null_mut();
        }
        match self.link(v) {
            Some(parent) => parent,
            None => self.intrinsic_parent(v),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures guarded(old(self), final(self), v, n), ok == final(self).heap().live(v)))]
    fn checked(&mut self, v: Json, n: N) -> bool;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.heap().description)(v)))]
    fn description(&self, v: Json) -> Json;
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.heap().stack)(v, entry)))]
    fn error_stack(&self, v: Json, entry: Entry) -> Json;
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures old(self).heap() == final(self).heap(),
        final(self).raised() == old(self).raised().push(Fault::Key(v, write))))]
    fn key_error(&mut self, v: Json, base: &str, write: bool);

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures before_key(old(self), final(self), value, key, write)))]
    fn check_key_base(&mut self, value: Json, key: Json, write: bool) {
        let Some(base) = nullish(self.tag(value)) else {
            return;
        };
        if is_object(self.tag(key)) {
            self.key_error(value, base, write);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.heap().stored(storage, name)))]
    fn stored_entry(&self, storage: Json, name: N) -> Option<Entry> {
        let entry = self.find(storage, name)?;
        if self.tag(entry.slot) == ABSENT {
            None
        } else {
            Some(entry)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.heap().own(value, name)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures guarded(old(self), final(self), value, name),
        out == final(self).heap().nearest(value, name, inherited),
        inherited ==> final(self).heap().history(value, name, out)))]
    #[inline(always)]
    fn lookup_holder(&mut self, value: Json, name: N, inherited: bool) -> Option<(Json, Entry)> {
        #[cfg(verus_keep_ghost)]
        proof! { self.heap().resolution(value, name); }
        if !self.checked(value, name) {
            return None;
        }
        let mut holder = value;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant guarded(old(self), self, value, name),
              self.heap().nearest(value, name, inherited) == self.heap().nearest(holder, name, inherited),
            decreases (self.heap().height)(holder)))]
        while nullish(self.tag(holder)).is_none() {
            if let Some(entry) = self.local(holder, name) {
                return Some((holder, entry));
            }
            if !inherited || self.indexed(holder, name) {
                return None;
            }
            holder = self.prototype(holder);
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == if (self.heap().tag)(slot) == MEMBER {
        (self.heap().payload)(slot, write) } else if write { null_mut() } else { slot }))]
    fn part(&self, slot: Json, write: bool) -> Json {
        if self.tag(slot) == MEMBER {
            self.payload(slot, write)
        } else if write {
            null_mut()
        } else {
            slot
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.heap().value(slot)))]
    fn member_value(&self, slot: Json) -> Json {
        let value = self.part(slot, false);
        if matches!(self.tag(value), ABSENT | UNDEFINED) {
            null_mut()
        } else {
            value
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.heap().accessor(pair, write)))]
    fn accessor(&self, pair: Json, write: bool) -> Json {
        if self.tag(pair) != MEMBER {
            return null_mut();
        }
        self.member_value(self.payload(pair, write))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.heap().data(entry)))]
    fn data_value(&self, entry: Entry) -> Option<Json> {
        if entry.is_data() {
            Some(self.member_value(entry.slot))
        } else {
            None
        }
    }

    /// A miss leaves key conversion, virtual properties and getter calls to ordinary lookup.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.heap().fast(value, key, out)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures resolves(old(self), final(self), value, name, mode, out)))]
    fn read(&mut self, value: Json, name: N, mode: Read) -> Json {
        if self.tag(value) == SYMBOL && self.named(name, b"description") {
            return self.description(value);
        }
        let Some((holder, entry)) = self.lookup_holder(value, name, !matches!(mode, Read::Own))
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures resolves(old(self), final(self), value, (old(self).heap().key)(key),
            if resolve { Read::Resolve } else { Read::Data }, out)))]
    fn property_read(&mut self, value: Json, key: Json, resolve: bool) -> Json {
        let mode = if resolve { Read::Resolve } else { Read::Data };
        self.read(value, self.key_from(key), mode)
    }
}
