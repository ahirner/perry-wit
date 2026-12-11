use crate::json::tag;
use core::{ptr, slice};
use perry_rt_sys::{
    TYPE_ERROR, alloc_shaped, alloc_zeroed,
    ephemeron::{Entry, SHAPE},
    json::{
        FROZEN, NODE_FLAGS, NON_EXTENSIBLE, SEALED,
        kind::{FUNCTION, OBJECT, SYMBOL},
        set_word, word,
    },
    messages::{self, Message},
    object, raise_static,
};

#[repr(C)]
pub(crate) struct Collection {
    buckets: *mut *mut Entry,
    capacity: usize,
    count: usize,
    pub(crate) is_set: bool,
}

fn identity(key: *mut u8) -> Option<*mut u8> {
    (crate::json::is_object(key)
        || !key.is_null() && unsafe { word(key, 0) == SYMBOL && word(key, 12) == 0 })
    .then(|| crate::json::identity(key))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_new() -> *mut Collection {
    new_collection(false)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_set_new() -> *mut Collection {
    new_collection(true)
}

fn new_collection(is_set: bool) -> *mut Collection {
    let result = object!(Collection; buckets);
    unsafe {
        result.write(Collection {
            buckets: ptr::null_mut(),
            capacity: 0,
            count: 0,
            is_set,
        })
    };
    result
}

impl Collection {
    fn bucket(&self, key: *mut u8) -> *mut *mut Entry {
        let hash = (key.addr() >> 3).wrapping_mul(0x9e3779b1);
        unsafe {
            self.buckets
                .add((hash ^ (hash >> 16)) & (self.capacity - 1))
        }
    }

    fn entry(&self, key: *mut u8) -> Option<*mut *mut Entry> {
        if self.capacity == 0 {
            return None;
        }
        let mut link = self.bucket(key);
        unsafe {
            while let Some(entry) = (*link).as_mut() {
                if entry.key == key {
                    return Some(link);
                }
                link = &raw mut entry.next;
            }
        }
        None
    }

    fn resize(&mut self, capacity: usize) {
        let previous = if self.capacity == 0 {
            &[]
        } else {
            unsafe { slice::from_raw_parts(self.buckets, self.capacity) }
        };
        const STRIDE: usize = size_of::<*mut Entry>();
        self.buckets =
            unsafe { alloc_zeroed((capacity * STRIDE) as u32, &[STRIDE as u32, 1, 0]).cast() };
        self.capacity = capacity;
        self.count = 0;
        for &head in previous {
            let mut link = head;
            while let Some(entry) = unsafe { link.as_mut() } {
                link = entry.next;
                if !entry.key.is_null() {
                    let bucket = self.bucket(entry.key);
                    unsafe {
                        entry.next = *bucket;
                        *bucket = entry;
                    }
                    self.count += 1;
                }
            }
        }
    }
}

/// How far `Object.preventExtensions`, `Object.seal` and `Object.freeze` closed an object, in
/// increasing order. Nothing lowers it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Integrity {
    Extensible,
    NonExtensible,
    Sealed,
    Frozen,
}

impl Integrity {
    /// The level that the node flags `flags` record.
    fn of(flags: u32) -> Self {
        if flags & FROZEN != 0 {
            Self::Frozen
        } else if flags & SEALED != 0 {
            Self::Sealed
        } else if flags & NON_EXTENSIBLE != 0 {
            Self::NonExtensible
        } else {
            Self::Extensible
        }
    }

    /// The node flag that records this level.
    fn flag(self) -> u32 {
        match self {
            Self::Extensible => 0,
            Self::NonExtensible => NON_EXTENSIBLE,
            Self::Sealed => SEALED,
            Self::Frozen => FROZEN,
        }
    }
}

// The module owns and roots this table for the lifetime of its Wasm instance. An entry's value
// is the node flag of its key's level, as an address that no allocation has.
static CLOSED: core::sync::atomic::AtomicPtr<Collection> =
    core::sync::atomic::AtomicPtr::new(ptr::null_mut());

/// Raises the integrity level of `value` to the one the node flag `level` records, as
/// `Object.preventExtensions`, `Object.seal` and `Object.freeze` do. An object or function
/// records it in its flags word, and any other object in the module's table `set`. As in V8, the
/// level applies to the other properties of a byte view with elements, its elements stay
/// writable and configurable, and sealing or freezing it then throws.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_set_integrity(set: &mut Collection, value: *mut u8, level: u32) {
    let level = Integrity::of(level);
    if !close_node(value, level) && crate::json::is_object(value) && integrity(value) < level {
        CLOSED.store(set, core::sync::atomic::Ordering::Relaxed);
        std_weak_set(
            set,
            value,
            ptr::without_provenance_mut(level.flag() as usize),
        );
    }
    let refused =
        level >= Integrity::Sealed && crate::json::typed_array_length(value).is_some_and(|n| n > 0);
    if refused {
        let verb: &[u8] = if level == Integrity::Frozen {
            b"freeze"
        } else {
            b"seal"
        };
        let text = crate::runtime::Buffer::join(
            [
                b"Cannot ".as_slice(),
                verb,
                b" array buffer views with elements",
            ],
            b"",
        );
        // SAFETY: UTF-8 parts.
        perry_rt_sys::raise_string(TYPE_ERROR, unsafe { text.into_string() });
    }
}

/// Freezes an `OBJECT` or `FUNCTION` node, and returns whether `value` is one.
pub(crate) fn freeze_node(value: *mut u8) -> bool {
    close_node(value, Integrity::Frozen)
}

/// Raises the level of an `OBJECT` or `FUNCTION` node to `level`, and returns whether `value`
/// is one.
fn close_node(value: *mut u8, level: Integrity) -> bool {
    let flagged = matches!(tag(value), OBJECT | FUNCTION);
    if flagged {
        // SAFETY: a live `OBJECT` or `FUNCTION` node has a flags word.
        unsafe { set_word(value, NODE_FLAGS, word(value, NODE_FLAGS) | level.flag()) };
    }
    flagged
}

/// The level the module's table records for the object `key`.
pub(crate) fn closed(key: *mut u8) -> Integrity {
    unsafe { CLOSED.load(core::sync::atomic::Ordering::Relaxed).as_ref() }
        .and_then(|set| set.entry(key))
        // SAFETY: a table entry is live, and its value holds a level's node flag.
        .map_or(Integrity::Extensible, |entry| {
            Integrity::of(unsafe { (**entry).value }.addr() as u32)
        })
}

/// The integrity level of `value`.
pub(crate) fn integrity(value: *mut u8) -> Integrity {
    match tag(value) {
        // SAFETY: a live `OBJECT` or `FUNCTION` node has a flags word.
        OBJECT | FUNCTION => Integrity::of(unsafe { word(value, NODE_FLAGS) }),
        _ => identity(value).map_or(Integrity::Extensible, closed),
    }
}

pub(super) fn is_frozen(value: *mut u8) -> bool {
    integrity(value) == Integrity::Frozen
}

/// Throw when the integrity level of `object` forbids the first step of a write, worded as Node
/// words it: the write overwrites an existing property, removes one, or adds one.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_check_mutable(object: *mut u8, overwrites: bool, removes: bool) {
    let (least, message) = match (overwrites, removes) {
        (true, _) => (Integrity::Frozen, Message::AssignReadOnly),
        (false, true) => (Integrity::Sealed, Message::DeleteProperty),
        (false, false) => (Integrity::NonExtensible, Message::AddProperty),
    };
    if closed(object) >= least {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(message));
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_has(collection: &Collection, key: *mut u8) -> bool {
    identity(key)
        .and_then(|key| collection.entry(key))
        .is_some()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_get(collection: &Collection, key: *mut u8) -> *mut u8 {
    identity(key)
        .and_then(|key| collection.entry(key))
        .map_or(ptr::null_mut(), |entry| unsafe { (**entry).value })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_set(
    collection: &mut Collection,
    key: *mut u8,
    value: *mut u8,
) -> *mut Collection {
    let Some(key) = identity(key) else {
        if collection.is_set {
            raise_static!(TYPE_ERROR, "Invalid value used in weak set");
        } else {
            raise_static!(TYPE_ERROR, "Invalid value used as weak map key");
        }
        return collection;
    };
    if let Some(slot) = collection.entry(key) {
        unsafe {
            (**slot).value = value;
        }
    } else {
        if collection.count >= collection.capacity {
            collection.resize((collection.capacity * 2).max(8));
        }
        let bucket = collection.bucket(key);
        let entry = unsafe { alloc_shaped(size_of::<Entry>() as u32, &SHAPE).cast::<Entry>() };
        unsafe {
            entry.write(Entry {
                key,
                value,
                next: *bucket,
            });
            *bucket = entry;
        }
        collection.count += 1;
    }
    collection
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_delete(collection: &mut Collection, key: *mut u8) -> bool {
    let Some(slot) = identity(key).and_then(|key| collection.entry(key)) else {
        return false;
    };
    unsafe {
        *slot = (**slot).next;
    }
    collection.count -= 1;
    true
}
