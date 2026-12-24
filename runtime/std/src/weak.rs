mod finalization;
use crate::json::tag;
use core::ptr;
use perry_rt_sys::{
    TYPE_ERROR, alloc_zeroed,
    ephemeron::{self, Entry},
    json::{
        FROZEN, NODE_FLAGS, NON_EXTENSIBLE, SEALED,
        kind::{FUNCTION, OBJECT},
        new_node, set_word, word,
    },
    messages::{self, Message},
    object, raise_static,
    rows::Storage,
};

/// The trace descriptor of entries that keep their keys alive.
const STRONG_KEYS: &[u32] = &[size_of::<Entry>() as u32, 1, 0];

#[repr(C)]
pub(crate) struct Collection {
    storage: Storage<1>,
    pub(crate) is_set: bool,
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_can_be_held_weakly(key: *mut u8) -> bool {
    crate::json::is_object(key) || crate::json::unregistered_symbol(key)
}

pub(crate) fn identity(key: *mut u8) -> Option<*mut u8> {
    std_can_be_held_weakly(key).then(|| crate::json::identity(key))
}

fn keep_alive(key: *mut u8) {
    let slot = perry_rt_sys::kept_objects();
    if slot.is_null() {
        return;
    }
    // SAFETY: only this task uses the slot. No guest code runs during insertion.
    let kept = unsafe { &mut *rooted_table(slot) };
    if kept.find(key).is_none() {
        kept.insert(key, ptr::null_mut(), |count| {
            // SAFETY: the descriptor covers the key of every entry, and the values are null.
            unsafe { alloc_zeroed((count * size_of::<Entry>()) as u32, STRONG_KEYS).cast() }
        });
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_ref_new(target: *mut u8, invalid_target: *mut u8) -> *mut Entry {
    let Some(key) = identity(target) else {
        perry_rt_sys::raise_string(TYPE_ERROR, invalid_target);
        return ptr::null_mut();
    };
    keep_alive(key);
    // A native value can outlive the particular JSON view passed to the constructor.
    let reference = perry_rt_sys::weak_entries(1);
    // SAFETY: the reference is a fresh entry.
    unsafe { reference.write(Entry { key, value: target }) };
    reference
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_ref_deref(reference: &Entry) -> *mut u8 {
    if !reference.key.is_null() {
        keep_alive(reference.key);
    }
    reference.value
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
    let result = object!(Collection; storage.entries, storage.links);
    unsafe {
        result.write(Collection {
            storage: Storage::EMPTY,
            is_set,
        })
    };
    result
}

unsafe fn rooted_table(slot: *mut *mut u8) -> *mut Collection {
    let slot = slot.cast::<*mut Collection>();
    // SAFETY: the runtime slot is reserved for a table in the current allocation domain.
    unsafe {
        if (*slot).is_null() {
            *slot = std_weak_new();
        }
        *slot
    }
}

/// Move the live rows to new storage with room for as many again.
///
/// # Safety
/// `storage` owns its allocations, and `allocate` returns as many empty entries as asked.
unsafe fn rebuild<const N: usize>(
    storage: &mut Storage<N>,
    allocate: impl FnOnce(usize) -> *mut Entry,
) {
    // SAFETY: both allocations have the sizes that a table of `capacity` rows needs, and no
    // collection happens before `storage` holds them.
    unsafe {
        let used = storage.used;
        let (_, used) = storage.table().rebuild(used, |capacity| {
            *storage = Storage {
                entries: allocate(capacity * N),
                links: alloc_zeroed((2 * capacity * size_of::<u32>()) as u32, &[0, 0]).cast(),
                capacity,
                used: 0,
            };
            storage.table()
        });
        storage.used = used;
    }
}

impl Collection {
    fn find(&self, key: *mut u8) -> Option<(usize, Entry)> {
        if self.storage.capacity == 0 {
            return None;
        }
        // SAFETY: the collection owns its storage.
        let (at, [entry]) = unsafe { self.storage.table() }.find(key)?;
        Some((at, entry))
    }

    fn get(&self, key: *mut u8) -> *mut u8 {
        self.find(key)
            .map_or(ptr::null_mut(), |(_, entry)| entry.value)
    }

    fn insert(&mut self, key: *mut u8, value: *mut u8, allocate: impl FnOnce(usize) -> *mut Entry) {
        // SAFETY: the collection owns its storage, and rebuilding leaves an unused row.
        unsafe {
            if self.storage.used == self.storage.capacity {
                rebuild(&mut self.storage, allocate);
            }
            self.storage
                .table()
                .put(self.storage.used, [Entry { key, value }]);
        }
        self.storage.used += 1;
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

/// Native objects without a property slot share a weak table keyed by their
/// backing allocation. The object held there also carries the integrity flags.
pub(crate) fn graph(key: *mut u8) -> *mut u8 {
    // SAFETY: only native object property graphs use this slot.
    unsafe {
        (*perry_rt_sys::property_table().cast::<*mut Collection>())
            .as_ref()
            .map_or(ptr::null_mut(), |table| table.get(key))
    }
}

pub(crate) fn properties<const CREATE: bool>(value: *mut u8) -> *mut u8 {
    native_properties::<CREATE>(crate::json::identity(value))
}

pub(crate) fn native_properties<const CREATE: bool>(key: *mut u8) -> *mut u8 {
    let prior = graph(key);
    if !CREATE || !prior.is_null() {
        return prior;
    }
    // SAFETY: no guest code runs between the lookup and insertion.
    unsafe {
        let table = rooted_table(perry_rt_sys::property_table());
        let graph = new_node(OBJECT);
        (*table).insert(key, graph, perry_rt_sys::weak_entries);
        graph
    }
}

/// Byte views keep writable indexed elements even after a failed seal or freeze.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_set_integrity(value: *mut u8, level: u32) {
    let level = Integrity::of(level);
    if !close_node(value, level) && crate::json::is_object(value) {
        close_node(properties::<true>(value), level);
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
    flags(graph(key))
}

fn flags(value: *mut u8) -> Integrity {
    if value.is_null() {
        return Integrity::Extensible;
    }
    // SAFETY: an OBJECT or FUNCTION node has a flags word.
    Integrity::of(unsafe { word(value, NODE_FLAGS) })
}

pub(crate) fn integrity(value: *mut u8) -> Integrity {
    match tag(value) {
        OBJECT | FUNCTION => flags(value),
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
    identity(key).and_then(|key| collection.find(key)).is_some()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_get(collection: &Collection, key: *mut u8) -> *mut u8 {
    identity(key).map_or(ptr::null_mut(), |key| collection.get(key))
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
    if let Some((at, _)) = collection.find(key) {
        // SAFETY: the collection owns its storage.
        unsafe { collection.storage.table() }
            .rows
            .set(at, [Entry { key, value }]);
    } else {
        collection.insert(key, value, perry_rt_sys::weak_entries);
    }
    collection
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_delete(collection: &mut Collection, key: *mut u8) -> bool {
    let Some((at, _)) = identity(key).and_then(|key| collection.find(key)) else {
        return false;
    };
    // SAFETY: the collection owns its storage.
    unsafe { collection.storage.table() }
        .rows
        .set(at, ephemeron::vacant());
    true
}
