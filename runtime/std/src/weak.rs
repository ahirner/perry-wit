use core::{ptr, slice};
use perry_rt_sys::{
    TYPE_ERROR, alloc_shaped,
    ephemeron::{Entry, SHAPE},
    json::{kind::SYMBOL, word},
    object, raise_static,
};

#[repr(C)]
pub(crate) struct Collection {
    buckets: *mut *mut Entry,
    capacity: usize,
    count: usize,
}

fn identity(key: *mut u8) -> Option<*mut u8> {
    (crate::json::is_object(key)
        || !key.is_null() && unsafe { word(key, 0) == SYMBOL && word(key, 12) == 0 })
    .then(|| crate::json::identity(key))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_weak_new() -> *mut Collection {
    let result = object!(Collection; buckets);
    unsafe {
        result.write(Collection {
            buckets: ptr::null_mut(),
            capacity: 0,
            count: 0,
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
            unsafe { alloc_shaped((capacity * STRIDE) as u32, &[STRIDE as u32, 1, 0]).cast() };
        unsafe { ptr::write_bytes(self.buckets, 0, capacity) };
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

// The module owns and roots this table for the lifetime of its Wasm instance.
static FROZEN: core::sync::atomic::AtomicPtr<Collection> =
    core::sync::atomic::AtomicPtr::new(ptr::null_mut());

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_freeze(set: &mut Collection, value: *mut u8) {
    if crate::json::is_object(value) {
        FROZEN.store(set, core::sync::atomic::Ordering::Relaxed);
        std_weak_set(set, value, ptr::null_mut());
    }
}

fn frozen(key: *mut u8) -> bool {
    unsafe { FROZEN.load(core::sync::atomic::Ordering::Relaxed).as_ref() }
        .is_some_and(|set| set.entry(key).is_some())
}

pub(super) fn is_frozen(value: *mut u8) -> bool {
    identity(value).is_some_and(frozen)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_check_mutable(object: *mut u8) {
    if frozen(object) {
        raise_static!(TYPE_ERROR, "Cannot modify a frozen object");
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
        raise_static!(TYPE_ERROR, "Invalid weak collection key");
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
