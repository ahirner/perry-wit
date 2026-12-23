use super::{alloc_pointers, identity as weak_identity};
use crate::json::identity;
use core::ptr;
use perry_rt_sys::{
    ephemeron::{Entry, Finalizers},
    finalizers,
    json::object as array,
    weak_entry,
};

#[repr(C)]
pub(super) struct Registry {
    callback: *mut u8,
    // The ephemeron maps this registry to its cells, so even a holding that points
    // back to the registry cannot keep an otherwise unreachable registry alive.
    registrations: *mut Entry,
}

#[repr(C)]
struct Cell {
    registry: *mut Registry,
    target: *mut Entry,
    token: *mut Entry,
    held: *mut u8,
    next: *mut u8,
}

fn weak_key(key: *mut u8) -> *mut Entry {
    weak_entry(Entry {
        key,
        value: ptr::null_mut(),
        next: ptr::null_mut(),
    })
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_new(callback: *mut u8) -> *mut Registry {
    // SAFETY: both fields are traced pointers.
    unsafe {
        alloc_pointers(Registry {
            callback,
            registrations: ptr::null_mut(),
        })
    }
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_register(
    registry: *mut Registry,
    target: *mut u8,
    held: *mut u8,
    token: *mut u8,
) {
    let key = identity(target);
    let target = weak_key(key);
    let token = match weak_identity(token) {
        Some(token) if token == key => target,
        Some(token) => weak_key(token),
        None => ptr::null_mut(),
    };
    // SAFETY: the built-in checked the receiver and both keys. The cell contains
    // only traced pointers. No guest code runs while linking it.
    unsafe {
        if (*registry).registrations.is_null() {
            let entry = weak_key(registry.cast());
            if let Some(queue) = finalizers().as_mut() {
                (*entry).next = queue.registries;
                queue.registries = entry;
            }
            (*registry).registrations = entry;
        }
        let entry = &mut *(*registry).registrations;
        entry.value = alloc_pointers(Cell {
            registry,
            target,
            token,
            held,
            next: entry.value,
        })
        .cast();
    }
}

fn remove_token(mut link: &mut *mut u8, registry: *mut Registry, key: *mut u8) -> bool {
    let mut removed = false;
    // SAFETY: this list and each cell's token entry are live throughout the traversal.
    unsafe {
        while let Some(cell) = (*link).cast::<Cell>().as_mut() {
            if cell.registry == registry
                && cell.token.as_ref().is_some_and(|entry| entry.key == key)
            {
                *link = cell.next;
                removed = true;
            } else {
                link = &mut cell.next;
            }
        }
    }
    removed
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_unregister(
    registry: *mut Registry,
    token: *mut u8,
) -> bool {
    let key = identity(token);
    // SAFETY: the registry's cells and the detached batch are disjoint.
    unsafe {
        let removed = (*registry)
            .registrations
            .as_mut()
            .is_some_and(|entry| remove_token(&mut entry.value, registry, key));
        let cancelled = finalizers()
            .as_mut()
            .is_some_and(|queue| remove_token(&mut queue.ready, registry, key));
        removed || cancelled
    }
}

/// Take one snapshot per checkpoint so a callback cannot perpetually re-register itself.
fn prepare(queue: &mut Finalizers) {
    queue.collected = false;
    let mut link = &mut queue.registries;
    // SAFETY: collection cleared both key and value for every dead registry.
    unsafe {
        while let Some(entry) = (*link).as_mut() {
            let mut slot = &mut entry.value;
            while let Some(cell) = (*slot).cast::<Cell>().as_mut() {
                if (*cell.target).key.is_null() {
                    *slot = cell.next;
                    cell.next = queue.ready;
                    queue.ready = ptr::from_mut(cell).cast();
                } else {
                    slot = &mut cell.next;
                }
            }
            if entry.value.is_null() {
                if let Some(registry) = entry.key.cast::<Registry>().as_mut() {
                    registry.registrations = ptr::null_mut();
                }
                *link = entry.next;
            } else {
                link = &mut entry.next;
            }
        }
    }
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_next(start: bool) -> *mut u8 {
    // SAFETY: the queue is an instance root. The returned array takes ownership of the
    // callback and holding before the next safe point.
    unsafe {
        let Some(queue) = finalizers().as_mut() else {
            return ptr::null_mut();
        };
        if start && queue.collected {
            prepare(queue);
        }
        let Some(cell) = queue.ready.cast::<Cell>().as_ref() else {
            return ptr::null_mut();
        };
        queue.ready = cell.next;
        let job = array::with_capacity(2);
        array::push(job, (*cell.registry).callback);
        array::push(job, cell.held);
        job
    }
}
