use super::{identity as weak_identity, rebuild};
use crate::json::identity;
use core::ptr;
use perry_rt_sys::{
    ephemeron::{Entry, Registration, Storage},
    finalizers,
    json::object as array,
    object, weak_entries,
};

#[repr(C)]
pub(super) struct Registry {
    callback: *mut u8,
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_new(callback: *mut u8) -> *mut Registry {
    let registry = object!(Registry; callback);
    // SAFETY: the allocation has the size of a registry.
    unsafe { registry.write(Registry { callback }) };
    registry
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_register(
    registry: *mut Registry,
    target: *mut u8,
    held: *mut u8,
    token: *mut u8,
) {
    let weak = |key| Entry {
        key,
        value: ptr::null_mut(),
    };
    let holding = Entry {
        key: registry.cast(),
        value: held,
    };
    let token = weak(weak_identity(token).unwrap_or(ptr::null_mut()));
    // SAFETY: the instance owns the registrations, and rebuilding leaves an unused row.
    unsafe {
        let Some(queue) = finalizers().as_mut() else {
            return;
        };
        let storage = &mut queue.registrations;
        if storage.used == storage.capacity {
            queue.rest = storage.table().live(queue.rest);
            rebuild(storage, weak_entries);
        }
        storage.table().put(
            storage.used,
            Registration {
                holding,
                target: weak(identity(target)),
                token,
            },
        );
        storage.used += 1;
    }
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_unregister(
    registry: *mut Registry,
    token: *mut u8,
) -> bool {
    // SAFETY: the instance owns the registrations.
    unsafe {
        finalizers().as_ref().is_some_and(|queue| {
            queue.registrations.capacity > 0
                && queue
                    .registrations
                    .table()
                    .unregister(registry.cast(), identity(token))
        })
    }
}

/// The callback, held value and registry of the next registration whose target is gone. A
/// checkpoint starts without a `previous` job and passes over registrations made since.
#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_next(previous: *mut u8) -> *mut u8 {
    // SAFETY: the instance owns the registrations, and a holding keeps its registry in `key`.
    unsafe {
        let Some(queue) = finalizers().as_mut() else {
            return ptr::null_mut();
        };
        let storage = &mut queue.registrations;
        if previous.is_null() {
            let collected = core::mem::take(&mut queue.collected);
            if collected && storage.table().live(storage.used) == 0 {
                *storage = Storage::EMPTY;
            }
            queue.rest = if collected { storage.used } else { 0 };
        }
        let Some(holding) = storage.table().take(&mut queue.rest) else {
            return ptr::null_mut();
        };
        let job = array::with_capacity(3);
        array::push(job, (*holding.key.cast::<Registry>()).callback);
        array::push(job, holding.value);
        array::push(job, holding.key);
        job
    }
}
