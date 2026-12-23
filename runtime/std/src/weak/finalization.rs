use super::identity;
use core::ptr;
use perry_rt_sys::{
    TYPE_ERROR,
    ephemeron::{Entry, Finalizers},
    finalizers,
    json::{kind::UNDEFINED, object as array},
    object, raise_static, weak_entry,
};

pub(super) struct Registry {
    callback: *mut u8,
    cells: *mut Cell,
}

struct Cell {
    registry: *mut Registry,
    target: *mut Entry,
    token: *mut Entry,
    held: *mut u8,
    next: *mut Cell,
}

fn weak_key(key: *mut u8, next: *mut Entry) -> *mut Entry {
    weak_entry(Entry {
        key,
        value: ptr::null_mut(),
        next,
    })
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_new(callback: *mut u8) -> *mut Registry {
    let registry = object!(Registry; callback, cells);
    // SAFETY: fresh storage, initialized before the next guest safe point.
    unsafe {
        registry.write(Registry {
            callback,
            cells: ptr::null_mut(),
        });
        if let Some(queue) = finalizers().as_mut() {
            queue.registries = weak_key(registry.cast(), queue.registries);
        }
    }
    registry
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_register(
    registry: *mut Registry,
    target: *mut u8,
    held: *mut u8,
    token: *mut u8,
) {
    let Some(key) = identity(target) else {
        raise_static!(
            TYPE_ERROR,
            "FinalizationRegistry.prototype.register: invalid target"
        );
        return;
    };
    if Some(key) == identity(held) {
        raise_static!(
            TYPE_ERROR,
            "FinalizationRegistry.prototype.register: target and holdings must not be same"
        );
        return;
    }
    let unregister = identity(token);
    if unregister.is_none() && crate::json::tag(token) != UNDEFINED {
        raise_static!(TYPE_ERROR, "Invalid unregisterToken");
        return;
    }
    let target = weak_key(key, ptr::null_mut());
    let token = match unregister {
        Some(token) if token == key => target,
        Some(token) => weak_key(token, ptr::null_mut()),
        None => ptr::null_mut(),
    };
    let cell = object!(Cell; registry, target, token, held, next);
    // SAFETY: the receiver is branded and no guest code runs while linking the new cell.
    unsafe {
        cell.write(Cell {
            registry,
            target,
            token,
            held,
            next: (*registry).cells,
        });
        (*registry).cells = cell;
    }
}

fn remove_token(mut link: &mut *mut Cell, registry: *mut Registry, key: *mut u8) -> bool {
    let mut removed = false;
    // SAFETY: this list and each cell's token entry are live throughout the traversal.
    unsafe {
        while let Some(cell) = (*link).as_mut() {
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
    let Some(key) = identity(token) else {
        raise_static!(TYPE_ERROR, "Invalid unregisterToken");
        return false;
    };
    // SAFETY: the registry's cells and the detached batch are disjoint.
    unsafe {
        let removed = remove_token(&mut (*registry).cells, registry, key);
        if let Some(queue) = finalizers().as_mut() {
            let mut ready = queue.ready.cast();
            let cancelled = remove_token(&mut ready, registry, key);
            queue.ready = ready.cast();
            return removed || cancelled;
        }
        removed
    }
}

/// Take one snapshot per checkpoint so a callback cannot perpetually re-register itself.
fn prepare(queue: &mut Finalizers) {
    queue.collected = false;
    let mut link = &mut queue.registries;
    // SAFETY: the collector cleared dead keys. Only surviving registries own live cell lists.
    unsafe {
        while let Some(entry) = (*link).as_mut() {
            let Some(registry) = entry.key.cast::<Registry>().as_mut() else {
                *link = entry.next;
                continue;
            };
            let mut slot = &mut registry.cells;
            while let Some(cell) = (*slot).as_mut() {
                if (*cell.target).key.is_null() {
                    *slot = cell.next;
                    cell.next = queue.ready.cast();
                    queue.ready = ptr::from_mut(cell).cast();
                } else {
                    slot = &mut cell.next;
                }
            }
            link = &mut entry.next;
        }
    }
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn std_finalization_next(start: bool) -> *mut u8 {
    // SAFETY: the queue is an instance root. The returned array takes ownership of the
    // callback and holding before the next safe point.
    unsafe {
        if let Some(queue) = finalizers().as_mut() {
            if start && queue.collected {
                prepare(queue);
            }
            if let Some(cell) = queue.ready.cast::<Cell>().as_ref() {
                queue.ready = cell.next.cast();
                let job = array::with_capacity(2);
                array::push(job, (*cell.registry).callback);
                array::push(job, cell.held);
                return job;
            }
        }
    }
    ptr::null_mut()
}
