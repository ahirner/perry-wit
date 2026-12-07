//! Task-scoped WIT `future<T>` read/write transfers and post-`task.return` liveness.
//!
//! Stored in standalone instance state so future-free components link zero extra fields or root
//! walks into [crate::region::Task].
#[cfg(target_arch = "wasm32")]
use crate::layout::future_read;
use crate::{
    host::{self, EVENT_FUTURE_READ, EVENT_FUTURE_WRITE},
    instance::instance_state,
    layout::{async_frame::OBSERVER_SIZE, future_write, promise::FUTURE_WRITER_KIND},
    region::{perry_operation_pin, perry_operation_unpin, perry_task_current},
};
use core::ptr;

/// One in-flight canonical `future.read` waiting for `EVENT_FUTURE_READ`.
#[repr(C)]
pub(crate) struct FutureRead {
    pub(crate) handle: u32,
    pub(crate) kind: u32,
    pub(crate) promise: *mut u8,
    pub(crate) area: *mut u8,
    pub(crate) pin: u32,
    pub(crate) task: *mut u8,
    pub(crate) next: *mut FutureRead,
}

/// One active outbound `future.write` (waiting on a guest `Promise<T>` or blocked in
/// `future.write`).
#[repr(C)]
pub(crate) struct FutureWrite {
    pub(crate) kind_tag: u32,
    pub(crate) writer_id: u32,
    pub(crate) state: u32,
    pub(crate) writable: u32,
    pub(crate) readable: u32,
    pub(crate) promise: *mut u8,
    pub(crate) area: *mut u8,
    pub(crate) owners: *mut u8,
    pub(crate) pin: u32,
    pub(crate) wake_readable: u32,
    pub(crate) wake_writable: u32,
    pub(crate) task: *mut u8,
    pub(crate) next: *mut FutureWrite,
    pub(crate) observer: [u8; OBSERVER_SIZE as usize],
}

#[cfg(target_arch = "wasm32")]
const _: () = {
    assert!(core::mem::offset_of!(FutureRead, handle) as u32 == future_read::HANDLE);
    assert!(core::mem::offset_of!(FutureRead, kind) as u32 == future_read::KIND);
    assert!(core::mem::offset_of!(FutureRead, promise) as u32 == future_read::PROMISE);
    assert!(core::mem::offset_of!(FutureRead, area) as u32 == future_read::AREA);

    assert!(core::mem::offset_of!(FutureWrite, kind_tag) as u32 == future_write::KIND_TAG);
    assert!(core::mem::offset_of!(FutureWrite, writer_id) as u32 == future_write::WRITER_ID);
    assert!(core::mem::offset_of!(FutureWrite, state) as u32 == future_write::STATE);
    assert!(core::mem::offset_of!(FutureWrite, writable) as u32 == future_write::WRITABLE);
    assert!(core::mem::offset_of!(FutureWrite, readable) as u32 == future_write::READABLE);
    assert!(core::mem::offset_of!(FutureWrite, promise) as u32 == future_write::PROMISE);
    assert!(core::mem::offset_of!(FutureWrite, area) as u32 == future_write::AREA);
    assert!(core::mem::offset_of!(FutureWrite, owners) as u32 == future_write::OWNERS);
};

struct ReturnedTask {
    task: *mut u8,
    next: *mut ReturnedTask,
}

pub(crate) struct Futures {
    reads: *mut FutureRead,
    writes: *mut FutureWrite,
    #[cfg(feature = "collectible")]
    read_shape: *const u32,
    #[cfg(feature = "collectible")]
    write_shape: *const u32,
    #[cfg(not(feature = "collectible"))]
    spare_reads: *mut FutureRead,
    #[cfg(not(feature = "collectible"))]
    spare_writes: *mut FutureWrite,
    returned: *mut ReturnedTask,
}

impl Futures {
    pub(crate) const fn new() -> Self {
        Self {
            reads: ptr::null_mut(),
            writes: ptr::null_mut(),
            #[cfg(feature = "collectible")]
            read_shape: ptr::null(),
            #[cfg(feature = "collectible")]
            write_shape: ptr::null(),
            #[cfg(not(feature = "collectible"))]
            spare_reads: ptr::null_mut(),
            #[cfg(not(feature = "collectible"))]
            spare_writes: ptr::null_mut(),
            returned: ptr::null_mut(),
        }
    }
}

instance_state!(FUTURES, futures_ptr, futures, Futures, Futures::new());

fn futures() -> &'static mut Futures {
    // SAFETY: one instance runs on a single thread.
    unsafe { &mut *futures_ptr() }
}

fn current_task() -> *mut u8 {
    perry_task_current().cast()
}

fn alloc_read() -> *mut FutureRead {
    #[cfg(feature = "collectible")]
    {
        let state = futures();
        if state.read_shape.is_null() {
            state.read_shape = alloc::boxed::Box::leak(alloc::boxed::Box::new([
                0u32,
                2,
                core::mem::offset_of!(FutureRead, promise) as u32,
                core::mem::offset_of!(FutureRead, area) as u32,
            ]))
            .as_ptr();
        }
        // SAFETY: shape describes the GC pointer fields of FutureRead.
        unsafe {
            crate::roots::perry_gc_alloc(
                core::mem::size_of::<FutureRead>() as u32,
                state.read_shape,
            )
            .cast()
        }
    }
    #[cfg(not(feature = "collectible"))]
    {
        let state = futures();
        let spare = state.spare_reads;
        if !spare.is_null() {
            // SAFETY: spare list nodes are allocated with Layout::new::<FutureRead>().
            unsafe { state.spare_reads = (*spare).next };
            return spare;
        }
        let layout = core::alloc::Layout::new::<FutureRead>();
        // SAFETY: non-zero sized layout.
        let ptr = unsafe { alloc::alloc::alloc(layout) }.cast::<FutureRead>();
        if ptr.is_null() {
            alloc::alloc::handle_alloc_error(layout);
        }
        ptr
    }
}

fn alloc_write() -> *mut FutureWrite {
    #[cfg(feature = "collectible")]
    {
        let state = futures();
        if state.write_shape.is_null() {
            state.write_shape = alloc::boxed::Box::leak(alloc::boxed::Box::new([
                0u32,
                3,
                core::mem::offset_of!(FutureWrite, promise) as u32,
                core::mem::offset_of!(FutureWrite, area) as u32,
                core::mem::offset_of!(FutureWrite, owners) as u32,
            ]))
            .as_ptr();
        }
        // SAFETY: shape describes the GC pointer fields of FutureWrite.
        unsafe {
            crate::roots::perry_gc_alloc(
                core::mem::size_of::<FutureWrite>() as u32,
                state.write_shape,
            )
            .cast()
        }
    }
    #[cfg(not(feature = "collectible"))]
    {
        let state = futures();
        let spare = state.spare_writes;
        if !spare.is_null() {
            // SAFETY: spare list nodes are allocated with Layout::new::<FutureWrite>().
            unsafe { state.spare_writes = (*spare).next };
            return spare;
        }
        let layout = core::alloc::Layout::new::<FutureWrite>();
        // SAFETY: non-zero sized layout.
        let ptr = unsafe { alloc::alloc::alloc(layout) }.cast::<FutureWrite>();
        if ptr.is_null() {
            alloc::alloc::handle_alloc_error(layout);
        }
        ptr
    }
}

/// Fire a waiting [FutureWrite]'s private wakeup reaction future from `promise::settle`.
///
/// # Safety
/// `frame` must point to a live [FutureWrite].
pub(crate) unsafe fn wake_writer(frame: *mut u8) {
    let entry = frame.cast::<FutureWrite>();
    // SAFETY: caller passes a live FutureWrite whose wake future was armed by `wait`.
    unsafe {
        let writable = (*entry).wake_writable;
        if writable != 0 {
            (*entry).wake_writable = 0;
            let written = host::reaction_write(writable, ptr::null());
            debug_assert!(written == 0);
            host::reaction_drop_writable(writable);
        }
    }
}

unsafe fn close_wake(entry: *mut FutureWrite) {
    // SAFETY: caller holds exclusive access to a live FutureWrite belonging to the current task.
    unsafe {
        let readable = (*entry).wake_readable;
        if readable == 0 {
            return;
        }
        (*entry).wake_readable = 0;
        let writable = (*entry).wake_writable;
        if writable != 0 {
            (*entry).wake_writable = 0;
            let written = host::reaction_write(writable, ptr::null());
            debug_assert!(written == 0);
            host::reaction_drop_writable(writable);
        }
        host::waitable_join(readable, 0);
        host::reaction_cancel_read(readable);
        host::reaction_drop_readable(readable);
    }
}

/// Whether the current async export has already called `task.return`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_task_returned() -> u32 {
    let task = current_task();
    let mut node = futures().returned;
    // SAFETY: nodes in `returned` are allocated by [perry_task_mark_returned].
    unsafe {
        while !node.is_null() {
            if (*node).task == task {
                return 1;
            }
            node = (*node).next;
        }
    }
    0
}

/// Record (`flag != 0`) or clear (`flag == 0`) that the current async export has called
/// `task.return` and is draining outbound streams or futures.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_task_mark_returned(flag: u32) {
    let task = current_task();
    let state = futures();
    if flag != 0 {
        let mut node = state.returned;
        // SAFETY: nodes in `returned` are allocated by this function.
        unsafe {
            while !node.is_null() {
                if (*node).task == task {
                    return;
                }
                node = (*node).next;
            }
            let layout = core::alloc::Layout::new::<ReturnedTask>();
            let fresh = alloc::alloc::alloc(layout).cast::<ReturnedTask>();
            if fresh.is_null() {
                alloc::alloc::handle_alloc_error(layout);
            }
            fresh.write(ReturnedTask {
                task,
                next: state.returned,
            });
            state.returned = fresh;
        }
    } else {
        let mut link: *mut *mut ReturnedTask = &mut state.returned;
        // SAFETY: nodes in `returned` are allocated by this function.
        unsafe {
            while !(*link).is_null() {
                let node = *link;
                if (*node).task == task {
                    *link = (*node).next;
                    alloc::alloc::dealloc(node.cast(), core::alloc::Layout::new::<ReturnedTask>());
                    return;
                }
                link = &mut (*node).next;
            }
        }
    }
}

/// Allocate and pin a [FutureRead] entry before `future.read` so `promise` and `area` stay rooted
/// across reentrant host calls, completion, and disposal.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_read_new(
    handle: u32,
    kind: u32,
    promise: *mut u8,
    area: *mut u8,
) -> *mut u8 {
    let entry = alloc_read();
    // SAFETY: freshly allocated entry.
    unsafe {
        entry.write(FutureRead {
            handle,
            kind,
            promise,
            area,
            pin: 0,
            task: current_task(),
            next: ptr::null_mut(),
        });
        (*entry).pin = perry_operation_pin(entry.cast());
    }
    entry.cast()
}

/// Register a blocked [FutureRead] on the current task and join its readable handle.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_read_register(entry: *mut u8) {
    let entry = entry.cast::<FutureRead>();
    let state = futures();
    // SAFETY: `entry` came from [perry_future_read_new] and is not yet linked.
    let handle = unsafe {
        (*entry).next = state.reads;
        state.reads = entry;
        (*entry).handle
    };
    crate::io::perry_task_join(handle);
}

/// Match an `EVENT_FUTURE_READ` for `handle`, unjoining and unlinking its entry while keeping it
/// pinned until [perry_future_read_release].
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_read_take(event: u32, handle: u32) -> *mut u8 {
    if event != EVENT_FUTURE_READ || handle == 0 {
        return ptr::null_mut();
    }
    let task = current_task();
    let mut link: *mut *mut FutureRead = &mut futures().reads;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !(*link).is_null() {
            let entry = *link;
            if (*entry).task == task && (*entry).handle == handle {
                *link = (*entry).next;
                (*entry).next = ptr::null_mut();
                host::waitable_join(handle, 0);
                return entry.cast();
            }
            link = &mut (*entry).next;
        }
    }
    ptr::null_mut()
}

/// Pop the next remaining pending `future.read` of the current task during exit or cancellation,
/// unjoining it while keeping it pinned until [perry_future_read_release].
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_read_pop() -> *mut u8 {
    let task = current_task();
    let mut link: *mut *mut FutureRead = &mut futures().reads;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !(*link).is_null() {
            let entry = *link;
            if (*entry).task == task {
                *link = (*entry).next;
                (*entry).next = ptr::null_mut();
                host::waitable_join((*entry).handle, 0);
                return entry.cast();
            }
            link = &mut (*entry).next;
        }
    }
    ptr::null_mut()
}

/// Unpin and recycle a finished [FutureRead] after lifting or discarding its payload.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_read_release(entry: *mut u8) {
    let entry = entry.cast::<FutureRead>();
    // SAFETY: caller owns this unlinked entry exclusively.
    unsafe {
        let pin = (*entry).pin;
        (*entry).pin = 0;
        (*entry).promise = ptr::null_mut();
        (*entry).area = ptr::null_mut();
        perry_operation_unpin(pin);
        #[cfg(not(feature = "collectible"))]
        {
            let state = futures();
            (*entry).next = state.spare_reads;
            state.spare_reads = entry;
        }
    }
}

/// Whether the current task has any pending canonical `future.read` transfers.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_read_busy() -> u32 {
    let task = current_task();
    let mut entry = futures().reads;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !entry.is_null() {
            if (*entry).task == task {
                return 1;
            }
            entry = (*entry).next;
        }
    }
    0
}

/// Whether the current task has a pending canonical `future.read` actively awaited by a guest
/// continuation (such as a post-`task.return` response transmission acknowledgement).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_read_observed_busy() -> u32 {
    let task = current_task();
    let mut entry = futures().reads;
    // SAFETY: listed entries and their promises remain pinned until released.
    unsafe {
        while !entry.is_null() {
            if (*entry).task == task && crate::promise::has_waiters((*entry).promise) {
                return 1;
            }
            entry = (*entry).next;
        }
    }
    0
}

/// Allocate, pin, link, and join an outbound `future.write` frame on the current task.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_new(
    writer_id: u32,
    readable: u32,
    writable: u32,
    promise: *mut u8,
) -> *mut u8 {
    let state = futures();
    let entry = alloc_write();
    // SAFETY: freshly allocated entry.
    unsafe {
        entry.write(FutureWrite {
            kind_tag: FUTURE_WRITER_KIND,
            writer_id,
            state: future_write::WAITING_PROMISE,
            writable,
            readable,
            promise,
            area: ptr::null_mut(),
            owners: ptr::null_mut(),
            pin: 0,
            wake_readable: 0,
            wake_writable: 0,
            task: current_task(),
            next: state.writes,
            observer: [0; OBSERVER_SIZE as usize],
        });
        (*entry).pin = perry_operation_pin(entry.cast());
        state.writes = entry;
    }
    crate::io::perry_task_join(writable);
    entry.cast()
}

/// Register an outbound `future.write` frame as an observer of its pending guest `Promise<T>`,
/// arming a task-local wakeup reaction future so cross-task promise settlement resumes on this task.
///
/// # Safety
/// `frame` must come from [perry_future_write_new] and hold a pending promise.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_future_write_wait(frame: *mut u8) {
    let entry = frame.cast::<FutureWrite>();
    // SAFETY: guaranteed by the caller.
    unsafe {
        let pair = host::reaction_new();
        let readable = pair as u32;
        let writable = (pair >> 32) as u32;
        (*entry).wake_readable = readable;
        (*entry).wake_writable = writable;
        let read = host::reaction_read(readable, ptr::null_mut());
        debug_assert!(read == host::BLOCKED);
        crate::io::perry_task_join(readable);
        crate::promise::perry_promise_wait((*entry).promise, frame, (*entry).observer.as_mut_ptr());
    }
}

/// Publish `area` and `owners` onto a pinned [FutureWrite] before resource destructors or
/// `future.write` can trigger collection.
///
/// # Safety
/// `frame` must come from [perry_future_write_new].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_future_write_set_prepared(
    frame: *mut u8,
    area: *mut u8,
    owners: *mut u8,
) {
    let entry = frame.cast::<FutureWrite>();
    // SAFETY: guaranteed by the caller.
    unsafe {
        (*entry).area = area;
        (*entry).owners = owners;
    }
}

/// Transition an outbound `future.write` frame to blocked writing (`writable` is already joined).
///
/// # Safety
/// `frame` must come from [perry_future_write_new].
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_future_write_set_writing(frame: *mut u8) {
    let entry = frame.cast::<FutureWrite>();
    // SAFETY: guaranteed by the caller.
    unsafe {
        (*entry).state = future_write::WRITING;
    }
}

/// Remove an outbound `future.write` frame from the active list and unjoin `writable`, keeping it
/// pinned until [perry_future_write_release].
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_unlink(frame: *mut u8) {
    let target = frame.cast::<FutureWrite>();
    let mut link: *mut *mut FutureWrite = &mut futures().writes;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !(*link).is_null() {
            let entry = *link;
            if entry == target {
                *link = (*entry).next;
                (*entry).next = ptr::null_mut();
                host::waitable_join((*entry).writable, 0);
                return;
            }
            link = &mut (*entry).next;
        }
    }
}

/// Unpin and recycle a finished [FutureWrite] after completion or disposal.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_release(frame: *mut u8) {
    let entry = frame.cast::<FutureWrite>();
    // SAFETY: caller owns this unlinked entry exclusively.
    unsafe {
        let pin = (*entry).pin;
        (*entry).pin = 0;
        (*entry).promise = ptr::null_mut();
        (*entry).area = ptr::null_mut();
        (*entry).owners = ptr::null_mut();
        perry_operation_unpin(pin);
        #[cfg(not(feature = "collectible"))]
        {
            let state = futures();
            (*entry).next = state.spare_writes;
            state.spare_writes = entry;
        }
    }
}

/// Match either a wakeup `EVENT_FUTURE_READ` (promise settled, returning the frame in
/// `WAITING_PROMISE` state) or an `EVENT_FUTURE_WRITE` (blocked write finished in `WRITING` state,
/// or downstream reader dropped early transitioning to `DROPPED` state).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_take(event: u32, handle: u32) -> *mut u8 {
    if handle == 0 {
        return ptr::null_mut();
    }
    let task = current_task();
    if event == EVENT_FUTURE_READ {
        let mut entry = futures().writes;
        // SAFETY: listed entries remain live until released.
        unsafe {
            while !entry.is_null() {
                if (*entry).task == task
                    && (*entry).state == future_write::WAITING_PROMISE
                    && (*entry).wake_readable == handle
                {
                    (*entry).wake_readable = 0;
                    host::waitable_join(handle, 0);
                    host::reaction_drop_readable(handle);
                    return entry.cast();
                }
                entry = (*entry).next;
            }
        }
        return ptr::null_mut();
    }
    if event != EVENT_FUTURE_WRITE {
        return ptr::null_mut();
    }
    let mut link: *mut *mut FutureWrite = &mut futures().writes;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !(*link).is_null() {
            let entry = *link;
            if (*entry).task == task && (*entry).writable == handle {
                *link = (*entry).next;
                (*entry).next = ptr::null_mut();
                host::waitable_join(handle, 0);
                if (*entry).state == future_write::WAITING_PROMISE {
                    crate::promise::unlink_external((*entry).observer.as_mut_ptr());
                    close_wake(entry);
                    (*entry).state = future_write::DROPPED;
                }
                return entry.cast();
            }
            link = &mut (*entry).next;
        }
    }
    ptr::null_mut()
}

/// Pop the next remaining outbound `future.write` of the current task during task abort, unjoining
/// its handles and detaching any promise observer while keeping it pinned until released.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_pop() -> *mut u8 {
    let task = current_task();
    let mut link: *mut *mut FutureWrite = &mut futures().writes;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !(*link).is_null() {
            let entry = *link;
            if (*entry).task == task {
                *link = (*entry).next;
                (*entry).next = ptr::null_mut();
                host::waitable_join((*entry).writable, 0);
                if (*entry).state == future_write::WAITING_PROMISE {
                    crate::promise::unlink_external((*entry).observer.as_mut_ptr());
                    close_wake(entry);
                }
                return entry.cast();
            }
            link = &mut (*entry).next;
        }
    }
    ptr::null_mut()
}

/// Capture the current head of the active outbound `future.write` list for argument-lowering
/// rollback.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_mark() -> *mut u8 {
    futures().writes.cast()
}

/// Pop the next outbound `future.write` created since `mark`, unjoining its handles and detaching
/// any promise observer while keeping it pinned until released.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_pop_until(mark: *mut u8) -> *mut u8 {
    let state = futures();
    let entry = state.writes;
    if entry.is_null() || entry.cast::<u8>() == mark {
        return ptr::null_mut();
    }
    // SAFETY: listed entries remain live until released.
    unsafe {
        state.writes = (*entry).next;
        (*entry).next = ptr::null_mut();
        host::waitable_join((*entry).writable, 0);
        if (*entry).state == future_write::WAITING_PROMISE {
            crate::promise::unlink_external((*entry).observer.as_mut_ptr());
            close_wake(entry);
        }
    }
    entry.cast()
}

/// Whether the current task still has any active outbound `future.write` transfers.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_busy() -> u32 {
    let task = current_task();
    let mut entry = futures().writes;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !entry.is_null() {
            if (*entry).task == task {
                return 1;
            }
            entry = (*entry).next;
        }
    }
    0
}
