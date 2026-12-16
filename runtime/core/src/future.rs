//! Task-scoped WIT `future<T>` read/write transfers and post-`task.return` liveness.
#[cfg(target_arch = "wasm32")]
use crate::layout::future_read;
use crate::{
    host::{self, EVENT_FUTURE_READ},
    layout::{future_write, promise::FUTURE_WRITER_KIND},
    promise::Observer,
    region::{current, perry_operation_pin, perry_operation_unpin},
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
    /// The observed promise or the already fulfilled reference payload retained through acknowledgement.
    pub(crate) source: *mut u8,
    pub(crate) area: *mut u8,
    pub(crate) owners: *mut u8,
    pub(crate) pin: u32,
    wake: Wake,
    pub(crate) next: *mut FutureWrite,
    pub(crate) observer: Observer,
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
    assert!(core::mem::offset_of!(FutureWrite, source) as u32 == future_write::SOURCE);
    assert!(core::mem::offset_of!(FutureWrite, area) as u32 == future_write::AREA);
    assert!(core::mem::offset_of!(FutureWrite, owners) as u32 == future_write::OWNERS);
};

pub(crate) struct Futures {
    reads: *mut FutureRead,
    writes: *mut FutureWrite,
    #[cfg(not(feature = "collectible"))]
    spare_reads: *mut FutureRead,
    #[cfg(not(feature = "collectible"))]
    spare_writes: *mut FutureWrite,
    returned: bool,
}

impl Futures {
    pub(crate) const fn new() -> Self {
        Self {
            reads: ptr::null_mut(),
            writes: ptr::null_mut(),
            #[cfg(not(feature = "collectible"))]
            spare_reads: ptr::null_mut(),
            #[cfg(not(feature = "collectible"))]
            spare_writes: ptr::null_mut(),
            returned: false,
        }
    }
}

fn futures() -> &'static mut Futures {
    &mut current().futures
}

fn alloc_read() -> *mut FutureRead {
    #[cfg(feature = "collectible")]
    {
        static SHAPE: [u32; 4] = [
            0,
            2,
            core::mem::offset_of!(FutureRead, promise) as u32,
            core::mem::offset_of!(FutureRead, area) as u32,
        ];
        // SAFETY: SHAPE describes the pointer fields of FutureRead.
        unsafe {
            crate::roots::perry_gc_alloc(core::mem::size_of::<FutureRead>() as u32, SHAPE.as_ptr())
                .cast()
        }
    }
    #[cfg(not(feature = "collectible"))]
    {
        let state = futures();
        let spare = state.spare_reads;
        if !spare.is_null() {
            // SAFETY: the task region owns every recycled FutureRead.
            unsafe { state.spare_reads = (*spare).next };
            return spare;
        }
        current()
            .allocate(core::mem::size_of::<FutureRead>())
            .cast()
    }
}

fn alloc_write() -> *mut FutureWrite {
    #[cfg(feature = "collectible")]
    {
        static SHAPE: [u32; 5] = [
            0,
            3,
            core::mem::offset_of!(FutureWrite, source) as u32,
            core::mem::offset_of!(FutureWrite, area) as u32,
            core::mem::offset_of!(FutureWrite, owners) as u32,
        ];
        // SAFETY: SHAPE describes the pointer fields of FutureWrite.
        unsafe {
            crate::roots::perry_gc_alloc(core::mem::size_of::<FutureWrite>() as u32, SHAPE.as_ptr())
                .cast()
        }
    }
    #[cfg(not(feature = "collectible"))]
    {
        let state = futures();
        let spare = state.spare_writes;
        if !spare.is_null() {
            // SAFETY: the task region owns every recycled FutureWrite.
            unsafe { state.spare_writes = (*spare).next };
            return spare;
        }
        current()
            .allocate(core::mem::size_of::<FutureWrite>())
            .cast()
    }
}

/// A suspended task needs a host event only when another task makes it runnable.
#[derive(Default)]
#[repr(C)]
pub(crate) struct Wake {
    readable: u32,
    writable: u32,
}

impl Wake {
    pub(crate) fn armed(&self) -> bool {
        self.readable != 0
    }

    pub(crate) fn arm() -> Self {
        // SAFETY: the pending unit read is registered in the current task's waitable set.
        unsafe {
            let pair = host::reaction_new();
            let readable = pair as u32;
            let read = host::reaction_read(readable, ptr::null_mut());
            assert!(read == host::BLOCKED);
            crate::io::perry_task_join(readable);
            Self {
                readable,
                writable: (pair >> 32) as u32,
            }
        }
    }

    pub(crate) fn fire(&mut self) {
        let writable = core::mem::take(&mut self.writable);
        if writable != 0 {
            // SAFETY: the read started in arm accepts exactly one unit.
            unsafe {
                let written = host::reaction_write(writable, ptr::null());
                assert!(written == 0);
                host::reaction_drop_writable(writable);
            }
        }
    }

    pub(crate) fn take(&mut self, handle: u32) -> bool {
        if handle == 0 || self.readable != handle {
            return false;
        }
        // SAFETY: the owner received the completion event for this read.
        unsafe {
            host::waitable_join(handle, 0);
            host::reaction_drop_readable(handle);
        }
        self.readable = 0;
        true
    }

    pub(crate) fn cancel(&mut self) {
        if self.armed() {
            self.fire();
            // SAFETY: acknowledge the pending read before closing the waitable.
            unsafe {
                host::waitable_join(self.readable, 0);
                host::reaction_cancel_read(self.readable);
                host::reaction_drop_readable(self.readable);
            }
            self.readable = 0;
        }
    }
}

/// # Safety
/// `frame` must point to a live [FutureWrite].
pub(crate) unsafe fn wake_writer(frame: *mut u8) {
    unsafe { (*frame.cast::<FutureWrite>()).wake.fire() };
}

/// Whether the current async export has already called `task.return`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_task_returned() -> u32 {
    u32::from(futures().returned)
}

/// Whether this task has called `task.return` and is draining outgoing transfers.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_task_mark_returned(flag: u32) {
    futures().returned = flag != 0;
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
    let mut link: *mut *mut FutureRead = &mut futures().reads;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !(*link).is_null() {
            let entry = *link;
            if (*entry).handle == handle {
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
    let state = futures();
    let entry = state.reads;
    if !entry.is_null() {
        // SAFETY: each entry stays pinned until released by its task.
        unsafe {
            state.reads = (*entry).next;
            (*entry).next = ptr::null_mut();
            host::waitable_join((*entry).handle, 0);
        }
    }
    entry.cast()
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
    u32::from(!futures().reads.is_null())
}

/// Whether the current task has a pending canonical `future.read` actively awaited by a guest
/// continuation (such as a post-`task.return` response transmission acknowledgement).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_read_observed_busy() -> u32 {
    let mut entry = futures().reads;
    // SAFETY: listed entries and their promises remain pinned until released.
    unsafe {
        while !entry.is_null() {
            if crate::promise::has_waiters((*entry).promise) {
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
    source: *mut u8,
) -> *mut u8 {
    let entry = alloc_write();
    // SAFETY: freshly allocated entry.
    unsafe {
        entry.write(FutureWrite {
            kind_tag: FUTURE_WRITER_KIND,
            writer_id,
            state: future_write::WAITING_PROMISE,
            writable,
            readable,
            source,
            area: ptr::null_mut(),
            owners: ptr::null_mut(),
            pin: 0,
            wake: Wake::default(),
            next: futures().writes,
            observer: Observer::default(),
        });
        (*entry).pin = perry_operation_pin(entry.cast());
        futures().writes = entry;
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
        (*entry).wake = Wake::arm();
        crate::promise::attach_observer((*entry).source, frame, &raw mut (*entry).observer);
    }
}

/// Detach the guest settlement observer after a pending writer is cancelled or its reader drops.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_future_write_unobserve(frame: *mut u8) {
    let entry = frame.cast::<FutureWrite>();
    // SAFETY: the owner has taken the waiting frame from its task list.
    unsafe {
        crate::promise::unlink_external(&raw mut (*entry).observer);
        (*entry).wake.cancel();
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
        (*entry).source = ptr::null_mut();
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

/// Acknowledge a private promise wake in its owning export and resume the waiting writer.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_take_wake(handle: u32) -> *mut u8 {
    if handle == 0 {
        return ptr::null_mut();
    }
    let mut entry = futures().writes;
    // SAFETY: waiting writers remain pinned until the transfer is acknowledged or cancelled.
    unsafe {
        while !entry.is_null() {
            if (*entry).wake.take(handle) {
                return entry.cast();
            }
            entry = (*entry).next;
        }
    }
    ptr::null_mut()
}

/// Take the canonical writer on downstream close or write acknowledgement.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_take(handle: u32) -> *mut u8 {
    if handle == 0 {
        return ptr::null_mut();
    }
    let mut link: *mut *mut FutureWrite = &mut futures().writes;
    // SAFETY: listed entries remain live until released.
    unsafe {
        while !(*link).is_null() {
            let entry = *link;
            if (*entry).writable == handle {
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

/// Capture the current head of the active outbound `future.write` list for argument-lowering
/// rollback.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_mark() -> *mut u8 {
    futures().writes.cast()
}

/// Pop the next outbound writer created since `mark`, keeping it pinned through cleanup.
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
    }
    entry.cast()
}

/// Whether the current task still has any active outbound `future.write` transfers.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_future_write_busy() -> u32 {
    u32::from(!futures().writes.is_null())
}
