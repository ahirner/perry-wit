//! Promises of the current task.
//!
//! Layout, read inline by compiled code: `state: u32` at 0 (`PENDING`, `FULFILLED`,
//! `REJECTED`), `status: i32` at 4 (the exception code of a rejection), and the settled
//! value's 8-byte slot at 8 (`f64` bits or a 32-bit reference, holding the exception object on
//! rejection). Compiled code checks `state` before suspending so awaiting a settled promise
//! continues inline, while pending observers share a private P3 future whose completion
//! dispatches the promise's registered frames.
use crate::{
    host,
    layout::array::{Elements, Header as Array},
    region::current,
};
use core::ptr;

pub(crate) use crate::layout::promise::{
    COMBINATOR_KIND, FULFILLED, FUTURE_WRITER_KIND, REJECTED, STATUS, VALUE,
};

pub(crate) const PENDING: u32 = 0;

#[repr(C)]
struct Promise {
    state: u32,
    status: i32,
    value: u64,
    waiters: *mut Observer,
    waiters_tail: *mut Observer,
    signal: Signal,
    // The operation that claimed a pending result, then the settled reference if any.
    owner: *mut u8,
    references: bool,
    cancellation_owned: bool,
    observed: bool,
}

/// A pending promise. Its owner is traced independently of the payload bits.
#[unsafe(no_mangle)]
pub extern "C" fn perry_promise_new_typed(payload: u32) -> *mut u8 {
    static SHAPE: [u32; 3] = [0, 1, core::mem::offset_of!(Promise, owner) as u32];
    // SAFETY: the allocation has the promise's shape and stays live during initialization.
    unsafe {
        let promise =
            crate::region::perry_alloc_shaped(size_of::<Promise>() as u32, SHAPE.as_ptr())
                .cast::<Promise>();
        promise.write(Promise {
            state: PENDING,
            status: 0,
            value: 0,
            waiters: ptr::null_mut(),
            waiters_tail: ptr::null_mut(),
            signal: Signal::new(promise.cast(), SignalKind::Promise),
            owner: ptr::null_mut(),
            references: payload != Elements::Scalar as u32,
            cancellation_owned: false,
            observed: false,
        });
        promise.cast()
    }
}

/// A pending promise whose internal completion signal is already queued for the next turn.
#[unsafe(no_mangle)]
pub extern "C" fn perry_promise_yield() -> *mut u8 {
    let promise = perry_promise_new_typed(0);
    // SAFETY: `promise` is a fresh pending promise with a dormant signal.
    unsafe {
        let p = promise as *mut Promise;
        (*p).signal.arm();
        (*p).signal.fire();
    }
    promise
}

/// Whether a fulfilled `promise` holds a traced reference value.
pub(crate) unsafe fn has_reference_value(promise: *mut u8) -> bool {
    // SAFETY: caller supplies a live promise.
    unsafe { (*(promise as *const Promise)).references }
}

/// Whether `promise` currently has any registered observers waiting on it.
pub(crate) unsafe fn has_waiters(promise: *mut u8) -> bool {
    !promise.is_null() && unsafe { !(*(promise as *const Promise)).waiters.is_null() }
}

/// `promise` made pending again if it settled and nothing waits on it, otherwise a new
/// promise. A leased operation (`perry_codegen::lease`) passes its previous promise, which no
/// code can observe any more.
#[unsafe(no_mangle)]
pub extern "C" fn perry_promise_reuse(promise: *mut u8) -> *mut u8 {
    let reusable = promise as *mut Promise;
    // SAFETY: a non-null argument is a live promise of the current task.
    unsafe {
        if reusable.is_null()
            || ((*reusable).state == REJECTED && !(*reusable).observed)
            || (*reusable).state == PENDING
            || !(*reusable).waiters.is_null()
            || (*reusable).signal.state != SignalState::Dormant
        {
            return perry_promise_new_typed(1);
        }
        (*reusable).state = PENDING;
        (*reusable).status = 0;
        (*reusable).value = 0;
        (*reusable).owner = ptr::null_mut();
        (*reusable).cancellation_owned = false;
        (*reusable).observed = false;
    }
    promise
}

fn settle(promise: *mut u8, owner: *mut u8, state: u32, status: i32, value: u64) {
    let promise = promise as *mut Promise;
    // SAFETY: compiled code passes live promises of the current task.
    unsafe {
        if (*promise).state != PENDING || (*promise).owner != owner {
            return;
        }
        (*promise).state = state;
        (*promise).status = status;
        (*promise).value = value;
        (*promise).owner = if state == REJECTED || (*promise).references {
            value as usize as *mut u8
        } else {
            ptr::null_mut()
        };
        if state == REJECTED
            && !(*promise).observed
            && let Some(rejections) = &mut current().rejections
        {
            rejections.push(promise.cast());
        }
        let mut observer = (*promise).waiters;
        while !observer.is_null() {
            let next = (*observer).promise_next;
            let frame = (*observer).frame;
            let kind = *frame.cast::<u32>();
            if kind == COMBINATOR_KIND {
                unlink(observer);
                let group = &mut *frame.cast::<Combinator>();
                let index = (*observer.cast::<Input>()).index;
                if group.accept(index, promise) {
                    group.signal.arm();
                    group.signal.fire();
                }
            } else if kind == FUTURE_WRITER_KIND {
                unlink_external(observer);
                crate::future::wake_writer(frame);
            }
            observer = next;
        }
        if !(*promise).waiters.is_null() {
            (*promise).signal.fire();
        }
    }
}

/// Fulfil `promise` with the slot bits `value` and signal its observers.
#[unsafe(no_mangle)]
pub extern "C" fn perry_promise_resolve(promise: *mut u8, value: u64) {
    settle(promise, ptr::null_mut(), FULFILLED, 0, value);
}

/// Reject `promise` with exception code `status`, taking the pending exception object into
/// its value slot, and signal its observers.
#[unsafe(no_mangle)]
pub extern "C" fn perry_promise_reject(promise: *mut u8, status: i32) {
    let exception = core::mem::replace(&mut current().exception, ptr::null_mut());
    settle(
        promise,
        ptr::null_mut(),
        REJECTED,
        status,
        exception as usize as u64,
    );
}

fn observe(promise: &mut Promise) {
    if !promise.observed
        && promise.state == REJECTED
        && let Some(rejections) = &mut current().rejections
    {
        rejections.retain(|p| !ptr::eq(p.cast::<Promise>(), promise));
    }
    promise.observed = true;
}

/// Handle an `await` on a rejected `promise` by restoring its pending exception and returning its status.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_rethrow(promise: *mut u8) -> i32 {
    let promise = promise as *mut Promise;
    // SAFETY: compiled code passes a live, rejected promise.
    unsafe {
        observe(&mut *promise);
        if (*promise).value == 0 {
            let exception = crate::exception::perry_exception_catch((*promise).status as u32);
            (*promise).value = exception as usize as u64;
            (*promise).owner = exception;
        }
        current().exception = (*promise).value as usize as *mut u8;
        (*promise).status
    }
}

/// Pending registrations belong to both their promise and their owning task. Generated
/// frames embed one at `layout::async_frame::OBSERVER`, combinators after their header.
#[repr(C)]
#[derive(Default)]
pub(crate) struct Observer {
    frame: *mut u8,
    promise: *mut Promise,
    promise_next: *mut Observer,
    promise_previous: *mut Observer,
    task_next: *mut Observer,
    task_previous: *mut Observer,
}

#[cfg(target_arch = "wasm32")]
const _: () =
    assert!(core::mem::size_of::<Observer>() <= crate::layout::async_frame::OBSERVER_SIZE as usize);

/// The task's intrusive list of active observers, traced as GC roots and drained on cancel.
pub(crate) struct Observers {
    head: *mut Observer,
}
impl Observers {
    pub(crate) const fn new() -> Self {
        Self {
            head: ptr::null_mut(),
        }
    }
    unsafe fn insert(&mut self, observer: *mut Observer) {
        unsafe { crate::dlist_push_front!(self.head, observer, task_previous, task_next) };
    }
    unsafe fn remove(&mut self, observer: *mut Observer) {
        unsafe { crate::dlist_unlink!(self.head, observer, task_previous, task_next) };
    }
    unsafe fn visit(&self, mut visit: impl FnMut(*mut Observer)) {
        let mut observer = self.head;
        while !observer.is_null() {
            visit(observer);
            observer = unsafe { (*observer).task_next };
        }
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.head.is_null()
    }
    pub(crate) unsafe fn trace(&self, roots: &mut alloc::vec::Vec<*mut u8>) {
        unsafe {
            self.visit(|observer| roots.extend([(*observer).frame, (*observer).promise.cast()]));
        }
    }
}

/// Life cycle of a [Signal]'s native future, from creation to dispatch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
enum SignalState {
    /// Unallocated native future state where the signal may be armed or its owner reused.
    Dormant,
    /// Read pending, awaiting `fire`.
    Armed,
    /// Future has been written and the task's waitable set will report the completion event.
    Signalled,
    /// The event arrived and the dispatcher is draining observers.
    Dispatching,
    /// A combinator's frame was handed to the dispatcher.
    Delivered,
}
/// What the [Signal]'s owner is, which selects the fan-out of [perry_promise_next].
#[derive(Clone, Copy)]
#[repr(u8)]
enum SignalKind {
    Promise,
    Combinator,
}

/// One native completion for a promise's fan-out or a combinator's ready result.
#[repr(C)]
struct Signal {
    owner: *mut u8,
    bucket_next: *mut Signal,
    readable: u32,
    writable: u32,
    kind: SignalKind,
    state: SignalState,
}
impl Signal {
    fn new(owner: *mut u8, kind: SignalKind) -> Self {
        Self {
            owner,
            bucket_next: ptr::null_mut(),
            readable: 0,
            writable: 0,
            kind,
            state: SignalState::Dormant,
        }
    }
    /// Open a fresh native future for a dormant signal and start reading it.
    unsafe fn arm(&mut self) {
        // `assert!` rather than `assert_eq!`: the trap needs no `Debug` formatting code.
        assert!(
            self.state == SignalState::Dormant,
            "only a dormant signal arms"
        );
        unsafe {
            let pair = host::reaction_new();
            self.readable = pair as u32;
            self.writable = (pair >> 32) as u32;
            self.state = SignalState::Armed;
            current().signals.insert(self);
            // Nothing was written yet, so the read stays pending until `fire`.
            let read = host::reaction_read(self.readable, ptr::null_mut());
            assert!(read == host::BLOCKED, "an unwritten future read blocks");
            crate::io::perry_task_join(self.readable);
        }
    }
    /// Complete an armed signal's future so its event is delivered through the waitable set.
    unsafe fn fire(&mut self) {
        assert!(
            self.state == SignalState::Armed,
            "only an armed signal fires"
        );
        unsafe {
            self.state = SignalState::Signalled;
            current().signals.ready += 1;
            // The pending read accepts the unit payload at once.
            let written = host::reaction_write(self.writable, ptr::null());
            assert!(written == 0, "the pending read accepts the write at once");
            host::reaction_drop_writable(self.writable);
        }
    }
    /// Release the native future and unregister the signal, leaving it dormant for reuse.
    unsafe fn close(&mut self) {
        unsafe {
            if self.state == SignalState::Armed {
                self.fire();
            }
            if self.state == SignalState::Signalled {
                current().signals.ready -= 1;
                host::waitable_join(self.readable, 0);
                host::reaction_cancel_read(self.readable);
            }
            host::reaction_drop_readable(self.readable);
            let removed = current().signals.remove(self);
            assert!(removed, "an open completion is registered");
            self.state = SignalState::Dormant;
        }
    }
}

/// Handle lookup and GC ownership table for native completions, unordered across runnable entries.
pub(crate) struct Signals {
    buckets: &'static mut [*mut Signal],
    len: usize,
    pub(crate) ready: usize,
}
impl Signals {
    pub(crate) const fn new() -> Self {
        Self {
            buckets: &mut [],
            len: 0,
            ready: 0,
        }
    }
    unsafe fn insert_bucket(&mut self, signal: *mut Signal) {
        unsafe {
            let bucket = &mut self.buckets[(*signal).readable as usize & (self.buckets.len() - 1)];
            (*signal).bucket_next = *bucket;
            *bucket = signal;
            self.len += 1;
        }
    }
    unsafe fn insert(&mut self, signal: *mut Signal) {
        unsafe {
            if self.len == self.buckets.len() {
                let capacity = (self.len * 2).max(8);
                let buckets = current()
                    .allocate(capacity * core::mem::size_of::<*mut Signal>())
                    .cast::<*mut Signal>();
                ptr::write_bytes(buckets, 0, capacity);
                // The task owns this initialized bucket array until it drops the registry.
                let buckets = core::slice::from_raw_parts_mut(buckets, capacity);
                let old = core::mem::replace(&mut self.buckets, buckets);
                self.len = 0;
                for &mut head in old {
                    let mut entry = head;
                    while !entry.is_null() {
                        let next = (*entry).bucket_next;
                        self.insert_bucket(entry);
                        entry = next;
                    }
                }
            }
            self.insert_bucket(signal);
        }
    }
    fn get(&self, handle: u32) -> *mut Signal {
        if self.is_empty() {
            return ptr::null_mut();
        }
        let mut entry = self.buckets[handle as usize & (self.buckets.len() - 1)];
        // SAFETY: registered signals belong to live rooted owners until removal.
        while let Some(signal) = unsafe { entry.as_ref() } {
            if signal.readable == handle {
                return entry;
            }
            entry = signal.bucket_next;
        }
        ptr::null_mut()
    }

    fn remove(&mut self, signal: &Signal) -> bool {
        if self.is_empty() {
            return false;
        }
        let capacity = self.buckets.len();
        let mut link = &mut self.buckets[signal.readable as usize & (capacity - 1)];
        while !link.is_null() {
            if core::ptr::eq(*link, signal) {
                *link = signal.bucket_next;
                self.len -= 1;
                return true;
            }
            // SAFETY: preceding live nodes are distinct from the signal being closed;
            // only this registry mutates their bucket links.
            link = unsafe { &mut (**link).bucket_next };
        }
        false
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub(crate) fn trace(&self, roots: &mut alloc::vec::Vec<*mut u8>) {
        for &head in self.buckets.iter() {
            let mut entry = head;
            // SAFETY: the registry retains every owner until its event is acknowledged.
            while let Some(signal) = unsafe { entry.as_ref() } {
                roots.push(signal.owner);
                entry = signal.bucket_next;
            }
        }
    }
}

/// Detach a registered observer from both its promise's and its task's list.
unsafe fn unlink(observer: *mut Observer) {
    unsafe {
        let promise = (*observer).promise;
        crate::dlist_unlink!(
            (*promise).waiters,
            observer,
            promise_previous,
            promise_next,
            tail = (*promise).waiters_tail
        );
        if *(*observer).frame.cast::<u32>() != FUTURE_WRITER_KIND {
            current().observers.remove(observer);
        }
    }
}

/// Detach an external (non-task-list) observer such as a [FutureWrite] from its promise.
pub(crate) unsafe fn unlink_external(observer: *mut Observer) {
    unsafe {
        if !(*observer).promise.is_null() {
            unlink(observer);
            (*observer).promise = ptr::null_mut();
        }
    }
}

/// Attach an observer to the promise. The caller owns its task registration and wakeup.
pub(crate) unsafe fn attach_observer(promise: *mut u8, frame: *mut u8, observer: *mut Observer) {
    let promise = promise.cast::<Promise>();
    // SAFETY: storage belongs to a suspended frame and has no active registration.
    unsafe {
        // Compiled code and combinators only wait on pending promises.
        assert!(
            (*promise).state == PENDING,
            "only pending promises are awaited"
        );
        observe(&mut *promise);
        observer.write(Observer {
            frame,
            promise,
            promise_next: ptr::null_mut(),
            promise_previous: (*promise).waiters_tail,
            task_next: ptr::null_mut(),
            task_previous: ptr::null_mut(),
        });
        if (*promise).waiters_tail.is_null() {
            (*promise).waiters = observer;
        } else {
            (*(*promise).waiters_tail).promise_next = observer;
        }
        (*promise).waiters_tail = observer;
    }
}

/// Register a suspended guest frame, sharing one P3 completion across a promise's awaiters.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_wait(promise: *mut u8, frame: *mut u8, storage: *mut u8) {
    let observer = storage.cast::<Observer>();
    // SAFETY: the generated frame owns inactive observer storage and awaits a pending promise.
    unsafe {
        attach_observer(promise, frame, observer);
        current().observers.insert(observer);
        let signal = &mut (*promise.cast::<Promise>()).signal;
        if signal.state == SignalState::Dormant {
            signal.arm();
        }
    }
}

/// Begin the fan-out selected by one native P3 completion event.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_event(event: u32, handle: u32) -> *mut u8 {
    if event != host::EVENT_FUTURE_READ {
        return ptr::null_mut();
    }
    // SAFETY: registered signals live in rooted owners until they close.
    unsafe {
        let signal = current().signals.get(handle);
        if signal.is_null() || (*signal).state != SignalState::Signalled {
            return ptr::null_mut();
        }
        current().signals.ready -= 1;
        (*signal).state = SignalState::Dispatching;
        signal.cast()
    }
}

/// One observer of this completion, retaining its owner until the fan-out is exhausted.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_next(completion: *mut u8) -> *mut u8 {
    // SAFETY: `completion` came from [perry_promise_event] and stays registered until closed.
    unsafe {
        let signal = &mut *completion.cast::<Signal>();
        match signal.kind {
            SignalKind::Promise => {
                let promise = signal.owner.cast::<Promise>();
                if (*promise).state == PENDING {
                    (*promise).state = FULFILLED;
                }
                let observer = (*promise).waiters;
                if !observer.is_null() {
                    let frame = (*observer).frame;
                    unlink(observer);
                    return frame;
                }
            }
            SignalKind::Combinator if signal.state == SignalState::Dispatching => {
                signal.state = SignalState::Delivered;
                return signal.owner;
            }
            SignalKind::Combinator => {}
        }
        signal.close();
        ptr::null_mut()
    }
}

/// Completed combinators own cancellation of losing operations, including nested awaits.
pub(crate) fn prepare_cancellation() {
    // SAFETY: active observers, their frames and promises are live members of this task.
    unsafe {
        loop {
            let mut changed = false;
            current().observers.visit(|observer| {
                let input = (*observer).promise;
                if (*input).cancellation_owned {
                    return;
                }
                let frame = (*observer).frame;
                let result = if *frame.cast::<u32>() == COMBINATOR_KIND {
                    (*frame.cast::<Combinator>()).result.cast::<Promise>()
                } else {
                    #[cfg(target_arch = "wasm32")]
                    {
                        *frame
                            .add(crate::layout::async_frame::PROMISE as usize)
                            .cast::<*mut Promise>()
                    }
                    #[cfg(not(target_arch = "wasm32"))]
                    {
                        return;
                    }
                };
                if !result.is_null() && ((*result).state != PENDING || (*result).cancellation_owned)
                {
                    (*input).cancellation_owned = true;
                    changed = true;
                }
            });
            if !changed {
                break;
            }
        }
    }
}

/// Whether a completed combinator owns cancellation of this promise's pending work.
/// Call after task cancellation has propagated ownership through the observer graph.
///
/// # Safety
/// A non-null pointer must identify a live promise of the current task.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn perry_promise_cancellation_owned(promise: *mut u8) -> u32 {
    u32::from(!promise.is_null() && unsafe { (*promise.cast::<Promise>()).cancellation_owned })
}

/// Close every native completion and drop every registration of the current task.
pub(crate) fn cancel_observers() {
    // SAFETY: signal cancellation acknowledges native reads before their owners are released.
    unsafe {
        for bucket in 0..current().signals.buckets.len() {
            while !current().signals.buckets[bucket].is_null() {
                let signal = current().signals.buckets[bucket];
                (*signal).close();
            }
        }
        while !current().observers.head.is_null() {
            unlink(current().observers.head);
        }
    }
}

/// Every pending input registers once, in the order the iterator produced it.
#[repr(C)]
struct Input {
    observer: Observer,
    index: usize,
}

/// `all` writes directly to a private result array. `race` and adoption take the
/// first completion. A rejection decides any of the three operations.
#[repr(C)]
struct Combinator {
    kind: u32,
    result: *mut u8,
    values: *mut Array,
    numeric: bool,
    remaining: usize,
    completed: *mut Promise,
    signal: Signal,
}

impl Combinator {
    /// Returns true only for the input that decides the result.
    unsafe fn accept(&mut self, index: usize, promise: *mut Promise) -> bool {
        if !self.completed.is_null() {
            return false;
        }
        // SAFETY: this input owns exactly one slot in the fresh array, if present.
        unsafe {
            if self.values.is_null() || (*promise).state == REJECTED {
                self.completed = promise;
                return true;
            }
            let data = (*self.values).data;
            let value = (*promise).value;
            if self.numeric {
                // A promise holds a pointer to a numeric pair. Arrays store the pair inline.
                let words = Elements::Numeric.words();
                ptr::copy_nonoverlapping(
                    value as usize as *const u64,
                    data.add(index * words),
                    words,
                );
            } else {
                *data.add(index) = value;
            }
        }
        self.remaining -= 1;
        self.remaining == 0
    }
}

fn combine(result: *mut u8, inputs: &[u64], collect: Option<Elements>) {
    static SHAPE: [u32; 5] = [
        0,
        3,
        core::mem::offset_of!(Combinator, result) as u32,
        core::mem::offset_of!(Combinator, values) as u32,
        core::mem::offset_of!(Combinator, completed) as u32,
    ];
    let inputs = inputs.iter().map(|&slot| slot as usize as *mut Promise);
    // SAFETY: every input is a live promise. Registration never resumes guest code.
    // Task observers retain the frame until its completion signal takes ownership.
    unsafe {
        let values = collect.map_or(ptr::null_mut(), |elements| {
            let len = inputs.len() as u32;
            let array = crate::array::perry_array_new_typed(len, elements as u32).cast::<Array>();
            (*array).len = len;
            array
        });
        let pending = inputs.clone().filter(|&p| (*p).state == PENDING).count();
        let size = crate::byte_size(
            pending as u32,
            size_of::<Input>() as u32,
            size_of::<Combinator>() as u32,
        );
        let frame = crate::region::perry_alloc_shaped(size, SHAPE.as_ptr());
        let group = frame.cast::<Combinator>();
        group.write(Combinator {
            kind: COMBINATOR_KIND,
            result,
            values,
            numeric: collect == Some(Elements::Numeric),
            remaining: inputs.len(),
            completed: ptr::null_mut(),
            signal: Signal::new(frame, SignalKind::Combinator),
        });
        (*result.cast::<Promise>()).owner = frame;
        let mut next = group.add(1).cast::<Input>();
        let mut ready = !values.is_null() && inputs.len() == 0;
        for (index, promise) in inputs.enumerate() {
            if (*promise).state == PENDING {
                (*next).index = index;
                attach_observer(promise.cast(), frame, next.cast());
                current().observers.insert(next.cast());
                next = next.add(1);
            } else {
                observe(&mut *promise);
                ready |= (*group).accept(index, promise);
            }
        }
        if ready {
            perry_combinator_step(frame);
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_combine(
    inputs: *mut u8,
    all: u32,
    elements: u32,
) -> *mut u8 {
    // SAFETY: compiled code supplies a dense array of promises. A non-null
    // output has exactly one slot per input and stays private until complete.
    unsafe {
        let array = &*inputs.cast::<Array>();
        let promises = core::slice::from_raw_parts(array.data, array.len as usize);
        let elements = Elements::decode(elements);
        let collect = (all != 0).then_some(elements);
        let payload = if collect.is_some() {
            Elements::References
        } else {
            elements
        };
        let result = perry_promise_new_typed(payload as u32);
        combine(result, promises, collect);
        result
    }
}

/// Claim a resolver before executing a thenable's getter, which can reenter it.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_claim(result: *mut u8) -> u32 {
    // SAFETY: compiled code supplies a live pending or settled promise.
    let promise = unsafe { &mut *result.cast::<Promise>() };
    if promise.state != PENDING || !promise.owner.is_null() {
        return 0;
    }
    promise.owner = result;
    1
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_adopt(result: *mut u8, input: *mut u8) {
    if result == input {
        use crate::exception::{TAG_STRING, TYPE_ERROR, perry_exception_new};
        let message =
            crate::string::from_static(perry_abi::static_text!("Promise cannot resolve to itself"));
        let error = perry_exception_new(TYPE_ERROR, TAG_STRING, message as usize as u64);
        settle(
            result,
            result,
            REJECTED,
            TYPE_ERROR as i32,
            error as usize as u64,
        );
    } else {
        combine(result, &[input as usize as u64], None);
    }
}

/// Publish once, outside the input's observer traversal.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_combinator_step(frame: *mut u8) {
    // SAFETY: a live group is dispatched only when its result is decided.
    unsafe {
        let group = &*frame.cast::<Combinator>();
        let completed = group.completed;
        if completed.is_null() {
            settle(
                group.result,
                frame,
                FULFILLED,
                0,
                group.values as usize as u64,
            );
        } else {
            settle(
                group.result,
                frame,
                (*completed).state,
                (*completed).status,
                (*completed).value,
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{RuntimeInstance, region};

    #[test]
    fn all_unpacks_both_words_of_each_numeric_input() {
        RuntimeInstance::default().enter(|| {
            region::perry_task_enter();
            let input = perry_promise_new_typed(Elements::Numeric as u32);
            let pair = [crate::layout::numeric::UNSIGNED as u64, u64::MAX];
            perry_promise_resolve(input, pair.as_ptr() as usize as u64);
            let mut data = [input as usize as u64; 2];
            let mut inputs = Array {
                len: 2,
                cap: 2,
                data: data.as_mut_ptr(),
                holes: ptr::null_mut(),
            };
            let result = perry_promise_combine(
                ptr::from_mut(&mut inputs).cast(),
                1,
                Elements::Numeric as u32,
            );
            // SAFETY: the pair and the fulfilled result array are live throughout this task.
            unsafe {
                let array = (*result.cast::<Promise>()).value as usize as *const Array;
                assert_eq!((*array).len, 2);
                assert_eq!(*(*array).data.cast::<[[u64; 2]; 2]>(), [pair; 2]);
            }
            region::perry_task_free();
        });
    }

    #[test]
    fn cancellation_follows_a_losing_race_input_through_pending_adoption() {
        RuntimeInstance::default().enter(|| {
            region::perry_task_enter();
            let pending = perry_promise_new_typed(0);
            let adopted = perry_promise_new_typed(0);
            let winner = perry_promise_new_typed(0);
            let race = perry_promise_new_typed(0);
            assert_eq!(perry_promise_claim(adopted), 1);
            perry_promise_adopt(adopted, pending);
            perry_promise_resolve(winner, 42);
            combine(
                race,
                &[adopted as usize as u64, winner as usize as u64],
                None,
            );
            prepare_cancellation();
            // SAFETY: all promises remain live until the task exits.
            unsafe {
                assert_eq!(perry_promise_cancellation_owned(pending), 1);
                assert_eq!(perry_promise_cancellation_owned(winner), 0);
            }
            region::perry_task_cancel();
            region::perry_task_free();
        });
    }

    #[test]
    fn closing_a_settled_writer_preserves_other_awaiters() {
        RuntimeInstance::default().enter(|| {
            use crate::future::{
                perry_future_write_new, perry_future_write_release, perry_future_write_take,
                perry_future_write_wait,
            };
            region::perry_task_enter();
            let promise = perry_promise_new_typed(0);
            let mut frame = 0u32;
            let mut observer = Observer::default();
            let frame = (&raw mut frame).cast();
            perry_promise_wait(promise, frame, (&raw mut observer).cast());
            let writer = perry_future_write_new(0, 100, 101, promise);
            unsafe { perry_future_write_wait(writer) };
            perry_promise_resolve(promise, 7);

            // The downstream close arrives before the writer's private settlement event.
            assert_eq!(perry_future_write_take(101), writer);
            unsafe { crate::future::perry_future_write_unobserve(writer) };
            perry_future_write_release(writer);
            let handle = unsafe { (*promise.cast::<Promise>()).signal.readable };
            let completion = perry_promise_event(host::EVENT_FUTURE_READ, handle);
            assert!(!completion.is_null());
            assert_eq!(perry_promise_next(completion), frame);
            assert!(perry_promise_next(completion).is_null());
            region::perry_task_free();
        });
    }

    #[test]
    fn shared_completions_allocate_no_per_observer_storage() {
        RuntimeInstance::default().enter(|| {
            region::perry_task_enter();
            let promise = perry_promise_new_typed(0);
            let count = 10_000;
            let stride = (16 + core::mem::size_of::<Observer>()).next_multiple_of(8);
            let frames = current().allocate(stride * count);
            let before = current().allocations;
            for index in 0..count {
                unsafe {
                    let frame = frames.add(index * stride);
                    frame.cast::<u32>().write(0);
                    perry_promise_wait(promise, frame, frame.add(16));
                }
            }
            let allocations = current().allocations - before;
            assert_eq!(
                allocations, 1,
                "one shared native completion, no per-observer allocations"
            );
            perry_promise_resolve(promise, 7);
            perry_promise_resolve(promise, 8);
            let events = host::mock::completed_reactions();
            assert_eq!(events.len(), 1);
            let handle = events[0];
            let completion = perry_promise_event(host::EVENT_FUTURE_READ, handle);
            assert!(!completion.is_null());
            assert!(perry_promise_event(host::EVENT_FUTURE_READ, handle).is_null());
            for index in 0..count {
                assert_eq!(perry_promise_next(completion), unsafe {
                    frames.add(index * stride)
                });
            }
            assert_ne!(
                perry_promise_reuse(promise),
                promise,
                "active fan-out retains its promise"
            );
            assert!(perry_promise_next(completion).is_null());
            assert!(perry_promise_event(host::EVENT_FUTURE_READ, handle).is_null());
            assert!(current().signals.is_empty());
            assert!(current().observers.is_empty());
            let pending = perry_promise_new_typed(0);
            perry_promise_wait(pending, frames, unsafe { frames.add(16) });
            region::perry_task_cancel();
            assert!(current().observers.is_empty());
            host::mock::with(|host| {
                assert!(
                    host.reactions
                        .iter()
                        .all(|reaction| !reaction.readable && !reaction.writable)
                )
            });
            region::perry_task_free();
        });
    }
}
