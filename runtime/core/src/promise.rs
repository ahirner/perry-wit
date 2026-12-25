//! Promises of the current task.
//!
//! Layout, read inline by compiled code: `state: u32` at 0 (`PENDING`, `FULFILLED`,
//! `REJECTED`), `status: i32` at 4 (the exception code of a rejection), and the settled
//! value's 8-byte slot at 8 (`f64` bits or a 32-bit reference, holding the exception object on
//! rejection). Observers are linked into their promise while pending and into their
//! task's FIFO once ready. The task roots them in either state.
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
    queued: u32,
    // The operation that claimed a pending result, then the settled reference if any.
    owner: *mut u8,
    forward: *mut u8,
    references: bool,
    cancellation_owned: bool,
    observed: bool,
}

/// A pending promise. Its owner is traced independently of the payload bits.
#[unsafe(no_mangle)]
pub extern "C" fn perry_promise_new_typed(payload: u32) -> *mut u8 {
    static SHAPE: [u32; 4] = [
        0,
        2,
        core::mem::offset_of!(Promise, owner) as u32,
        core::mem::offset_of!(Promise, forward) as u32,
    ];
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
            queued: 0,
            owner: ptr::null_mut(),
            forward: ptr::null_mut(),
            references: payload != Elements::Scalar as u32,
            cancellation_owned: false,
            observed: false,
        });
        promise.cast()
    }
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
            || (*reusable).queued != 0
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
    let mut promise = promise as *mut Promise;
    let mut owner = owner;
    // SAFETY: compiled code passes live promises of the current task.
    unsafe {
        loop {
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
            while !(*promise).waiters.is_null() {
                let observer = (*promise).waiters;
                let frame = (*observer).frame;
                if *frame.cast::<u32>() == FUTURE_WRITER_KIND {
                    unlink_external(observer);
                    crate::future::wake_writer(frame);
                } else {
                    detach(observer);
                    enqueue(observer);
                }
            }
            owner = core::mem::replace(&mut (*promise).forward, ptr::null_mut());
            if owner.is_null() {
                return;
            }
            promise = owner.cast();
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
    task: *mut crate::region::Task,
    promise_next: *mut Observer,
    promise_previous: *mut Observer,
    task_next: *mut Observer,
    task_previous: *mut Observer,
}

#[cfg(target_arch = "wasm32")]
const _: () = {
    assert!(size_of::<Observer>() <= crate::layout::async_frame::OBSERVER_SIZE as usize);
    assert!(
        core::mem::offset_of!(Observer, frame) == crate::layout::promise::OBSERVER_FRAME as usize
    );
};

/// The task's intrusive list of active observers, traced as GC roots and drained on cancel.
pub(crate) struct Observers {
    head: *mut Observer,
    ready: *mut Observer,
    tail: *mut Observer,
}
impl Observers {
    pub(crate) const fn new() -> Self {
        Self {
            head: ptr::null_mut(),
            ready: ptr::null_mut(),
            tail: ptr::null_mut(),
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

/// Remove a pending registration from its promise, retaining the task root.
unsafe fn detach(observer: *mut Observer) {
    unsafe {
        let promise = (*observer).promise;
        crate::dlist_unlink!(
            (*promise).waiters,
            observer,
            promise_previous,
            promise_next,
            tail = (*promise).waiters_tail
        );
    }
}

/// Reuse the pending list links for the runnable queue.
unsafe fn enqueue(observer: *mut Observer) {
    unsafe {
        let task = (*observer).task;
        let queue = &mut (*task).observers;
        (*(*observer).promise).queued += 1;
        crate::dlist_push_back!(queue.ready, queue.tail, observer, promise_next);
        if task != crate::region::perry_task_current() {
            (*task).wake.fire();
        }
    }
}

/// Detach an external (non-task-list) observer such as a [FutureWrite] from its promise.
pub(crate) unsafe fn unlink_external(observer: *mut Observer) {
    unsafe {
        if !(*observer).promise.is_null() {
            detach(observer);
            (*observer).promise = ptr::null_mut();
        }
    }
}

/// Attach an observer to the promise. The caller owns its task registration and wakeup.
pub(crate) unsafe fn attach_observer(promise: *mut u8, frame: *mut u8, observer: *mut Observer) {
    let promise = promise.cast::<Promise>();
    // SAFETY: storage belongs to a suspended frame and has no active registration.
    unsafe {
        observe(&mut *promise);
        observer.write(Observer {
            frame,
            promise,
            task: crate::region::perry_task_current(),
            ..Observer::default()
        });
        if (*promise).state != PENDING {
            // External writers wait for settlement and never enter the task FIFO.
            assert!(*frame.cast::<u32>() != FUTURE_WRITER_KIND);
            enqueue(observer);
        } else {
            crate::dlist_push_back!(
                (*promise).waiters,
                (*promise).waiters_tail,
                observer,
                promise_next,
                prev = promise_previous
            );
        }
    }
}

/// Register an await continuation or one input reaction of a combinator.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_wait(promise: *mut u8, frame: *mut u8, storage: *mut u8) {
    let observer = storage.cast::<Observer>();
    // SAFETY: the suspended frame owns inactive observer storage.
    unsafe {
        attach_observer(promise, frame, observer);
        current().observers.insert(observer);
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_event(event: u32, handle: u32) -> u32 {
    u32::from(event == host::EVENT_FUTURE_READ && current().wake.take(handle))
}

/// The dispatcher consumes this registration before the frame can suspend again.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_promise_next() -> *mut Observer {
    // SAFETY: task registration roots both frame and promise up to dispatch.
    unsafe {
        let task = current();
        if task.has_ended() {
            return ptr::null_mut();
        }
        let queue = &mut task.observers;
        let observer = queue.ready;
        if !observer.is_null() {
            queue.ready = (*observer).promise_next;
            if queue.ready.is_null() {
                queue.tail = ptr::null_mut();
            }
            queue.remove(observer);
            (*(*observer).promise).queued -= 1;
        }
        observer
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_combinator_step(input: *mut Observer) {
    // SAFETY: the dispatcher selected a COMBINATOR_KIND frame, so the observer
    // starts one of its Input records and owns the corresponding result slot.
    unsafe {
        let frame = (*input).frame;
        let group = &mut *frame.cast::<Combinator>();
        let index = (*input.cast::<Input>()).index;
        if group.accept(index, (*input).promise) {
            publish(frame);
        }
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
                if perry_promise_cancellation_owned(input.cast()) != 0 {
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
                if !result.is_null()
                    && ((*result).state != PENDING
                        || perry_promise_cancellation_owned(result.cast()) != 0)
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
    let mut source = promise.cast::<Promise>();
    while !source.is_null() {
        unsafe {
            if (*source).cancellation_owned {
                return 1;
            }
            source = (*source).forward.cast();
        }
    }
    0
}

/// Drop all registrations before releasing the task or its waitable set.
pub(crate) fn cancel_observers() {
    current().wake.cancel();
    // SAFETY: the task retains every observer and its promise until removed here.
    unsafe {
        let queue = &mut current().observers;
        while !queue.head.is_null() {
            let observer = queue.head;
            let promise = (*observer).promise;
            if (*promise).state == PENDING {
                detach(observer);
            } else {
                (*promise).queued -= 1;
            }
            queue.remove(observer);
        }
        queue.ready = ptr::null_mut();
        queue.tail = ptr::null_mut();
    }
}

/// Every input registers once, in the order the iterator produced it.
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
    unsafe {
        let values = collect.map_or(ptr::null_mut(), |elements| {
            let len = inputs.len() as u32;
            let array = crate::array::perry_array_new_typed(len, elements as u32).cast::<Array>();
            (*array).len = len;
            array
        });
        let size = crate::byte_size(
            inputs.len() as u32,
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
        });
        (*result.cast::<Promise>()).owner = frame;
        if inputs.len() == 0 && !values.is_null() {
            publish(frame);
        }
        for (index, promise) in inputs.enumerate() {
            let next = group.add(1).cast::<Input>().add(index);
            (*next).index = index;
            perry_promise_wait(promise.cast(), frame, next.cast());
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
    assert!(result != input);
    // SAFETY: only the claimed result consumes the promise that resolves its input.
    unsafe {
        let source = &mut *input.cast::<Promise>();
        observe(source);
        if source.state == PENDING {
            assert!(source.forward.is_null());
            source.forward = result;
        } else {
            settle(result, result, source.state, source.status, source.value);
        }
    }
}

fn publish(frame: *mut u8) {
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
            for _ in 0..2 {
                perry_combinator_step(perry_promise_next());
            }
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
            perry_combinator_step(perry_promise_next());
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
            assert_eq!(perry_promise_next(), &raw mut observer);
            assert!(perry_promise_next().is_null());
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
            assert_eq!(current().allocations, before);
            perry_promise_resolve(promise, 7);
            perry_promise_resolve(promise, 8);
            assert!(host::mock::completed_reactions().is_empty());
            assert_ne!(perry_promise_reuse(promise), promise);
            for index in 0..count {
                assert_eq!(perry_promise_next(), unsafe {
                    frames.add(index * stride + 16).cast()
                });
            }
            assert!(perry_promise_next().is_null());
            assert_eq!(perry_promise_reuse(promise), promise);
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
