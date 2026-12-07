//! `ReadableStream<Uint8Array>` over a WIT `stream<u8>` (an export argument or a fetched
//! body) or over a body snapshot, with default and BYOB readers.
//!
//! A default reader has one outstanding read, and BYOB readers queue transferred views. A copy
//! completes inline or via a stream event ([web_event]), and an empty copy on an open stream
//! issues another read. Dropping the writer end closes the stream. A stream with a pending
//! completion (such as a fetched body whose trailers determine whether it arrived intact or
//! truncated) holds its final read until [complete] reports the outcome.
use crate::*;

mod byob;

/// Canonical built-ins for `stream<u8>`. The linker binds these placeholders to the built-ins
/// of a function of the WIT world that carries a `stream<u8>` (all such streams share one
/// type per component instance).
mod canon {
    perry_rt_sys::wasm_imports! { "perry:canon";
        #[link_name = "[async-lower][stream-read]u8"]
        pub(super) fn read(stream: u32, buffer: *mut u8, len: u32) -> u32;
        #[link_name = "[stream-cancel-read]u8"]
        pub(super) fn cancel_read(stream: u32) -> u32;
        #[link_name = "[stream-drop-readable]u8"]
        pub(super) fn drop_readable(_stream: u32) => {};
        #[link_name = "[stream-new]u8"]
        pub(super) fn new() -> u64;
        #[link_name = "[async-lower][stream-write]u8"]
        pub(super) fn write(stream: u32, buffer: *const u8, len: u32) -> u32;
        #[link_name = "[stream-cancel-write]u8"]
        pub(super) fn cancel_write(stream: u32) -> u32;
        #[link_name = "[stream-drop-writable]u8"]
        pub(super) fn drop_writable(_stream: u32) => {};
    }
}

/// Default-reader transfer size. BYOB reads use the destination's remaining capacity.
const READ_SIZE: u32 = 8192;

const OPEN: u32 = 0;
const ENDED: u32 = 1;

/// Outcome of a stream whose end is confirmed separately (fetched bodies).
pub(crate) const COMPLETION_NONE: u32 = 0;
pub(crate) const COMPLETION_PENDING: u32 = 1;
const COMPLETION_FAILED: u32 = 2;

/// A `ReadableStream<Uint8Array>`.
#[repr(C)]
pub(crate) struct Readable {
    pin: u32,
    /// The readable end of a `stream<u8>`, 0 once dropped (or for a snapshot).
    handle: u32,
    state: u32,
    locked: u32,
    /// Set by the first read or cancel (`bodyUsed`).
    pub(crate) disturbed: u32,
    /// A body snapshot delivered as one chunk, if not null.
    memory: *mut u8,
    memory_len: u32,
    completion: u32,
    /// The reader whose final read waits for the completion.
    parked: *mut Reader,
    task: *mut u8,
    next: *mut Readable,
}

/// A default or BYOB reader, or the internal reader of `bytes()`/`text()`.
#[repr(C)]
pub(crate) struct Reader {
    pin: u32,
    stream: *mut Readable,
    released: u32,
    /// The outstanding read's promise and whether it is leased.
    pending: *mut u8,
    pending_leased: u32,
    reads: *mut byob::Read,
    tail: *mut byob::Read,
    /// 1 while the host fills `buffer`.
    copying: u32,
    buffer: *mut u8,
    /// The previous read's promise, result and view, reused by leased reads.
    promise: *mut u8,
    result: *mut ReadResult,
    view: *mut u8,
    /// The buffer of leased reads, allocated once.
    leased: *mut u8,
    /// Collects the whole body for `bytes()`/`text()`.
    drain: *mut Drain,
    next: *mut Reader,
}

/// `{ done, value }`.
#[repr(C)]
struct ReadResult {
    done: u32,
    value: *mut u8,
}

/// A body read to its end: the promise of `bytes()`, `text()` or `json()`.
struct Drain {
    pin: u32,
    promise: *mut u8,
    form: Form,
    contents: Buffer,
    /// The next `json()` drain waiting to be parsed.
    next: *mut Drain,
}

/// An outbound `stream<u8>` writer pumping a snapshot buffer or incoming `Readable` into a
/// canonical writable stream end.
#[repr(C)]
struct StreamWriter {
    pin: u32,
    writable: u32,
    /// Non-null when piping from an incoming `Readable` stream.
    source: *mut Readable,
    /// Base pointer of the current write buffer (traced by GC).
    buffer: *mut u8,
    cap: u32,
    offset: u32,
    len: u32,
    reading: u32,
    writing: u32,
    task: *mut u8,
    next: *mut StreamWriter,
}

struct Lists {
    readables: *mut Readable,
    waiting: *mut Reader,
    /// `json()` drains that read their whole body, for [take_parsed].
    parsing: *mut Drain,
}
perry_rt_sys::single_thread_global!(lists: Lists = Lists {
    readables: core::ptr::null_mut(),
    waiting: core::ptr::null_mut(),
    parsing: core::ptr::null_mut(),
});

const LOWER_DIRECT: u32 = 0;
const LOWER_EMPTY: u32 = 1;
const LOWER_WRITER: u32 = 2;

#[repr(C)]
struct LoweredNode {
    pin: u32,
    kind: u32,
    handle: u32,
    stream: *mut Readable,
    writer: *mut StreamWriter,
    memory: *mut u8,
    memory_len: u32,
    next: *mut LoweredNode,
}

struct OutboundStreams {
    writers: *mut StreamWriter,
    rollback: *mut LoweredNode,
    tx_depth: u32,
}
perry_rt_sys::single_thread_global!(outbound: OutboundStreams = OutboundStreams {
    writers: core::ptr::null_mut(),
    rollback: core::ptr::null_mut(),
    tx_depth: 0,
});

fn push_rollback(
    kind: u32,
    handle: u32,
    stream: *mut Readable,
    writer: *mut StreamWriter,
    memory: *mut u8,
    memory_len: u32,
) {
    if outbound().tx_depth == 0 {
        return;
    }
    let node = perry_rt_sys::object!(LoweredNode; stream, writer, memory);
    // SAFETY: freshly allocated node pinned until commit or rollback.
    unsafe {
        node.write(LoweredNode {
            pin: perry_rt_sys::pin(node.cast()),
            kind,
            handle,
            stream,
            writer,
            memory,
            memory_len,
            next: outbound().rollback,
        });
    }
    outbound().rollback = node;
}

fn new_readable(handle: u32, memory: *mut u8, memory_len: u32, completion: u32) -> *mut Readable {
    let stream = perry_rt_sys::object!(Readable; memory, parked);
    // SAFETY: a fresh block, linked into the list of open streams.
    unsafe {
        stream.write(Readable {
            pin: if handle != 0 {
                perry_rt_sys::pin(stream.cast())
            } else {
                0
            },
            handle,
            state: OPEN,
            locked: 0,
            disturbed: 0,
            memory,
            memory_len,
            completion,
            parked: core::ptr::null_mut(),
            task: perry_rt_sys::task(),
            next: lists().readables,
        })
    };
    if handle != 0 {
        lists().readables = stream;
    }
    stream
}

/// A stream over the readable end `handle` (an export's `stream<u8>` argument), owned by the
/// current task: [web_streams_close] drops it at the task's end if the program did not.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_readable_new(handle: u32) -> *mut u8 {
    new_readable(handle, core::ptr::null_mut(), 0, COMPLETION_NONE) as *mut u8
}

/// A fetched body: its end counts once [complete] confirms it.
pub(crate) fn body_stream(handle: u32) -> *mut Readable {
    new_readable(handle, core::ptr::null_mut(), 0, COMPLETION_PENDING)
}

/// A stream delivering `len` bytes at `data` (a body snapshot) as one chunk.
pub(crate) fn snapshot_stream(data: *mut u8, len: u32) -> *mut Readable {
    let stream = new_readable(0, data, len, COMPLETION_NONE);
    if len == 0 {
        // SAFETY: just created.
        unsafe { (*stream).memory = core::ptr::null_mut() };
    }
    stream
}

fn readable<'a>(stream: *mut u8) -> &'a mut Readable {
    // SAFETY: compiled code passes readable streams.
    unsafe { &mut *(stream as *mut Readable) }
}

fn reader<'a>(r: *mut u8) -> &'a mut Reader {
    // SAFETY: compiled code passes readers.
    unsafe { &mut *(r as *mut Reader) }
}

/// Drop the readable end and forget the stream.
fn end(stream: &mut Readable) {
    perry_rt_sys::unpin(core::mem::take(&mut stream.pin));
    stream.state = ENDED;
    stream.memory = core::ptr::null_mut();
    if stream.handle != 0 {
        perry_rt_sys::unjoin(stream.handle);
        // SAFETY: the readable end this stream owns.
        unsafe { canon::drop_readable(stream.handle) };
        stream.handle = 0;
    }
    unsafe { crate::unlink_node!(&mut lists().readables, stream as *mut Readable) };
}

crate::web_getters! {
    web_readable_locked(stream: *mut u8) -> u32 => readable(stream).locked;
}

fn new_reader(stream: *mut Readable) -> *mut Reader {
    let r = perry_rt_sys::object!(Reader; stream, pending, buffer, promise, result, view, leased, drain, reads, tail);
    // SAFETY: a fresh block; the caller locked the stream.
    unsafe {
        (*stream).locked = 1;
        r.write(Reader {
            pin: 0,
            stream,
            released: 0,
            pending: core::ptr::null_mut(),
            pending_leased: 0,
            reads: core::ptr::null_mut(),
            tail: core::ptr::null_mut(),
            copying: 0,
            buffer: core::ptr::null_mut(),
            promise: core::ptr::null_mut(),
            result: core::ptr::null_mut(),
            view: core::ptr::null_mut(),
            leased: core::ptr::null_mut(),
            drain: core::ptr::null_mut(),
            next: core::ptr::null_mut(),
        })
    };
    r
}

/// Implement `stream.getReader()`, throwing `TypeError` when another reader holds the lock.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_readable_get_reader(stream: *mut u8) -> *mut u8 {
    if readable(stream).locked != 0 {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid state: ReadableStream is locked");
        return core::ptr::null_mut();
    }
    new_reader(stream as *mut Readable) as *mut u8
}

/// `stream.cancel()` of an unlocked stream.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_readable_cancel(stream: *mut u8) -> *mut u8 {
    let promise = promise_new();
    let source = readable(stream);
    if source.locked != 0 {
        perry_rt_sys::reject_static!(
            promise,
            TYPE_ERROR,
            "Invalid state: ReadableStream is locked"
        );
    } else {
        source.disturbed = 1;
        end(source);
        resolve(promise, perry_rt_sys::UNDEFINED_BITS);
    }
    promise
}

/// Settle the caller's read with `{ done, value }`, reusing the reader's objects for leased reads.
fn settle_read(r: &mut Reader, promise: *mut u8, leased: bool, data: *mut u8, count: u32) {
    let result = if leased && !r.result.is_null() {
        r.result
    } else {
        let result = perry_rt_sys::object!(ReadResult; value);
        if leased {
            r.result = result;
        }
        result
    };
    let value = if count == 0 {
        core::ptr::null_mut()
    } else if leased && !r.view.is_null() {
        // The reader owns this full-buffer view and the compiler proved its previous lease has ended.
        let view = unsafe { &mut *r.view.cast::<perry_rt_sys::Bytes>() };
        view.len = count;
        view.data = data;
        unsafe {
            (*view.owner).data = data;
            (*view.owner).len = count;
        }
        r.view
    } else {
        let value = bytes_view(count, data);
        if leased {
            r.view = value;
        }
        value
    };
    unsafe {
        result.write(ReadResult {
            done: u32::from(count == 0),
            value,
        })
    };
    resolve(promise, result as usize as u64);
}

/// Deliver `count` bytes at `data` (0: the end) to the reader's consumer. Returns true if a
/// drain wants the next chunk.
fn deliver(r: &mut Reader, data: *mut u8, count: u32) -> bool {
    if !r.reads.is_null() {
        return byob::deliver(r, count);
    }
    if !r.drain.is_null() {
        // SAFETY: drains live as long as their reader.
        let drain = unsafe { &mut *r.drain };
        if count > 0 {
            // SAFETY: `count` bytes were copied to `data`.
            drain
                .contents
                .extend_from_slice(unsafe { slice(data as u32, count) });
            return true;
        }
        if drain.form == Form::Json {
            drain.pin = perry_rt_sys::pin((drain as *mut Drain).cast());
            drain.next = lists().parsing;
            lists().parsing = drain;
        } else {
            settle_body(drain.promise, drain.form, drain.contents.as_slice());
        }
        return false;
    }
    let promise = core::mem::replace(&mut r.pending, core::ptr::null_mut());
    settle_read(r, promise, r.pending_leased != 0, data, count);
    false
}

/// The stream ended: deliver the end, or wait for the completion.
fn at_end(r: &mut Reader) {
    // SAFETY: readers point at their stream.
    let stream = unsafe { &mut *r.stream };
    match stream.completion {
        COMPLETION_PENDING => stream.parked = r,
        COMPLETION_FAILED => fail(r),
        _ => while deliver(r, core::ptr::null_mut(), 0) {},
    }
}

/// A truncated body: the read (or drain) rejects as Node's `fetch` does.
fn fail(r: &mut Reader) {
    if !r.reads.is_null() {
        return byob::reject(r, perry_rt_sys::static_text!("terminated"));
    }
    let promise = if r.drain.is_null() {
        core::mem::replace(&mut r.pending, core::ptr::null_mut())
    } else {
        // SAFETY: drains live as long as their reader.
        unsafe { (*r.drain).promise }
    };
    perry_rt_sys::reject_static!(promise, TYPE_ERROR, "terminated");
}

/// Report whether a stream with a pending completion ended intact and settle any waiting final read.
pub(crate) fn complete(stream: *mut Readable, ok: bool) {
    // SAFETY: fetches keep their body streams.
    let stream = unsafe { &mut *stream };
    stream.completion = if ok {
        COMPLETION_NONE
    } else {
        COMPLETION_FAILED
    };
    let parked = core::mem::replace(&mut stream.parked, core::ptr::null_mut());
    if !parked.is_null() {
        // SAFETY: a parked reader is live.
        at_end(unsafe { &mut *parked });
    }
}

/// Read until the reader waits on the host or its consumer is served.
fn pump(r: &mut Reader) {
    loop {
        if !r.reads.is_null() && byob::short_closed_queue(r) {
            end(unsafe { &mut *r.stream });
            unsafe {
                (*r.stream).completion = COMPLETION_FAILED;
            }
            return byob::reject(
                r,
                perry_rt_sys::static_text!("The closed stream cannot fill the requested minimum"),
            );
        }
        // SAFETY: readers retain their stream; helpers do not collect internally.
        let stream = unsafe { &mut *r.stream };
        stream.disturbed = 1;
        if !stream.memory.is_null() {
            if !r.reads.is_null() {
                let (destination, capacity) = byob::destination(r);
                let count = capacity.min(stream.memory_len);
                unsafe {
                    core::ptr::copy(stream.memory, destination, count as usize);
                }
                stream.memory_len -= count;
                stream.memory = if stream.memory_len == 0 {
                    core::ptr::null_mut()
                } else {
                    unsafe { stream.memory.add(count as usize) }
                };
                if stream.handle == 0 {
                    stream.state = ENDED;
                }
                if deliver(r, destination, count) {
                    continue;
                }
            } else {
                let (data, len) = (stream.memory, stream.memory_len);
                stream.memory = core::ptr::null_mut();
                if stream.handle == 0 {
                    stream.state = ENDED;
                }
                if deliver(r, data, len) {
                    continue;
                }
            }
            return;
        }
        if stream.state != OPEN {
            return at_end(r);
        }
        let capacity = if !r.reads.is_null() {
            let (data, capacity) = byob::destination(r);
            r.buffer = data;
            capacity
        } else {
            r.buffer = if r.pending_leased != 0 || !r.drain.is_null() {
                if r.leased.is_null() {
                    r.leased = alloc(READ_SIZE);
                }
                r.leased
            } else {
                alloc(READ_SIZE)
            };
            READ_SIZE
        };
        // SAFETY: the reader retains the buffer until completion or cancellation acknowledges it.
        let code = unsafe { canon::read(stream.handle, r.buffer, capacity) };
        if code == perry_rt_sys::BLOCKED {
            perry_rt_sys::join(stream.handle);
            r.copying = 1;
            r.pin = perry_rt_sys::pin((r as *mut Reader).cast());
            r.next = lists().waiting;
            lists().waiting = r;
            return;
        }
        if !copied(r, code) {
            return;
        }
    }
}

/// A copy finished with `code`. Returns true if the reader should read again.
fn copied(r: &mut Reader, code: u32) -> bool {
    let count = code >> 4;
    // SAFETY: readers point at their stream.
    let stream = unsafe { &mut *r.stream };
    if code & 0xF != COPY_COMPLETED {
        // The writer dropped its end (or the read was cancelled): no more bytes.
        end(stream);
    }
    if count == 0 {
        // An empty copy of an open stream reads again; an ended stream delivers its end.
        if stream.state == OPEN {
            return true;
        }
        at_end(r);
        return false;
    }
    deliver(r, r.buffer, count)
}

const COPY_COMPLETED: u32 = 0;

/// Implement `await reader.read()`. A leased read (where the compiler proved that values from
/// the previous read do not outlive the iteration) reuses the reader's buffer, promise, and
/// result record, while unleased reads allocate fresh objects.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_reader_read(r: *mut u8, leased: u32) -> *mut u8 {
    let r = reader(r);
    let leased = leased != 0;
    let promise = if leased {
        perry_rt_sys::promise_reuse(r.promise)
    } else {
        promise_new()
    };
    if leased {
        r.promise = promise;
    }
    if r.released != 0 {
        perry_rt_sys::reject_static!(
            promise,
            TYPE_ERROR,
            "Invalid state: The reader is not attached to a stream"
        );
        return promise;
    }
    if !r.pending.is_null() {
        perry_rt_sys::reject_static!(
            promise,
            TYPE_ERROR,
            "Concurrent reads of one reader are not supported"
        );
        return promise;
    }
    r.pending = promise;
    r.pending_leased = u32::from(leased);
    pump(r);
    promise
}

/// Unlink `r` from the readers waiting on the host.
fn unwait(r: *mut Reader) {
    // SAFETY: the list holds live readers.
    unsafe {
        perry_rt_sys::unpin(core::mem::take(&mut (*r).pin));
        (*r).copying = 0;
        crate::unlink_node!(&mut lists().waiting, r);
    }
}

/// A callback event of the current task: complete the copy waiting on `handle`. Returns 1 if
/// the event was one of a stream read.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_event(event: u32, handle: u32, code: u32) -> u32 {
    if event != perry_rt_sys::EVENT_STREAM_READ {
        return 0;
    }
    let mut r = lists().waiting;
    // SAFETY: waiting readers are live.
    unsafe {
        while !r.is_null() {
            if (*(*r).stream).handle == handle {
                let reader = &mut *r;
                unwait(r);
                if copied(reader, code) {
                    pump(reader);
                }
                return 1;
            }
            r = (*r).next;
        }
    }
    0
}

/// Cancel an in-flight host copy on `r` and deliver any bytes already copied.
fn cancel_copy(r: &mut Reader) {
    if r.copying == 0 {
        return;
    }
    let code = stop_copy(r);
    copied(r, code);
}

/// Detach the waitable, acknowledge cancellation, then release its buffer pin.
fn stop_copy(r: &mut Reader) -> u32 {
    // SAFETY: the reader retains its stream and buffer until cancellation acknowledges it.
    let handle = unsafe { (*r.stream).handle };
    perry_rt_sys::unjoin(handle);
    let code = perry_rt_sys::acknowledged(|| unsafe { canon::cancel_read(handle) });
    unwait(r);
    code
}

/// Implement `reader.cancel()` by settling any outstanding read and closing the stream.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_reader_cancel(r: *mut u8) -> *mut u8 {
    let r = reader(r);
    let promise = promise_new();
    if r.released != 0 {
        perry_rt_sys::reject_static!(
            promise,
            TYPE_ERROR,
            "Invalid state: The reader is not attached to a stream"
        );
        return promise;
    }
    if !r.reads.is_null() {
        if r.copying != 0 {
            stop_copy(r);
        }
        byob::cancel(r);
    } else {
        cancel_copy(r);
    }
    // SAFETY: readers point at their stream.
    let stream = unsafe { &mut *r.stream };
    stream.disturbed = 1;
    stream.completion = COMPLETION_NONE;
    stream.parked = core::ptr::null_mut();
    end(stream);
    if !r.pending.is_null() {
        deliver(r, core::ptr::null_mut(), 0);
    }
    resolve(promise, perry_rt_sys::UNDEFINED_BITS);
    promise
}

/// Implement `reader.releaseLock()` by rejecting any outstanding read and leaving the stream
/// open for a new reader.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_reader_release_lock(r: *mut u8) {
    let r = reader(r);
    if r.released != 0 {
        return;
    }
    let copied = if r.copying != 0 { stop_copy(r) >> 4 } else { 0 };
    if !r.reads.is_null() {
        byob::requeue(r, copied);
        byob::reject(
            r,
            perry_rt_sys::static_text!("Invalid state: Releasing reader"),
        );
    }
    // SAFETY: readers point at their stream.
    let stream = unsafe { &mut *r.stream };
    if core::ptr::eq(stream.parked, r) {
        stream.parked = core::ptr::null_mut();
    }
    if !r.pending.is_null() {
        let promise = core::mem::replace(&mut r.pending, core::ptr::null_mut());
        perry_rt_sys::reject_static!(promise, TYPE_ERROR, "Invalid state: Releasing reader");
    }
    r.released = 1;
    stream.locked = 0;
}

crate::web_getters! {
    web_read_done(result: *mut u8) -> u32 => unsafe { (*(result as *const ReadResult)).done };
    web_read_value(result: *mut u8) -> *mut u8 => unsafe { (*(result as *const ReadResult)).value };
}

/// `bytes()`/`text()`/`json()` of a body stream: read it to the end through an internal
/// reader.
pub(crate) fn drain(stream: *mut Readable, form: Form, promise: *mut u8) {
    // SAFETY: bodies keep their streams.
    if unsafe { (*stream).locked } != 0 {
        perry_rt_sys::reject_static!(
            promise,
            TYPE_ERROR,
            "Body is unusable: Body has already been read"
        );
        return;
    }
    let r = new_reader(stream);
    let drain = perry_rt_sys::object!(Drain; promise, contents);
    // SAFETY: fresh blocks.
    unsafe {
        drain.write(Drain {
            pin: 0,
            promise,
            form,
            contents: Buffer::new(),
            next: core::ptr::null_mut(),
        });
        (*r).drain = drain;
        pump(&mut *r);
    }
}

/// What a body is read as.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Form {
    Bytes,
    Text,
    Json,
}

/// Settle `promise` with a whole body read as bytes or text. The contents belong to the
/// read. (`json()` bodies are parsed by [crate::body::web_json_settle], so that programs
/// without `json()` do not link the JSON parser.)
pub(crate) fn settle_body(promise: *mut u8, form: Form, contents: &[u8]) {
    let value = if form == Form::Text {
        perry_rt_sys::from_utf8_lossy(contents, true)
    } else {
        bytes_view(contents.len() as u32, contents.as_ptr() as *mut u8)
    };
    resolve(promise, value as usize as u64);
}

/// Take the `json()` drains that read their whole body: `(promise, contents)` each.
pub(crate) fn take_parsed(mut each: impl FnMut(*mut u8, &[u8])) {
    while let Some(drain) = core::ptr::NonNull::new(lists().parsing) {
        // SAFETY: listed drains are live.
        let drain = unsafe { &mut *drain.as_ptr() };
        lists().parsing = drain.next;
        each(drain.promise, drain.contents.as_slice());
        perry_rt_sys::unpin(core::mem::take(&mut drain.pin));
    }
}

/// Whether a final read awaits acknowledgement without a completed combinator owning it.
pub(crate) fn detached_completion(stream: *mut Readable) -> bool {
    // SAFETY: fetch operations retain their body, or have not received one yet.
    !stream.is_null() && unsafe { !(*stream).parked.is_null() && detached_read(&*(*stream).parked) }
}

fn detached_read(reader: &Reader) -> bool {
    if !reader.drain.is_null() {
        // SAFETY: the reader retains its drain.
        !perry_rt_sys::cancellation_owned(unsafe { (*reader.drain).promise })
    } else if !reader.reads.is_null() {
        byob::has_detached_read(reader)
    } else {
        !perry_rt_sys::cancellation_owned(reader.pending)
    }
}

/// Outstanding read promises owned by this task. Open, unread streams are not work.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_streams_pending() -> u32 {
    let task = perry_rt_sys::task();
    let mut reader = lists().waiting;
    let mut pending = 0;
    // SAFETY: waiting readers and their streams are pinned until acknowledgement.
    unsafe {
        while !reader.is_null() {
            pending += u32::from((*(*reader).stream).task == task && detached_read(&*reader));
            reader = (*reader).next;
        }
    }
    pending
}

/// Drop a raw readable `stream<u8>` handle without constructing a `ReadableStream`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_readable_drop(handle: u32) {
    if handle != 0 {
        // SAFETY: caller transfers an owned readable stream end.
        unsafe { canon::drop_readable(handle) };
    }
}

/// Drain a `ReadableStream<Uint8Array>` to completion as a `Promise<Uint8Array>`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_readable_bytes(stream: *mut u8) -> *mut u8 {
    let source = readable(stream);
    if source.locked != 0 || source.disturbed != 0 {
        perry_rt_sys::raise_static!(
            TYPE_ERROR,
            "Invalid state: ReadableStream is locked or disturbed"
        );
        return core::ptr::null_mut();
    }
    let promise = promise_new();
    drain(source, Form::Bytes, promise);
    promise
}

/// Construct a snapshot `ReadableStream<Uint8Array>` directly from a `Uint8Array` (or null).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_readable_from_bytes(view: *mut u8) -> *mut u8 {
    if view.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: compiled code passes a `Uint8Array`.
    let source = unsafe { view_bytes(view) };
    let mut copy = Buffer::new();
    copy.extend_from_slice(source);
    let data = if source.is_empty() {
        alloc(0)
    } else {
        copy.as_slice().as_ptr() as *mut u8
    };
    snapshot_stream(data, source.len() as u32) as *mut u8
}

/// Lower a `ReadableStream<Uint8Array>` into a canonical `stream<u8>` readable handle.
///
/// Direct incoming `stream<u8>` streams with no pending completion or buffered snapshot transfer
/// their handle without copying; snapshots and piped streams pump into a fresh stream pair.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_readable_lower(stream: *mut u8) -> u32 {
    let source = readable(stream);
    if source.locked != 0 || source.disturbed != 0 {
        perry_rt_sys::raise_static!(
            TYPE_ERROR,
            "Invalid state: ReadableStream is locked or disturbed"
        );
        return 0;
    }
    source.locked = 1;
    source.disturbed = 1;
    if source.handle != 0 && source.memory.is_null() && source.completion == COMPLETION_NONE {
        let handle = source.handle;
        source.handle = 0;
        source.state = ENDED;
        perry_rt_sys::unpin(core::mem::take(&mut source.pin));
        // SAFETY: `source` is linked in `lists().readables`.
        unsafe { crate::unlink_node!(&mut lists().readables, source as *mut Readable) };
        push_rollback(
            LOWER_DIRECT,
            handle,
            source as *mut Readable,
            core::ptr::null_mut(),
            core::ptr::null_mut(),
            0,
        );
        return handle;
    }
    // SAFETY: canonical `stream.new` built-in.
    let ends = unsafe { canon::new() };
    let readable_end = ends as u32;
    let writable_end = (ends >> 32) as u32;
    if source.handle == 0 {
        let data = core::mem::replace(&mut source.memory, core::ptr::null_mut());
        let len = core::mem::replace(&mut source.memory_len, 0);
        source.state = ENDED;
        if !data.is_null() && len > 0 {
            let writer = new_stream_writer(writable_end, core::ptr::null_mut(), data, len);
            push_rollback(
                LOWER_WRITER,
                readable_end,
                source as *mut Readable,
                writer,
                data,
                len,
            );
            // SAFETY: freshly created writer.
            pump_writer(unsafe { &mut *writer });
        } else {
            // SAFETY: freshly created writable end.
            unsafe { canon::drop_writable(writable_end) };
            push_rollback(
                LOWER_EMPTY,
                readable_end,
                source as *mut Readable,
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                0,
            );
        }
        return readable_end;
    }
    let data = core::mem::replace(&mut source.memory, core::ptr::null_mut());
    let len = core::mem::replace(&mut source.memory_len, 0);
    let writer = new_stream_writer(writable_end, source, data, len);
    push_rollback(
        LOWER_WRITER,
        readable_end,
        source as *mut Readable,
        writer,
        data,
        len,
    );
    // SAFETY: freshly created writer.
    pump_writer(unsafe { &mut *writer });
    readable_end
}

/// Begin tracking lowered `stream<u8>` handles for rollback if a later boundary argument throws.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_stream_lower_mark() -> *mut u8 {
    let state = outbound();
    state.tx_depth += 1;
    state.rollback.cast()
}

/// Commit a boundary lowering transaction started by [web_stream_lower_mark].
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_stream_lower_commit(mark: *mut u8) {
    let state = outbound();
    state.tx_depth = state.tx_depth.saturating_sub(1);
    let stop = mark.cast::<LoweredNode>();
    while !state.rollback.is_null() && state.rollback != stop {
        let node = state.rollback;
        // SAFETY: node was allocated by `push_rollback`.
        unsafe {
            state.rollback = (*node).next;
            perry_rt_sys::unpin(core::mem::take(&mut (*node).pin));
        }
    }
}

/// Roll back all `stream<u8>` handles lowered since `mark` when a later boundary argument fails.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_stream_lower_rollback(mark: *mut u8) {
    let state = outbound();
    state.tx_depth = state.tx_depth.saturating_sub(1);
    let stop = mark.cast::<LoweredNode>();
    while !state.rollback.is_null() && state.rollback != stop {
        let node = state.rollback;
        // SAFETY: node was allocated by `push_rollback`.
        let (kind, handle, stream, writer, memory, memory_len, pin) = unsafe {
            state.rollback = (*node).next;
            (
                (*node).kind,
                (*node).handle,
                (*node).stream,
                (*node).writer,
                (*node).memory,
                (*node).memory_len,
                core::mem::take(&mut (*node).pin),
            )
        };
        match kind {
            LOWER_DIRECT => {
                // SAFETY: `stream` is still alive in the caller's root set.
                unsafe {
                    (*stream).handle = handle;
                    (*stream).state = OPEN;
                    (*stream).locked = 0;
                    (*stream).disturbed = 0;
                    (*stream).pin = perry_rt_sys::pin(stream.cast());
                    (*stream).next = lists().readables;
                    lists().readables = stream;
                }
            }
            LOWER_EMPTY => {
                // SAFETY: `handle` was never transferred to the host.
                unsafe {
                    canon::drop_readable(handle);
                    (*stream).state = OPEN;
                    (*stream).locked = 0;
                    (*stream).disturbed = 0;
                }
            }
            LOWER_WRITER => {
                // SAFETY: `handle` was never transferred to the host.
                unsafe { canon::drop_readable(handle) };
                let mut cur = outbound().writers;
                let mut active = false;
                // SAFETY: listed writers are live and pinned; `stream` is pinned by this node.
                unsafe {
                    while !cur.is_null() {
                        if cur == writer {
                            active = true;
                            break;
                        }
                        cur = (*cur).next;
                    }
                    let mut restored_memory = memory;
                    let mut restored_len = memory_len;
                    if active {
                        if restored_memory.is_null()
                            && !(*writer).buffer.is_null()
                            && (*writer).len > (*writer).offset
                        {
                            restored_memory = (*writer).buffer;
                            restored_len = (*writer).len;
                        }
                        cancel_and_finish_writer_for_rollback(&mut *writer);
                    }
                    if !stream.is_null() {
                        (*stream).memory = restored_memory;
                        (*stream).memory_len = restored_len;
                        (*stream).state = OPEN;
                        (*stream).locked = 0;
                        (*stream).disturbed = 0;
                    }
                }
            }
            _ => {}
        }
        perry_rt_sys::unpin(pin);
    }
}

fn new_stream_writer(
    writable: u32,
    source: *mut Readable,
    buffer: *mut u8,
    len: u32,
) -> *mut StreamWriter {
    let writer = perry_rt_sys::object!(StreamWriter; source, buffer);
    // SAFETY: freshly allocated block.
    unsafe {
        writer.write(StreamWriter {
            pin: perry_rt_sys::pin(writer.cast()),
            writable,
            source,
            buffer,
            cap: len,
            offset: 0,
            len,
            reading: 0,
            writing: 0,
            task: perry_rt_sys::task(),
            next: outbound().writers,
        });
    }
    outbound().writers = writer;
    perry_rt_sys::join(writable);
    writer
}

fn finish_writer(writer: &mut StreamWriter) {
    if writer.writable != 0 {
        perry_rt_sys::unjoin(writer.writable);
        // SAFETY: writable end owned by this writer.
        unsafe { canon::drop_writable(writer.writable) };
        writer.writable = 0;
    }
    if !writer.source.is_null() {
        // SAFETY: writer owns its source stream.
        end(unsafe { &mut *writer.source });
        writer.source = core::ptr::null_mut();
    }
    writer.buffer = core::ptr::null_mut();
    writer.reading = 0;
    writer.writing = 0;
    // SAFETY: writer is linked in `outbound().writers`.
    unsafe { crate::unlink_node!(&mut outbound().writers, writer as *mut StreamWriter) };
    perry_rt_sys::unpin(core::mem::take(&mut writer.pin));
}

unsafe fn cancel_and_finish_writer_impl(writer: &mut StreamWriter, end_source: bool) {
    if writer.writing != 0 {
        perry_rt_sys::unjoin(writer.writable);
        let handle = writer.writable;
        perry_rt_sys::acknowledged(|| unsafe { canon::cancel_write(handle) });
        writer.writing = 0;
    }
    if writer.reading != 0 && !writer.source.is_null() {
        let handle = unsafe { (*writer.source).handle };
        perry_rt_sys::unjoin(handle);
        perry_rt_sys::acknowledged(|| unsafe { canon::cancel_read(handle) });
        writer.reading = 0;
    }
    if !end_source {
        writer.source = core::ptr::null_mut();
    }
    finish_writer(writer);
}

unsafe fn cancel_and_finish_writer(writer: &mut StreamWriter) {
    unsafe { cancel_and_finish_writer_impl(writer, true) };
}

unsafe fn cancel_and_finish_writer_for_rollback(writer: &mut StreamWriter) {
    unsafe { cancel_and_finish_writer_impl(writer, false) };
}

fn pump_writer(writer: &mut StreamWriter) {
    loop {
        if writer.offset < writer.len {
            // SAFETY: `offset < len` within `writer.buffer`.
            let ptr = unsafe { writer.buffer.add(writer.offset as usize) };
            let remaining = writer.len - writer.offset;
            // SAFETY: writer stays pinned while the host reads from `buffer`.
            let code = unsafe { canon::write(writer.writable, ptr, remaining) };
            if code == perry_rt_sys::BLOCKED {
                writer.writing = 1;
                return;
            }
            let count = code >> 4;
            writer.offset += count;
            if code & 0xF != COPY_COMPLETED {
                finish_writer(writer);
                return;
            }
            continue;
        }
        if writer.source.is_null() {
            finish_writer(writer);
            return;
        }
        // SAFETY: writer owns its source stream.
        let source = unsafe { &mut *writer.source };
        if source.state != OPEN {
            finish_writer(writer);
            return;
        }
        if writer.cap < READ_SIZE {
            writer.buffer = alloc(READ_SIZE);
            writer.cap = READ_SIZE;
        }
        writer.offset = 0;
        writer.len = 0;
        // SAFETY: writer stays pinned while the host fills `buffer`.
        let code = unsafe { canon::read(source.handle, writer.buffer, READ_SIZE) };
        if code == perry_rt_sys::BLOCKED {
            writer.reading = 1;
            perry_rt_sys::join(source.handle);
            return;
        }
        let count = code >> 4;
        if code & 0xF != COPY_COMPLETED {
            end(source);
        }
        writer.len = count;
        if count == 0 && source.state != OPEN {
            finish_writer(writer);
            return;
        }
    }
}

/// Handle `EVENT_STREAM_WRITE` (and piped `EVENT_STREAM_READ`) for outbound `stream<u8>` writers.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_stream_write_event(event: u32, handle: u32, code: u32) -> u32 {
    if handle == 0 {
        return 0;
    }
    let task = perry_rt_sys::task();
    let mut w = outbound().writers;
    // SAFETY: listed writers are live and pinned.
    unsafe {
        while !w.is_null() {
            let writer = &mut *w;
            if writer.task == task
                && event == perry_rt_sys::EVENT_STREAM_WRITE
                && writer.writable == handle
            {
                if writer.writing != 0 {
                    writer.writing = 0;
                    writer.offset += code >> 4;
                    if code & 0xF != COPY_COMPLETED {
                        finish_writer(writer);
                    } else {
                        pump_writer(writer);
                    }
                    return 1;
                }
                // Downstream reader closed while waiting on an upstream piped read.
                if writer.reading != 0 && !writer.source.is_null() {
                    let source_handle = (*writer.source).handle;
                    perry_rt_sys::unjoin(source_handle);
                    perry_rt_sys::acknowledged(|| canon::cancel_read(source_handle));
                    writer.reading = 0;
                }
                finish_writer(writer);
                return 1;
            }
            if writer.task == task
                && event == perry_rt_sys::EVENT_STREAM_READ
                && writer.reading != 0
                && !writer.source.is_null()
                && (*writer.source).handle == handle
            {
                writer.reading = 0;
                perry_rt_sys::unjoin(handle);
                let count = code >> 4;
                if code & 0xF != COPY_COMPLETED {
                    end(&mut *writer.source);
                }
                writer.offset = 0;
                writer.len = count;
                pump_writer(writer);
                return 1;
            }
            w = writer.next;
        }
    }
    0
}

/// Whether the current task still has active outbound `stream<u8>` writers.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_streams_writing() -> u32 {
    let task = perry_rt_sys::task();
    let mut w = outbound().writers;
    // SAFETY: listed writers are live.
    unsafe {
        while !w.is_null() {
            if (*w).task == task {
                return 1;
            }
            w = (*w).next;
        }
    }
    0
}

/// Cancel and drop all active outbound `stream<u8>` writers of the current task.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_stream_write_close() {
    let task = perry_rt_sys::task();
    let mut w = outbound().writers;
    // SAFETY: listed writers are live and pinned.
    unsafe {
        while !w.is_null() {
            let writer = &mut *w;
            if writer.task == task {
                cancel_and_finish_writer(writer);
                w = outbound().writers;
            } else {
                w = writer.next;
            }
        }
    }
}

/// At the end of the current task: cancel its outstanding copies and drop the streams it
/// still owns, so no host handle outlives the export call.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_streams_close() {
    let task = perry_rt_sys::task();
    let mut r = lists().waiting;
    // SAFETY: listed readers and streams are live.
    unsafe {
        while !r.is_null() {
            if (*(*r).stream).task == task {
                stop_copy(&mut *r);
                r = lists().waiting;
            } else {
                r = (*r).next;
            }
        }
        let mut stream = lists().readables;
        while !stream.is_null() {
            let next = (*stream).next;
            if (*stream).task == task {
                end(&mut *stream);
            }
            stream = next;
        }
    }
}
