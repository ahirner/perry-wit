//! Imported runtime services, checked guest ranges and native substitutes.
#![no_std]

#[cfg(not(target_arch = "wasm32"))]
extern crate std;

use core::ptr;
use layout::array::{Elements::References, Header as ArrayHeader};
pub use layout::string::bytes;
pub use perry_abi::*;
pub mod guest_memory;
pub mod json;
mod wasm_imports;

#[allow(clippy::missing_safety_doc)]
mod imports {
    crate::wasm_imports!("__perry_helper" => perry_runtime::region;
        fn perry_alloc(size: u32) -> *mut u8;
        fn perry_alloc_shaped(size: u32, shape: *const u32) -> *mut u8;
        fn perry_buffer_resize(
            old: *mut u8,
            old_size: u32,
            new_size: u32,
            initialized: u32,
            shape: *const u32,
        ) -> *mut u8;
        fn perry_cabi_release(data: *mut u8);
        fn perry_operation_pin(owner: *mut u8) -> u32;
        fn perry_operation_unpin(token: u32);
        fn perry_task_current() -> *mut u8;
        fn perry_property_table() -> *mut *mut u8;
        fn perry_ephemerons(count: u32) -> *mut crate::ephemeron::Entry;
        fn perry_kept_objects() -> *mut *mut u8;
        fn perry_finalizers() -> *mut crate::ephemeron::Finalizers;
    );
    crate::wasm_imports!("__perry_helper" => perry_runtime::descriptor;
        fn perry_json_lookup(table: *const u32, count: u32, data: *const u8, len: usize) -> u32;
        fn perry_json_case(schema: *mut u8, name: *mut u8) -> *const [u32; 3];
    );
    crate::wasm_imports!("__perry_helper" => perry_runtime::string;
        fn perry_string_adopt_counted(data: *mut u8, len: u32, scalars: u32) -> *mut u8;
        fn perry_string_compare(a: *const u8, b: *const u8) -> i32;
        fn perry_string_view(string: *mut u8, from: u32, to: u32) -> *mut u8;
    );
    crate::wasm_imports!("__perry_helper" => perry_runtime::exception;
        fn perry_exception_message(exception: *mut u8) -> *mut u8;
        fn perry_exception_display_plain(exception: *mut u8) -> *mut u8;
        fn perry_exception_new(kind: u32, tag: u32, value: u64) -> *mut u8;
        fn perry_raise(kind: u32, message: *mut u8);
        fn perry_raise_with_cause(kind: u32, message: *mut u8, cause: *mut u8);
        fn perry_status() -> u32;
    );
    crate::wasm_imports!("__perry_helper" => perry_runtime::promise;
        fn perry_promise_cancellation_owned(promise: *mut u8) -> u32;
        fn perry_promise_new_typed(references: u32) -> *mut u8;
        fn perry_promise_reject(promise: *mut u8, status: i32);
        fn perry_promise_resolve(promise: *mut u8, value: u64);
        fn perry_promise_reuse(promise: *mut u8) -> *mut u8;
    );
    crate::wasm_imports!("__perry_helper" => perry_runtime::array;
        fn perry_append_slot(array: *mut u8, elements: u32, bits: u64);
        fn perry_array_hole(array: *mut u8, index: u32, references: u32);
        fn perry_array_new_typed(capacity: u32, references: u32) -> *mut u8;
        fn perry_array_grow_typed(array: *mut u8, references: u32);
    );
    crate::wasm_imports!("__perry_helper" => perry_runtime::io;
        fn perry_task_join(waitable: u32);
        fn perry_write_acknowledged(fd: u32, data: *const u8, len: u32, promise: *mut u8);
    );

    #[cfg(target_arch = "wasm32")]
    #[link(wasm_import_module = "__perry_helper")]
    unsafe extern "C" {
        pub(super) fn perry_task_resume(task: *mut u8);
        pub(super) fn number_format(value: f64, output: *mut u8) -> u32;
    }
    #[cfg(target_arch = "wasm32")]
    #[link(wasm_import_module = "$root")]
    unsafe extern "C" {
        #[link_name = "[waitable-join]"]
        pub(super) fn waitable_join(waitable: u32, set: u32);
        #[link_name = "[subtask-drop]"]
        pub(super) fn subtask_drop(subtask: u32);
        #[link_name = "[subtask-cancel]"]
        pub(super) fn subtask_cancel(subtask: u32) -> u32;
    }
    #[cfg(target_arch = "wasm32")]
    #[link(wasm_import_module = "wasi:random/random@0.3.0")]
    unsafe extern "C" {
        #[link_name = "get-random-u64"]
        pub(super) fn random_u64() -> u64;
    }
    #[cfg(target_arch = "wasm32")]
    #[link(wasm_import_module = "wasi:random/insecure@0.3.0")]
    unsafe extern "C" {
        #[link_name = "get-insecure-random-u64"]
        pub(super) fn insecure_random_u64() -> u64;
    }

    #[cfg(not(target_arch = "wasm32"))]
    extern crate std;
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) use perry_runtime::host::{subtask_cancel, subtask_drop, waitable_join};
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) unsafe fn perry_task_resume(task: *mut u8) {
        unsafe { perry_runtime::region::perry_task_resume(task.cast()) };
    }
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) unsafe fn number_format(value: f64, output: *mut u8) -> u32 {
        let text = std::format!("{value}");
        unsafe { core::ptr::copy_nonoverlapping(text.as_ptr(), output, text.len()) };
        text.len() as u32
    }
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) unsafe fn random_u64() -> u64 {
        0x0123_4567_89ab_cdef
    }
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) unsafe fn insecure_random_u64() -> u64 {
        0xfedc_ba98_7654_3210
    }
}

/// `size` bytes in the task region, 8-aligned.
#[allow(unused_unsafe)]
pub fn alloc(size: u32) -> *mut u8 {
    // SAFETY: a runtime service without preconditions.
    unsafe { imports::perry_alloc(size) }
}

pub fn new_integer(bits: u64, signed: bool) -> *mut layout::Integer {
    let result = alloc(layout::bigint::SIZE).cast::<layout::Integer>();
    // SAFETY: fresh storage for the inline magnitude, with no trailing limbs.
    unsafe { result.write(layout::Integer::from_bits(bits, signed)) };
    result
}

/// Copy bytes into fresh task storage.
pub fn copy_bytes(bytes: &[u8]) -> &'static mut [u8] {
    let len = bytes.len();
    let len32 = u32::try_from(len).expect("allocation size overflow");
    // SAFETY: a fresh, 8-aligned block of `len` bytes that nothing else references; any
    // byte pattern (including none) is a valid `MaybeUninit<u8>`.
    let storage = unsafe {
        core::slice::from_raw_parts_mut(
            alloc(len32.max(1)).cast::<core::mem::MaybeUninit<u8>>(),
            len,
        )
    };
    storage.write_copy_of_slice(bytes)
}

/// Release the host pin after a canonical payload is adopted or discarded.
///
/// # Safety
/// `data` was lowered through the component's canonical allocator.
pub unsafe fn release_canonical(data: *mut u8) {
    unsafe { imports::perry_cabi_release(data) };
}

/// Allocate an object with a static exact pointer map.
/// Collectible storage is zeroed, and task-region storage is initialized by the caller.
///
/// # Safety
/// Shape is `[stride, count, offsets...]`, valid for every instance of this allocation.
#[allow(unused_unsafe)]
pub unsafe fn alloc_shaped(size: u32, shape: &'static [u32]) -> *mut u8 {
    unsafe { imports::perry_alloc_shaped(size, shape.as_ptr()) }
}

/// [alloc_shaped], zeroed in task regions too.
///
/// # Safety
/// As [alloc_shaped].
pub unsafe fn alloc_zeroed(size: u32, shape: &'static [u32]) -> *mut u8 {
    unsafe {
        let block = alloc_shaped(size, shape);
        core::ptr::write_bytes(block, 0, size as usize);
        block
    }
}

/// Allocate a runtime-library object, tracing the listed pointer or Buffer fields.
#[macro_export]
macro_rules! object {
    ($ty:ty; $($($field:tt).+),* $(,)?) => {{
        const COUNT: usize = [$(stringify!($($field).+)),*].len();
        static SHAPE: [u32; 2 + COUNT] = [0, COUNT as u32, $(core::mem::offset_of!($ty, $($field).+) as u32),*];
        // SAFETY: callers list only pointer fields; Buffer has its pointer at offset zero.
        #[allow(unused_unsafe)]
        unsafe { $crate::alloc_shaped(core::mem::size_of::<$ty>() as u32, &SHAPE) as *mut $ty }
    }};
}

/// Raise a runtime exception of `kind` with a static UTF-8 message literal.
#[macro_export]
macro_rules! raise_static {
    ($kind:expr, $message:literal) => {
        $crate::raise($kind, $crate::static_text!($message))
    };
}

/// Reject `promise` with an exception of `kind` and a static UTF-8 message literal.
#[macro_export]
macro_rules! reject_static {
    ($promise:expr, $kind:expr, $message:literal) => {
        $crate::reject_with(
            $promise,
            $kind,
            $crate::from_static($crate::static_text!($message)),
        )
    };
}

/// Define a single-threaded guest static and its `&'static mut` accessor.
#[macro_export]
macro_rules! single_thread_global {
    ($access:ident: $ty:ty = $init:expr) => {
        fn $access() -> &'static mut $ty {
            struct Global(core::cell::UnsafeCell<$ty>);
            // SAFETY: one component instance runs on a single thread.
            unsafe impl Sync for Global {}
            static STATE: Global = Global(core::cell::UnsafeCell::new($init));
            // SAFETY: single-threaded; no reference outlives one entry point.
            unsafe { &mut *STATE.0.get() }
        }
    };
}

/// Unlink `$target` from an intrusive singly-linked list rooted at `$head` via `.next`.
#[macro_export]
macro_rules! unlink_node {
    ($head:expr, $target:expr) => {{
        let mut link: *mut _ = $head;
        while !(*link).is_null() {
            if *link == $target {
                *link = (**link).next;
                break;
            }
            link = &mut (**link).next;
        }
    }};
}

#[allow(unused_unsafe, clippy::not_unsafe_ptr_arg_deref)]
pub fn pin(owner: *mut u8) -> u32 {
    unsafe { imports::perry_operation_pin(owner) }
}
#[allow(unused_unsafe)]
pub fn unpin(token: u32) {
    unsafe { imports::perry_operation_unpin(token) };
}

/// A string over `len` bytes of valid UTF-8 at `data`, which must outlive the task.
///
/// # Safety
/// `data` must point to `len` readable bytes of valid UTF-8.
#[inline(never)]
pub unsafe fn adopt(data: *mut u8, len: u32) -> *mut u8 {
    // SAFETY: guaranteed by the caller.
    unsafe {
        let bytes = core::slice::from_raw_parts(data, len as usize);
        adopt_counted(data, len, scalars_length(bytes))
    }
}

/// Adopt immutable UTF-8 with the scalar count established by its producer.
///
/// # Safety
/// `data` contains `len` readable UTF-8 bytes with exactly `scalars` scalars and outlives the task.
pub unsafe fn adopt_counted(data: *mut u8, len: u32, scalars: u32) -> *mut u8 {
    unsafe { imports::perry_string_adopt_counted(data, len, scalars) }
}

/// # Safety
/// `from..to` names valid UTF-8 boundaries within `string`.
pub unsafe fn string_view(string: *mut u8, from: u32, to: u32) -> *mut u8 {
    unsafe { imports::perry_string_view(string, from, to) }
}

/// # Safety
/// Both pointers name live runtime strings.
pub unsafe fn string_order(a: *const u8, b: *const u8) -> core::cmp::Ordering {
    unsafe { imports::perry_string_compare(a, b) }.cmp(&0)
}

/// A string copying `bytes` (valid UTF-8) into the task region.
pub fn from_bytes(bytes: &[u8]) -> *mut u8 {
    if bytes.is_empty() {
        return from_static(static_text!(""));
    }
    let data = copy_bytes(bytes);
    // SAFETY: copied UTF-8 in task storage; the string takes ownership of the allocation.
    unsafe { adopt(data.as_mut_ptr(), data.len() as u32) }
}

/// Decode `bytes` in task storage as UTF-8, replacing ill-formed sequences with U+FFFD and
/// optionally stripping a leading UTF-8 BOM.
pub fn from_utf8_lossy(bytes: &[u8], strip_bom: bool) -> *mut u8 {
    let bytes = if strip_bom {
        bytes.strip_prefix(b"\xEF\xBB\xBF").unwrap_or(bytes)
    } else {
        bytes
    };
    if core::str::from_utf8(bytes).is_ok() {
        // SAFETY: valid UTF-8 in task storage.
        return unsafe { adopt(bytes.as_ptr() as *mut u8, bytes.len() as u32) };
    }
    let mut out = Buffer::new();
    out.reserve(bytes.len());
    for chunk in bytes.utf8_chunks() {
        out.extend_from_slice(chunk.valid().as_bytes());
        if !chunk.invalid().is_empty() {
            out.extend_from_slice("\u{FFFD}".as_bytes());
        }
    }
    unsafe { out.into_string() }
}

mod byte_buffer;
pub use byte_buffer::{
    ByteBuffer, Bytes, buffer_view, bytes_range, bytes_transfer, bytes_view, normalize_bytes,
    view_bytes,
};

/// A stream read keeps its ordinary iterator result object once it escapes to dynamic code.
#[repr(C)]
pub struct ReadResult {
    pub done: u32,
    pub value: *mut u8,
    pub boxed: *mut u8,
}

/// A string over static text.
// Always inline: the text, length and count stay constants instead of an aggregate that
// the Wasm ABI passes by reference from read-only data.
#[inline(always)]
pub fn from_static(text: StaticText) -> *mut u8 {
    // SAFETY: static UTF-8 with its scalar count.
    unsafe {
        adopt_counted(
            text.as_str().as_ptr() as *mut u8,
            text.as_str().len() as u32,
            text.scalar_len(),
        )
    }
}

/// Throw an `Error` of `kind` with `message`: the exception becomes pending, and compiled
/// code finds its status with `perry_status`.
#[inline]
pub fn raise(kind: u32, message: StaticText) {
    raise_string(kind, from_static(message));
}

/// [raise] with a message string.
#[allow(unused_unsafe, clippy::not_unsafe_ptr_arg_deref)]
pub fn raise_string(kind: u32, message: *mut u8) {
    // SAFETY: a runtime service; the message is a live string.
    unsafe { imports::perry_raise(kind, message) }
}

/// Format `value` into `output` according to ECMAScript `Number::toString`, returning the text.
pub fn number_format(value: f64, output: &mut [u8; 40]) -> &[u8] {
    // SAFETY: the number helper writes at most 40 bytes and returns their count.
    unsafe {
        let len = imports::number_format(value, output.as_mut_ptr()) as usize;
        output.get_unchecked(..len)
    }
}

/// A pending promise of the current task.
#[allow(unused_unsafe)]
pub fn promise_new() -> *mut u8 {
    promise_typed(true)
}

#[allow(unused_unsafe)]
pub fn promise_typed(references: bool) -> *mut u8 {
    // SAFETY: a runtime service without preconditions.
    unsafe { imports::perry_promise_new_typed(u32::from(references)) }
}

/// `promise` pending again if it settled and nothing waits on it, else a new promise.
#[allow(unused_unsafe, clippy::not_unsafe_ptr_arg_deref)]
pub fn promise_reuse(promise: *mut u8) -> *mut u8 {
    // SAFETY: a runtime service; a non-null argument is a promise of the current task.
    unsafe { imports::perry_promise_reuse(promise) }
}

/// Whether task cancellation assigned this promise's work to a completed combinator.
#[allow(unused_unsafe, clippy::not_unsafe_ptr_arg_deref)]
pub fn cancellation_owned(promise: *mut u8) -> bool {
    // SAFETY: runtime services pass null or a live promise of the current task.
    unsafe { imports::perry_promise_cancellation_owned(promise) != 0 }
}

/// `count` weak entries without a key.
#[allow(unused_unsafe)]
pub fn weak_entries(count: usize) -> *mut ephemeron::Entry {
    // SAFETY: fresh storage with the trace descriptor of its entries.
    unsafe {
        let entries = imports::perry_ephemerons(count as u32);
        ptr::write_bytes(entries, 0, count);
        entries
    }
}

#[allow(unused_unsafe)]
pub fn kept_objects() -> *mut *mut u8 {
    // SAFETY: the runtime supplies the current task's slot or null for a bounded region.
    unsafe { imports::perry_kept_objects() }
}

#[allow(unused_unsafe)]
pub fn finalizers() -> *mut ephemeron::Finalizers {
    // SAFETY: this service returns the active instance's queues or null for a bounded region.
    unsafe { imports::perry_finalizers() }
}

/// The runtime's root for the weak table of native object properties.
#[allow(unused_unsafe)]
pub fn property_table() -> *mut *mut u8 {
    // SAFETY: the runtime supplies the slot for the active allocation domain.
    unsafe { imports::perry_property_table() }
}

/// The current task's identity.
#[allow(unused_unsafe)]
pub fn task() -> *mut u8 {
    // SAFETY: a runtime service without preconditions.
    unsafe { imports::perry_task_current().cast() }
}

/// Fulfil `promise` with slot bits `value`.
#[allow(unused_unsafe, clippy::not_unsafe_ptr_arg_deref)]
pub fn resolve(promise: *mut u8, value: u64) {
    // SAFETY: a live promise of the current task.
    unsafe { imports::perry_promise_resolve(promise, value) }
}

/// Reject `promise` with an `Error` carrying `message`.
pub fn reject(promise: *mut u8, message: *mut u8) {
    reject_with(promise, ERROR, message);
}

/// Reject `promise` with an error of `kind` (`TYPE_ERROR`, `RANGE_ERROR`, `ERROR`).
#[allow(unused_unsafe, clippy::not_unsafe_ptr_arg_deref)]
pub fn reject_with(promise: *mut u8, kind: u32, message: *mut u8) {
    // SAFETY: runtime services; raising leaves the exception pending for the rejection, and
    // the status is taken so no compiled status check sees it.
    unsafe {
        imports::perry_raise(kind, message);
        imports::perry_status();
        imports::perry_promise_reject(promise, kind as i32);
    }
}

/// Mark element `index` of a live array a hole, extending the array with holes through it.
///
/// # Safety
/// `array` is a live array whose element representation `references` names.
pub unsafe fn array_hole(array: *mut u8, index: u32, references: u32) {
    unsafe { imports::perry_array_hole(array, index, references) }
}

/// Append a live object to an array of references.
///
/// # Safety
/// `array` is a live array of references to objects like `value`.
pub unsafe fn append_reference(array: *mut u8, value: *mut u8) {
    unsafe { imports::perry_append_slot(array, References as u32, value as u64) }
}

/// # Safety
/// Every word must have the element representation selected by `kind`. The producer receives indices in reverse order.
pub unsafe fn dense_array(
    kind: layout::array::Elements,
    len: u32,
    mut bits: impl FnMut(u32) -> u64,
) -> *mut u8 {
    // SAFETY: this exclusive allocation has room for exactly these writes.
    unsafe {
        let array = imports::perry_array_new_typed(len, kind as u32).cast::<ArrayHeader>();
        for i in (0..len).rev() {
            (*array).data.add(i as usize).write(bits(i));
        }
        (*array).len = len;
        array.cast()
    }
}

/// An exclusively owned dense array of guest references, traced through its live storage.
pub struct ReferenceArray(&'static mut ArrayHeader);

impl ReferenceArray {
    pub fn with_capacity(capacity: u32) -> Self {
        // SAFETY: the runtime returns a fresh header with aligned storage and length zero.
        unsafe { Self(&mut *imports::perry_array_new_typed(capacity, References as u32).cast()) }
    }

    pub fn push(&mut self, value: *mut u8) {
        // SAFETY: growth preserves the initialized prefix. The next slot is exclusively owned.
        unsafe {
            if self.0.len == self.0.cap {
                imports::perry_array_grow_typed(
                    core::ptr::from_mut(self.0).cast(),
                    References as u32,
                );
            }
            self.0.data.add(self.0.len as usize).write(value as u64);
            self.0.len += 1;
        }
    }

    pub fn values(&self) -> impl Iterator<Item = *mut u8> {
        // SAFETY: push initialized these slots, and the borrow prevents growth.
        unsafe { core::slice::from_raw_parts(self.0.data, self.0.len as usize) }
            .iter()
            .map(|&slot| slot as *mut u8)
    }

    pub fn finish(self) -> *mut u8 {
        core::ptr::from_mut(self.0).cast()
    }
}

pub fn array(values: impl IntoIterator<Item = *mut u8>) -> *mut u8 {
    let values = values.into_iter();
    let mut result =
        ReferenceArray::with_capacity(u32::try_from(values.size_hint().0).unwrap_or(u32::MAX));
    for value in values {
        result.push(value);
    }
    result.finish()
}

/// Append `bytes` to the task's output `fd` (0 for stdout, 1 for stderr) and settle `promise`
/// once the host accepts them.
#[allow(unused_unsafe, clippy::not_unsafe_ptr_arg_deref)]
pub fn write_acknowledged(fd: u32, bytes: &[u8], promise: *mut u8) {
    // SAFETY: a runtime service over a live slice and a pending promise.
    unsafe { imports::perry_write_acknowledged(fd, bytes.as_ptr(), bytes.len() as u32, promise) }
}

/// Join `waitable` to the current task's waitable set.
#[allow(unused_unsafe)]
pub fn join(waitable: u32) {
    // SAFETY: a runtime service on a handle of this task.
    unsafe { imports::perry_task_join(waitable) }
}

/// Leave the task's waitable set, before dropping `waitable`.
pub fn unjoin(waitable: u32) {
    // SAFETY: canonical built-in on a handle of this task.
    unsafe { imports::waitable_join(waitable, 0) }
}

/// Drop a returned subtask.
pub fn subtask_drop(subtask: u32) {
    // SAFETY: canonical built-in on a returned subtask of this task.
    unsafe { imports::subtask_drop(subtask) }
}

/// Cancel an unjoined subtask and wait for acknowledgement before releasing its storage.
pub fn subtask_cancel(subtask: u32) -> u32 {
    acknowledged(|| unsafe { imports::subtask_cancel(subtask) })
}

/// Restore the current task after a canonical cancellation that can run another callback.
pub fn acknowledged<T>(cancel: impl FnOnce() -> T) -> T {
    let current = task();
    let result = cancel();
    // SAFETY: cancellation cannot release the caller's task.
    unsafe { imports::perry_task_resume(current) };
    result
}

/// 64 bits from `wasi:random/random`.
pub fn random_u64() -> u64 {
    // SAFETY: WASI import.
    unsafe { imports::random_u64() }
}

/// 64 bits from `wasi:random/insecure`.
pub fn insecure_random_u64() -> u64 {
    // SAFETY: WASI import.
    unsafe { imports::insecure_random_u64() }
}

/// Exclusive growable storage in the module's selected allocation tier.
/// Callers finish mutation before exposing immutable views, and host borrows acknowledge before reserving capacity.
#[repr(C)]
pub struct Buffer {
    ptr: *mut u8,
    len: usize,
    cap: usize,
    shape: *const u32,
}

impl Buffer {
    pub const fn new() -> Self {
        Buffer {
            ptr: ptr::null_mut(),
            len: 0,
            cap: 0,
            shape: ptr::null(),
        }
    }

    pub fn join<'a>(parts: impl IntoIterator<Item = &'a [u8]>, separator: &[u8]) -> Self {
        let mut result = Self::new();
        for (index, part) in parts.into_iter().enumerate() {
            if index != 0 && !separator.is_empty() {
                result.extend_from_slice(separator);
            }
            if !part.is_empty() {
                result.extend_from_slice(part);
            }
        }
        result
    }

    /// Create a buffer of repeated typed entries with unused capacity zeroed before tracing.
    ///
    /// # Safety
    /// `shape` describes every entry written to this buffer, with a nonzero repetition stride.
    pub const unsafe fn with_shape(shape: &'static [u32]) -> Self {
        Self {
            ptr: ptr::null_mut(),
            len: 0,
            cap: 0,
            shape: shape.as_ptr(),
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Make room for at least `additional` more bytes.
    #[inline(never)]
    pub fn reserve(&mut self, additional: usize) {
        let required = self
            .len
            .checked_add(additional)
            .expect("buffer capacity overflow");
        if required <= self.cap {
            return;
        }
        let cap = self.cap.saturating_mul(2).max(required).max(64);
        let new_size = u32::try_from(cap).expect("buffer capacity overflow");
        // SAFETY: Buffer owns this payload exclusively; transfer callers reserve only after
        // acknowledgement. The fixed shape describes both zero-initialized capacities.
        self.ptr = unsafe {
            imports::perry_buffer_resize(
                self.ptr,
                self.cap as u32,
                new_size,
                self.len as u32,
                self.shape,
            )
        };
        self.cap = cap;
    }

    /// The reserved bytes after the contents, for a host to write into.
    pub fn spare(&mut self) -> (*mut u8, usize) {
        // SAFETY: within the block (`len <= cap`).
        (unsafe { self.ptr.add(self.len) }, self.cap - self.len)
    }

    /// Count `count` spare bytes as written.
    pub fn advance(&mut self, count: usize) {
        self.len = (self.len + count).min(self.cap);
    }

    #[inline(never)]
    pub fn extend_from_slice(&mut self, bytes: &[u8]) {
        self.reserve(bytes.len());
        // SAFETY: capacity was ensured above.
        unsafe { ptr::copy_nonoverlapping(bytes.as_ptr(), self.ptr.add(self.len), bytes.len()) };
        self.len += bytes.len();
    }

    pub fn push(&mut self, byte: u8) {
        self.extend_from_slice(&[byte]);
    }

    pub fn as_slice(&self) -> &[u8] {
        if self.len == 0 {
            return &[];
        }
        // SAFETY: `len` bytes at `ptr` are initialized.
        unsafe { core::slice::from_raw_parts(self.ptr, self.len) }
    }

    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        if self.len == 0 {
            return &mut [];
        }
        // SAFETY: `len` bytes are initialized and the buffer owns its payload exclusively.
        unsafe { core::slice::from_raw_parts_mut(self.ptr, self.len) }
    }

    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Transfer ownership of valid UTF-8 bytes in this buffer into a runtime string.
    ///
    /// # Safety
    /// `self` must contain `self.len` bytes of valid UTF-8.
    pub unsafe fn into_string(self) -> *mut u8 {
        if self.len == 0 {
            return from_static(static_text!(""));
        }
        unsafe { adopt(self.ptr, self.len as u32) }
    }
}

/// UTF-8 output assembled from runtime strings. Only the two exposed edges can pair
/// with a surrogate in a subsequent append.
#[derive(Default)]
pub struct StringBuffer {
    bytes: Buffer,
    leading_low: u16,
    trailing_high: u16,
}

impl StringBuffer {
    pub fn with_capacity(capacity: usize) -> Self {
        let mut result = Self::default();
        result.bytes.reserve(capacity);
        result
    }

    /// # Safety
    /// `string` must point to a live runtime string for the duration of this call.
    pub unsafe fn append(&mut self, string: *mut u8) {
        let header = unsafe { &*string.cast::<layout::string::Header>() };
        unsafe { self.append_prefix(string, header.len) };
    }

    /// # Safety
    /// `string` must be live and `len` a byte boundary within its UTF-8 payload.
    #[inline(never)]
    #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "string_buffer_append"))]
    pub unsafe fn append_prefix(&mut self, string: *mut u8, len: u32) {
        let header = unsafe { &*string.cast::<layout::string::Header>() };
        if len == 0 {
            return;
        }
        let mut part = unsafe { core::slice::from_raw_parts(header.data, len as usize) };
        if self.bytes.is_empty() {
            self.leading_low = header.leading_low;
        } else if let Some(scalar) =
            layout::string::paired_scalar(self.trailing_high, header.leading_low)
        {
            // Replace the last scalar of the buffer and the first scalar of the fragment.
            let mut left = unsafe { core::str::from_utf8_unchecked(self.bytes.as_slice()) }.chars();
            let mut right = unsafe { core::str::from_utf8_unchecked(part) }.chars();
            left.next_back();
            right.next();
            self.bytes.len = left.as_str().len();
            part = right.as_str().as_bytes();
            self.bytes
                .extend_from_slice(scalar.encode_utf8(&mut [0; 4]).as_bytes());
        }
        self.bytes.extend_from_slice(part);
        self.trailing_high = if len == header.len {
            header.trailing_high
        } else {
            0
        };
    }

    // The linker selects this body when no instruction can produce surrogate edges.
    #[cfg(target_arch = "wasm32")]
    #[unsafe(export_name = "string_buffer_append_utf8")]
    unsafe fn append_utf8(&mut self, string: *mut u8, len: u32) {
        if len != 0 {
            let header = unsafe { &*string.cast::<layout::string::Header>() };
            let part = unsafe { core::slice::from_raw_parts(header.data, len as usize) };
            self.bytes.extend_from_slice(part);
        }
    }

    pub fn push(&mut self, scalar: char) {
        self.bytes
            .extend_from_slice(scalar.encode_utf8(&mut [0; 4]).as_bytes());
        self.trailing_high = 0;
    }

    pub fn into_string(self) -> *mut u8 {
        unsafe {
            let string = self.bytes.into_string();
            let header = &mut *string.cast::<layout::string::Header>();
            header.leading_low = self.leading_low;
            header.trailing_high = self.trailing_high;
            string
        }
    }
}

impl Default for Buffer {
    fn default() -> Self {
        Self::new()
    }
}

/// Allocate the strict JSON parser's message from its original byte coordinates.
pub fn json_syntax_message(input: &[u8], offset: u32) -> *mut u8 {
    let mut message = Buffer::new();
    json::syntax_message(input, offset, |part| message.extend_from_slice(part));
    // SAFETY: the buffer owns valid UTF-8 and transfers its payload to the string.
    unsafe { message.into_string() }
}

/// The message of a live exception supplied by the compiler or a linked library.
#[allow(clippy::not_unsafe_ptr_arg_deref, unused_unsafe)]
pub fn exception_message(exception: *mut u8) -> *mut u8 {
    unsafe { imports::perry_exception_message(exception) }
}

/// Display a live scalar or native error. Without `FLOAT`, every thrown number is an exact integer.
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub fn exception_display<const FLOAT: bool>(exception: *mut u8) -> *mut u8 {
    use layout::exception::{Exception, TAG_NUMBER, THROWN_VALUE};
    // SAFETY: compiled code supplies a live exception with payload matching its tag.
    let thrown = unsafe { &*exception.cast::<Exception>() };
    if thrown.kind == THROWN_VALUE && thrown.tag == TAG_NUMBER {
        let value = f64::from_bits(thrown.value);
        if FLOAT {
            return from_bytes(number_format(value, &mut [0; 40]));
        }
        let integer = value as i64;
        return from_bytes(number::format_integer(
            integer.unsigned_abs(),
            integer < 0,
            10,
            &mut [0; 66],
        ));
    }
    unsafe { imports::perry_exception_display_plain(exception) }
}

/// A new native error of `kind` with the string `message`, or without a message of its own for
/// null.
#[allow(unused_unsafe)]
pub fn error(kind: u32, message: *mut u8) -> *mut u8 {
    let tag = if message.is_null() {
        layout::exception::TAG_UNDEFINED
    } else {
        TAG_STRING
    };
    unsafe { imports::perry_exception_new(kind, tag, message as usize as u64) }
}

/// Box a supported thrown value, retaining reference payloads through their runtime tag.
#[allow(unused_unsafe)]
pub fn exception_value(tag: u32, value: u64) -> *mut u8 {
    // SAFETY: helper callers select the payload representation named by tag.
    unsafe { imports::perry_exception_new(THROWN_VALUE, tag, value) }
}

/// Reject a native operation with category, code and its original path or URL.
#[allow(clippy::not_unsafe_ptr_arg_deref, unused_unsafe)]
#[inline(never)]
pub fn reject_native(
    promise: *mut u8,
    kind: u32,
    message: *mut u8,
    code: &str,
    category: &str,
    location_key: &str,
    location: &[u8],
) {
    // A string is its own JSON string node.
    let member = |key: &str, value: &[u8]| (from_bytes(key.as_bytes()), from_bytes(value));
    // SAFETY: distinct fresh keys, none an array index.
    let cause = unsafe {
        json::object::literal([
            member("code", code.as_bytes()),
            member("category", category.as_bytes()),
            member(location_key, location),
        ])
    };
    unsafe {
        imports::perry_raise_with_cause(kind, message, cause);
        imports::perry_status();
        imports::perry_promise_reject(promise, kind as i32);
    }
}

#[cfg(all(target_arch = "wasm32", feature = "scratch"))]
mod scratch {
    use core::alloc::{GlobalAlloc, Layout};

    #[link(wasm_import_module = "__perry_helper")]
    unsafe extern "C" {
        fn perry_scratch_alloc(size: usize, align: usize) -> *mut u8;
        fn perry_scratch_free(ptr: *mut u8, size: usize, align: usize);
    }

    struct Scratch;
    #[global_allocator]
    static SCRATCH: Scratch = Scratch;

    // Temporary library allocations share the core heap and never escape a guest call.
    unsafe impl GlobalAlloc for Scratch {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            unsafe { perry_scratch_alloc(layout.size(), layout.align()) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { perry_scratch_free(ptr, layout.size(), layout.align()) }
        }
    }
}
