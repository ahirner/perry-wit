//! Buffer storage, byte views and typed arrays.
//!
//! Views share a detachable owner, subarrays preserve offsets, and transfer reuses the payload.
#![no_std]

#[cfg(test)]
extern crate std;

mod data_view;
mod element;
mod typed_array;
use core::ptr;
pub use element::{bigint_bits, f16round};
use perry_rt_sys as runtime;
use perry_rt_sys::layout::ElementKind;
use perry_rt_sys::{
    ARRAY_DATA, RANGE_ERROR, alloc, bytes as string_bytes,
    number::{Number, integer, relative},
};
pub use typed_array::Elements;

use perry_rt_sys::Bytes;

fn zeroed(len: u32) -> *mut u8 {
    let data = alloc(len);
    // SAFETY: fresh block of `len` bytes.
    unsafe { ptr::write_bytes(data, 0, len as usize) };
    perry_rt_sys::bytes_view(len, data)
}

fn slice(bytes: *mut u8) -> &'static mut [u8] {
    // SAFETY: compiled code passes live views; only the attached range is mutable.
    unsafe {
        let view = &*bytes.cast::<Bytes>();
        if view.len == 0 || view.detached() {
            return &mut [];
        }
        core::slice::from_raw_parts_mut(view.data, view.len as usize)
    }
}

/// Fill a byte view from the secure WASI generator for `crypto.getRandomValues`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bytes_fill_random(bytes: *mut u8) -> *mut u8 {
    for chunk in slice(bytes).chunks_mut(8) {
        chunk.copy_from_slice(&runtime::random_u64().to_le_bytes()[..chunk.len()]);
    }
    bytes
}

fn attached(bytes: *mut u8) -> bool {
    unsafe { &*(*bytes.cast::<Bytes>()).owner }.require_attached()
}

/// The canonical boundary reads refreshed bounds after observing detachment.
///
/// # Safety
/// `view` is a live byte view.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_bytes_boundary(view: *mut u8) -> *mut u8 {
    unsafe { perry_rt_sys::normalize_bytes(view) }
}

/// `bytes.buffer` retains the buffer identity even after detachment.
///
/// # Safety
/// `view` is a live byte view.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_bytes_buffer(view: *mut u8) -> *mut u8 {
    unsafe { (*view.cast::<Bytes>()).owner.cast() }
}

/// `bytes.byteOffset` is zero after detachment.
///
/// # Safety
/// `view` is a live byte view.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_bytes_offset(view: *mut u8) -> f64 {
    unsafe {
        let view = &*view.cast::<Bytes>();
        if view.detached() {
            0.0
        } else {
            f64::from(view.offset())
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_buffer_new(length: f64) -> *mut u8 {
    unsafe { std_bytes_buffer(std_bytes_new(length)) }
}

/// `buffer.byteLength`.
///
/// # Safety
/// `buffer` is a live buffer.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_buffer_length(buffer: *mut u8) -> f64 {
    unsafe { f64::from((*buffer.cast::<perry_rt_sys::ByteBuffer>()).len) }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_buffer_detached(buffer: &runtime::ByteBuffer) -> bool {
    buffer.detached
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_buffer_transfer(
    buffer: &mut runtime::ByteBuffer,
    size: f64,
) -> *mut u8 {
    let Some(len) = runtime::layout::typed_array_bytes(integer(size), 1) else {
        offset_out_of_bounds();
        return ptr::null_mut();
    };
    if !buffer.require_attached() {
        return ptr::null_mut();
    }
    let view = if len == buffer.len {
        runtime::bytes_view(len, buffer.data)
    } else {
        let copy = zeroed(len);
        let count = buffer.len.min(len) as usize;
        // SAFETY: the source is attached and the copy has its own allocation.
        if count != 0 {
            unsafe { ptr::copy_nonoverlapping(buffer.data, slice(copy).as_mut_ptr(), count) };
        }
        copy
    };
    buffer.detach();
    unsafe { std_bytes_buffer(view) }
}

/// `new Uint8Array(buffer)` shares an attached buffer without copying its payload.
///
/// # Safety
/// `buffer` is a live buffer.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_bytes_from_buffer(buffer: *mut u8) -> *mut u8 {
    let buffer = buffer.cast::<perry_rt_sys::ByteBuffer>();
    if !unsafe { &*buffer }.require_attached() {
        return core::ptr::null_mut();
    }
    unsafe { perry_rt_sys::buffer_view(buffer, 0, (*buffer).len) }
}

/// A DataView shares the same traced owner and view header as Uint8Array.
///
/// # Safety
/// `buffer` points to a live buffer for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn std_data_view_new(
    buffer: *mut perry_rt_sys::ByteBuffer,
    offset: f64,
    length: f64,
) -> *mut u8 {
    let buffer_len = unsafe { (*buffer).len };
    let offset = integer(offset);
    if !(0..=9_007_199_254_740_991).contains(&offset) {
        offset_out_of_bounds();
        return ptr::null_mut();
    }
    if !unsafe { &*buffer }.require_attached() {
        return ptr::null_mut();
    }
    let remaining = i64::from(buffer_len) - offset;
    let length = if length.to_bits() == crate::runtime::UNDEFINED_BITS {
        remaining
    } else {
        integer(length)
    };
    if length < 0 || length > remaining {
        offset_out_of_bounds();
        return ptr::null_mut();
    }
    unsafe { perry_rt_sys::buffer_view(buffer, offset as u32, length as u32) }
}

fn offset_out_of_bounds() {
    perry_rt_sys::raise_static!(RANGE_ERROR, "offset is out of bounds");
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_offset(view: *mut u8) -> f64 {
    if attached(view) {
        f64::from(unsafe { (*view.cast::<Bytes>()).offset() })
    } else {
        0.0
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_length(view: *mut u8) -> f64 {
    if attached(view) {
        f64::from(unsafe { (*view.cast::<Bytes>()).len })
    } else {
        0.0
    }
}

fn to_uint8(value: f64) -> u8 {
    Number::Float(value).to_int32() as u8
}

fn index(position: f64) -> Option<u32> {
    let i = position as u32;
    (f64::from(i) == position).then_some(i)
}

/// `new Uint8Array(length)`.
#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_new(length: f64) -> *mut u8 {
    allocate_elements(length, ElementKind::Uint8.width())
}

fn allocate_elements(length: f64, width: u32) -> *mut u8 {
    let Some(bytes) = runtime::layout::typed_array_bytes(integer(length), width) else {
        runtime::raise_static!(RANGE_ERROR, "Invalid typed array length");
        return zeroed(0);
    };
    zeroed(bytes)
}

/// `new Uint8Array(numbers)`.
///
/// # Safety
/// `array` must be an array of numbers.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_bytes_from_array(array: *mut u8) -> *mut u8 {
    // SAFETY: array layout of `perry_runtime::array`.
    let (len, data) = unsafe {
        (
            *(array as *const u32),
            *(array.add(ARRAY_DATA as usize) as *const *const f64),
        )
    };
    let bytes = zeroed(len);
    let target = slice(bytes);
    for (index, byte) in target.iter_mut().enumerate() {
        // SAFETY: `len` slots.
        *byte = to_uint8(unsafe { *data.add(index) });
    }
    bytes
}

/// `new Uint8Array(bytes)` and `bytes.slice()`: a copy.
#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_copy(bytes: *mut u8) -> *mut u8 {
    if !attached(bytes) {
        return core::ptr::null_mut();
    }
    let source = slice(bytes);
    let copy = zeroed(source.len() as u32);
    slice(copy).copy_from_slice(source);
    copy
}

/// `bytes[index]`: the bits of a number, or of `undefined` (an `f64` sNaN payload).
#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_get(bytes: *mut u8, position: f64) -> u64 {
    Elements::bytes(bytes).get_number(position)
}

/// `bytes.join(separator)`: the decimal digits of each byte, with `separator` between them.
///
/// # Safety
/// `bytes` is a live byte view and `separator` is a live string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn std_bytes_join(
    bytes: *mut u8,
    length: f64,
    separator: *mut u8,
) -> *mut u8 {
    Elements::bytes(bytes).join(length as u32, unsafe { string_bytes(separator) })
}

/// Write `bytes[index] = value`, ignoring out-of-bounds indices per typed-array semantics.
#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_set(bytes: *mut u8, position: f64, value: f64) {
    if let Some(i) = index(position) {
        Elements::bytes(bytes).set(i, value);
    }
}

/// Validate the typed-array receiver before capturing its iteration length.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bytes_checked_length(bytes: *mut u8) -> f64 {
    Elements::bytes(bytes).checked_length()
}

/// `bytes.length` and `bytes.byteLength`.
#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_length(bytes: *mut u8) -> f64 {
    f64::from(Elements::bytes(bytes).length())
}

fn range(length: usize, start: f64, end: f64) -> (usize, usize) {
    let len = length as u64;
    let (start, end) = (relative(start, len), relative(end, len));
    (start as usize, end.max(start) as usize)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bytes_range(
    view: *mut u8,
    start: f64,
    end: f64,
    copy_length: f64,
) -> *mut u8 {
    Elements::bytes(view).range(start, end, copy_length)
}

#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_set_from(target: *mut u8, source: *mut u8, offset: f64) {
    Elements::bytes(target).set_from(Elements::bytes(source), offset)
}

#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_fill(view: *mut u8, value: f64, start: f64, end: f64) {
    Elements::bytes(view).fill_bits(u64::from(to_uint8(value)), start, end);
}

/// `new TextEncoder().encode(text)`.
///
/// # Safety
/// `string` must be a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_text_encode(string: *mut u8) -> *mut u8 {
    // SAFETY: guaranteed by the caller.
    let text = unsafe { string_bytes(string) };
    let bytes = zeroed(text.len() as u32);
    slice(bytes).copy_from_slice(text);
    bytes
}

/// Adopt mutable canonical byte storage without copying its payload.
///
/// # Safety
/// `data` is owned storage of at least `len` initialized bytes.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_bytes_adopt(len: u32, data: *mut u8) -> *mut u8 {
    perry_rt_sys::bytes_view(len, data)
}

/// Borrow existing UTF-8 storage for an outbound WIT byte list. The compiler exposes this
/// header only through its read-only byte-input type.
///
/// # Safety
/// `text` is a live Perry string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_string_byte_input(text: *mut u8) -> *mut u8 {
    let bytes = unsafe { string_bytes(text) };
    perry_rt_sys::bytes_view(bytes.len() as u32, bytes.as_ptr().cast_mut())
}
