//! Byte views and UTF-8 codecs.
//!
//! Views share a detachable owner, subarrays preserve offsets, and transfer reuses the payload.
#![no_std]

#[cfg(test)]
extern crate std;

mod decoder;
use core::ptr;
use perry_rt_sys as runtime;
use perry_rt_sys::{
    ARRAY_DATA, RANGE_ERROR, alloc, bytes as string_bytes,
    number::{integer, relative},
};

use perry_rt_sys::{Buffer, Bytes};

/// Largest supported typed-array length.
const MAX: u64 = 1 << 30;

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

/// The `N` bytes at `offset` in `view`. An offset ToIndex rejects, or one past the end of the
/// view, raises the RangeError with `message`: `builtins.ts` passes Node's text, so that only a
/// program that reads a DataView holds it.
fn word_address<const N: usize>(
    view: *mut u8,
    offset: f64,
    message: *mut u8,
) -> Option<*mut [u8; N]> {
    let offset = integer(offset);
    if offset >= 0 && !attached(view) {
        return None;
    }
    // The view's bounds are relative to its own data pointer.
    let view = unsafe { &*view.cast::<Bytes>() };
    if !(0..=i64::from(view.len) - N as i64).contains(&offset) {
        runtime::raise_string(RANGE_ERROR, message);
        return None;
    }
    Some(unsafe { view.data.add(offset as usize).cast() })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_get_u32(
    view: *mut u8,
    offset: f64,
    little: u32,
    message: *mut u8,
) -> f64 {
    let Some(address) = word_address(view, offset, message) else {
        return 0.0;
    };
    let bytes = unsafe { address.read() };
    f64::from(if little != 0 {
        u32::from_le_bytes(bytes)
    } else {
        u32::from_be_bytes(bytes)
    })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_get_i32(
    view: *mut u8,
    offset: f64,
    little: u32,
    message: *mut u8,
) -> f64 {
    f64::from(std_data_view_get_u32(view, offset, little, message) as u32 as i32)
}

fn write_bytes<const N: usize>(
    view: *mut u8,
    offset: f64,
    little: u32,
    message: *mut u8,
    mut bytes: [u8; N],
) {
    if let Some(address) = word_address(view, offset, message) {
        if little != 0 {
            bytes.reverse();
        }
        unsafe { address.write(bytes) }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_set_u32(
    view: *mut u8,
    offset: f64,
    value: f64,
    little: u32,
    message: *mut u8,
) {
    let word = to_uint32(value);
    write_bytes(view, offset, little, message, word.to_be_bytes())
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_data_view_set_f64(
    view: *mut u8,
    offset: f64,
    value: f64,
    little: u32,
    message: *mut u8,
) {
    write_bytes(view, offset, little, message, value.to_be_bytes())
}

fn to_uint32(value: f64) -> u32 {
    (libm::trunc(value) % 4_294_967_296.0) as i64 as u32
}

fn to_uint8(value: f64) -> u8 {
    to_uint32(value) as u8
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ElementKind {
    Uint8,
    Int32,
}

trait Element<const WIDTH: usize> {
    const WIDTH: u32 = WIDTH as u32;

    fn slots(view: *mut u8) -> &'static mut [[u8; WIDTH]] {
        slice(view).as_chunks_mut::<WIDTH>().0
    }

    fn encode(value: f64) -> [u8; WIDTH];
    fn decode(bytes: [u8; WIDTH]) -> f64;
    fn append(text: &mut Buffer, bytes: [u8; WIDTH]);
}

impl Element<1> for u8 {
    fn encode(value: f64) -> [u8; 1] {
        [to_uint8(value)]
    }
    fn decode([byte]: [u8; 1]) -> f64 {
        f64::from(byte)
    }

    fn append(text: &mut Buffer, [byte]: [u8; 1]) {
        let digits = [byte / 100, byte / 10 % 10, byte % 10].map(|digit| b'0' + digit);
        let leading = usize::from(byte < 100) + usize::from(byte < 10);
        text.extend_from_slice(digits.get(leading..).unwrap_or_default());
    }
}

impl Element<4> for i32 {
    fn encode(value: f64) -> [u8; 4] {
        to_uint32(value).to_le_bytes()
    }
    fn decode(bytes: [u8; 4]) -> f64 {
        f64::from(i32::from_le_bytes(bytes))
    }

    fn append(text: &mut Buffer, bytes: [u8; 4]) {
        let value = i32::from_le_bytes(bytes);
        text.extend_from_slice(perry_rt_sys::number::format_integer(
            u64::from(value.unsigned_abs()),
            value < 0,
            10,
            &mut [0; 66],
        ));
    }
}

macro_rules! element {
    ($kind:expr, |$ty:ident| $body:expr) => {
        match $kind {
            ElementKind::Uint8 => {
                type $ty = u8;
                $body
            }
            ElementKind::Int32 => {
                type $ty = i32;
                $body
            }
        }
    };
}

impl ElementKind {
    fn width(self) -> u32 {
        element!(self, |E| E::WIDTH)
    }

    pub fn view(self, raw: *mut u8) -> Elements {
        Elements { raw, kind: self }
    }
}

/// Integer-indexed elements of a live byte view. Length and access observe detachment.
#[derive(Clone, Copy)]
pub struct Elements {
    pub raw: *mut u8,
    kind: ElementKind,
}

impl Elements {
    pub fn length(self) -> u32 {
        slice(self.raw).len() as u32 / self.kind.width()
    }

    pub fn checked_length(self) -> f64 {
        if attached(self.raw) {
            f64::from(self.length())
        } else {
            0.0
        }
    }

    #[inline(always)]
    pub fn subarray(self, start: f64, end: f64) -> *mut u8 {
        if !attached(self.raw) {
            return ptr::null_mut();
        }
        let (start, end) = range(self.length() as usize, start, end);
        let width = self.kind.width();
        // SAFETY: element bounds lie inside the attached source view.
        unsafe {
            perry_rt_sys::bytes_subview(
                self.raw,
                start as u32 * width,
                (end - start) as u32 * width,
            )
        }
    }

    #[inline(always)]
    pub fn fill(self, value: f64, start: f64, end: f64) {
        if attached(self.raw) {
            element!(self.kind, |E| {
                let slots = E::slots(self.raw);
                let (start, end) = range(slots.len(), start, end);
                let encoded = E::encode(value);
                for slot in slots.iter_mut().take(end).skip(start) {
                    *slot = encoded;
                }
            });
        }
    }

    #[inline(always)]
    pub fn set_from(self, source: Self, offset: f64) {
        // SAFETY: the receiver and source stay live throughout the copy.
        let Some(target) = (unsafe { Bytes::attached_view(self.raw) }) else {
            return;
        };
        let Some(from) = (unsafe { Bytes::attached_view(source.raw) }) else {
            return;
        };
        let offset = integer(offset);
        let length = from.len / source.kind.width();
        let capacity = target.len / self.kind.width();
        if offset < 0 || offset as u64 + u64::from(length) > u64::from(capacity) {
            offset_out_of_bounds();
            return;
        }
        let offset = offset as u32;
        if self.kind == source.kind {
            // SAFETY: both ranges are attached and in bounds. They can overlap.
            unsafe {
                let to = target
                    .data
                    .add(offset as usize * self.kind.width() as usize);
                ptr::copy(from.data, to, from.len as usize);
            }
            return;
        }
        let source = if target.owner == from.owner {
            source.kind.view(std_bytes_copy(source.raw))
        } else {
            source
        };
        for i in 0..length {
            if let Some(value) = source.get(i) {
                self.set(offset + i, value);
            }
        }
    }

    #[inline(always)]
    pub fn join(self, separator: &[u8]) -> *mut u8 {
        if !attached(self.raw) {
            return ptr::null_mut();
        }
        let mut text = Buffer::new();
        element!(self.kind, |E| {
            let slots = E::slots(self.raw);
            for (index, &slot) in slots.iter().enumerate() {
                if index > 0 {
                    text.extend_from_slice(separator);
                }
                E::append(&mut text, slot);
            }
        });
        unsafe { text.into_string() }
    }

    pub fn get(self, index: u32) -> Option<f64> {
        element!(self.kind, |E| {
            let slots = E::slots(self.raw);
            slots.get(index as usize).copied().map(E::decode)
        })
    }

    pub fn set(self, index: u32, value: f64) {
        element!(self.kind, |E| {
            let slots = E::slots(self.raw);
            if let Some(slot) = slots.get_mut(index as usize) {
                *slot = E::encode(value);
            }
        });
    }

    fn get_number(self, position: f64) -> u64 {
        index(position)
            .and_then(|i| self.get(i))
            .map_or(runtime::UNDEFINED_BITS, f64::to_bits)
    }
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
    let length = integer(length);
    if !(0..=(MAX / u64::from(width)) as i64).contains(&length) {
        perry_rt_sys::raise_static!(RANGE_ERROR, "Invalid typed array length");
        return zeroed(0);
    }
    zeroed(length as u32 * width)
}

#[unsafe(no_mangle)]
pub extern "C" fn std_int32_array_new(length: f64) -> *mut u8 {
    allocate_elements(length, ElementKind::Int32.width())
}

#[unsafe(no_mangle)]
pub extern "C" fn std_int32_array_length(view: *mut u8) -> f64 {
    f64::from(ElementKind::Int32.view(view).length())
}

#[unsafe(no_mangle)]
pub extern "C" fn std_int32_array_get(view: *mut u8, position: f64) -> u64 {
    ElementKind::Int32.view(view).get_number(position)
}

#[unsafe(no_mangle)]
pub extern "C" fn std_int32_array_set(view: *mut u8, position: f64, value: f64) {
    if let Some(i) = index(position) {
        ElementKind::Int32.view(view).set(i, value);
    }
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
    ElementKind::Uint8.view(bytes).get_number(position)
}

/// `bytes.join(separator)`: the decimal digits of each byte, with `separator` between them.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bytes_join(bytes: *mut u8, separator: *mut u8) -> *mut u8 {
    ElementKind::Uint8
        .view(bytes)
        .join(unsafe { string_bytes(separator) })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_int32_array_join(view: *mut u8, separator: *mut u8) -> *mut u8 {
    ElementKind::Int32
        .view(view)
        .join(unsafe { string_bytes(separator) })
}

/// Write `bytes[index] = value`, ignoring out-of-bounds indices per typed-array semantics.
#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_set(bytes: *mut u8, position: f64, value: f64) {
    if let Some(i) = index(position) {
        ElementKind::Uint8.view(bytes).set(i, value);
    }
}

/// Validate the typed-array receiver before capturing its iteration length.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bytes_checked_length(bytes: *mut u8) -> f64 {
    ElementKind::Uint8.view(bytes).checked_length()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_int32_array_checked_length(view: *mut u8) -> f64 {
    ElementKind::Int32.view(view).checked_length()
}

/// `bytes.length` and `bytes.byteLength`.
#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_length(bytes: *mut u8) -> f64 {
    f64::from(ElementKind::Uint8.view(bytes).length())
}

fn range(length: usize, start: f64, end: f64) -> (usize, usize) {
    let len = length as u64;
    let (start, end) = (relative(start, len), relative(end, len));
    (start as usize, end.max(start) as usize)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bytes_subarray(view: *mut u8, start: f64, end: f64) -> *mut u8 {
    ElementKind::Uint8.view(view).subarray(start, end)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_int32_array_subarray(view: *mut u8, start: f64, end: f64) -> *mut u8 {
    ElementKind::Int32.view(view).subarray(start, end)
}

#[unsafe(no_mangle)]
pub extern "C" fn std_bytes_set_from(target: *mut u8, source: *mut u8, offset: f64) {
    ElementKind::Uint8
        .view(target)
        .set_from(ElementKind::Uint8.view(source), offset)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_int32_array_set_from(target: *mut u8, source: *mut u8, offset: f64) {
    ElementKind::Int32
        .view(target)
        .set_from(ElementKind::Int32.view(source), offset)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bytes_fill(view: *mut u8, value: f64, start: f64, end: f64) {
    ElementKind::Uint8.view(view).fill(value, start, end);
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_int32_array_fill(view: *mut u8, value: f64, start: f64, end: f64) {
    ElementKind::Int32.view(view).fill(value, start, end);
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
