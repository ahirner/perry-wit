use super::{
    Bytes, ElementKind, allocate_elements, attached, index, integer, offset_out_of_bounds, range,
    runtime, slice, std_bytes_copy,
};
use core::ptr;
use runtime::{
    Buffer, ByteBuffer,
    layout::Integer,
    messages::{self, Message},
};

use crate::element::ElementCodec;

#[derive(Clone, Copy)]
pub struct Elements {
    pub raw: *mut u8,
    pub kind: ElementKind,
}

impl Elements {
    pub fn bytes(raw: *mut u8) -> Self {
        ElementKind::Uint8.view(raw)
    }

    pub fn length(self) -> u32 {
        unsafe { runtime::view_bytes(self.raw) }.len() as u32 / self.kind.width()
    }

    pub fn checked_length(self) -> f64 {
        if attached(self.raw) {
            f64::from(self.length())
        } else {
            0.0
        }
    }

    /// # Safety
    /// The caller roots the target buffer and the original view.
    pub unsafe fn on_buffer(self, buffer: *mut ByteBuffer) -> *mut u8 {
        if !attached(self.raw) {
            return ptr::null_mut();
        }
        let offset = unsafe { (*self.raw.cast::<Bytes>()).offset() };
        unsafe { std_typed_array_new(buffer, offset.into(), self.length().into(), self.kind) }
    }

    /// `slice` captures the length before converting its arguments. Only a
    /// non-empty copy needs the source to stay attached after conversion.
    #[inline(always)]
    pub fn range(self, start: f64, end: f64, copy_length: f64) -> *mut u8 {
        let copy = copy_length.to_bits() != runtime::UNDEFINED_BITS;
        let length = if copy {
            copy_length as usize
        } else {
            self.length() as usize
        };
        let (start, end) = range(length, start, end);
        if (!copy || end > start) && !attached(self.raw) {
            return ptr::null_mut();
        }
        let width = self.kind.width();
        let offset = start as u32 * width;
        let len = (end - start) as u32 * width;
        // SAFETY: the fixed buffer retains the captured bounds while attached.
        unsafe { runtime::bytes_range(self.raw, offset, len, copy) }
    }

    pub fn fill_bits(self, bits: u64, start: f64, end: f64) {
        if !attached(self.raw) {
            return;
        }
        let (start, end) = range(self.length() as usize, start, end);
        let width = self.kind.width() as usize;
        let encoded = bits.to_le_bytes();
        for slot in slice(self.raw)[start * width..end * width].chunks_exact_mut(width) {
            slot.copy_from_slice(&encoded[..width]);
        }
    }

    #[inline(always)]
    pub fn set_from(self, source: Self, offset: f64) {
        let offset = integer(offset);
        if offset < 0 {
            offset_out_of_bounds();
            return;
        }
        let Some(target) = (unsafe { Bytes::attached_view(self.raw) }) else {
            return;
        };
        let Some(from) = (unsafe { Bytes::attached_view(source.raw) }) else {
            return;
        };
        let length = from.len / source.kind.width();
        let capacity = target.len / self.kind.width();
        if offset as u64 + u64::from(length) > u64::from(capacity) {
            offset_out_of_bounds();
            return;
        }
        if self.kind.bigint() != source.kind.bigint() {
            runtime::raise(runtime::TYPE_ERROR, messages::text(Message::MixedBigInt));
            return;
        }
        let offset = offset as u32;
        if self.kind == source.kind || self.kind.bigint() {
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

    /// Converting the separator can detach the array after its length was captured.
    pub fn join(self, length: u32, separator: &[u8]) -> *mut u8 {
        let mut text = Buffer::new();
        for i in 0..length {
            if i > 0 {
                text.extend_from_slice(separator);
            }
            let Some(bits) = self.bits(i) else { continue };
            if self.kind.bigint() {
                let value = Integer::from_bits(bits, self.kind == ElementKind::BigInt64);
                text.extend_from_slice(runtime::number::format_integer(
                    value.magnitude,
                    value.negative != 0,
                    10,
                    &mut [0; 66],
                ));
            } else if self.kind == ElementKind::Uint8 {
                let byte = bits as u8;
                let digits = [byte / 100, byte / 10 % 10, byte % 10].map(|digit| b'0' + digit);
                let leading = usize::from(byte < 100) + usize::from(byte < 10);
                text.extend_from_slice(&digits[leading..]);
            } else {
                text.extend_from_slice(runtime::number_format(
                    self.kind.decode(bits),
                    &mut [0; 40],
                ));
            }
        }
        unsafe { text.into_string() }
    }

    fn bits(self, index: u32) -> Option<u64> {
        let width = self.kind.width() as usize;
        let start = (index as usize).checked_mul(width)?;
        let bytes = unsafe { runtime::view_bytes(self.raw) }
            .get(start..)?
            .get(..width)?;
        let mut bits = [0; 8];
        bits[..width].copy_from_slice(bytes);
        Some(u64::from_le_bytes(bits))
    }

    pub fn get(self, index: u32) -> Option<f64> {
        self.bits(index).map(|bits| self.kind.decode(bits))
    }

    pub fn get_bigint(self, index: u32) -> Option<*mut Integer> {
        self.bits(index)
            .map(|bits| perry_rt_sys::new_integer(bits, self.kind == ElementKind::BigInt64))
    }

    pub fn set_bits(self, index: u32, bits: u64) {
        let width = self.kind.width() as usize;
        let bytes = slice(self.raw);
        if (index as usize) < bytes.len() / width {
            let start = index as usize * width;
            bytes[start..start + width].copy_from_slice(&bits.to_le_bytes()[..width]);
        }
    }

    pub fn set(self, index: u32, value: f64) {
        self.set_bits(index, self.kind.encode(value))
    }

    pub fn fill(self, value: f64, start: f64, end: f64) {
        self.fill_bits(self.kind.encode(value), start, end)
    }

    pub(crate) fn get_number(self, position: f64) -> u64 {
        index(position)
            .and_then(|i| self.get(i))
            .map_or(runtime::UNDEFINED_BITS, f64::to_bits)
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_typed_array_new(
    buffer: *mut ByteBuffer,
    offset: f64,
    length: f64,
    kind: ElementKind,
) -> *mut u8 {
    let width = kind.width();
    if buffer.is_null() {
        return allocate_elements(length, width);
    }
    let offset = integer(offset);
    let count = integer(length);
    if offset < 0 || offset % i64::from(width) != 0 || !(0..=9_007_199_254_740_991).contains(&count)
    {
        offset_out_of_bounds();
        return ptr::null_mut();
    }
    let owner = unsafe { &*buffer };
    if !owner.require_attached() {
        return ptr::null_mut();
    }
    let remaining = i64::from(owner.len) - offset;
    let size = if length.to_bits() == runtime::UNDEFINED_BITS {
        remaining
    } else {
        count * i64::from(width)
    };
    if size < 0 || size > remaining || size % i64::from(width) != 0 {
        offset_out_of_bounds();
        return ptr::null_mut();
    }
    unsafe { runtime::buffer_view(buffer, offset as u32, size as u32) }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_range(
    view: *mut u8,
    start: f64,
    end: f64,
    copy_length: f64,
    kind: ElementKind,
) -> *mut u8 {
    kind.view(view).range(start, end, copy_length)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_length(view: *mut u8, kind: ElementKind) -> f64 {
    f64::from(kind.view(view).length())
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_checked_length(view: *mut u8, kind: ElementKind) -> f64 {
    kind.view(view).checked_length()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_get(
    view: *mut u8,
    position: f64,
    kind: ElementKind,
) -> u64 {
    kind.view(view).get_number(position)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_set(
    view: *mut u8,
    position: f64,
    value: f64,
    kind: ElementKind,
) {
    if let Some(i) = index(position) {
        kind.view(view).set(i, value);
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_bigint_get(
    view: *mut u8,
    position: f64,
    kind: ElementKind,
) -> *mut Integer {
    index(position)
        .and_then(|i| kind.view(view).get_bigint(i))
        .unwrap_or(ptr::null_mut())
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_bigint_set(
    view: *mut u8,
    position: f64,
    value: &Integer,
    kind: ElementKind,
) {
    if let Some(i) = index(position) {
        kind.view(view).set_bits(i, value.bits());
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_fill(
    view: *mut u8,
    value: f64,
    start: f64,
    end: f64,
    kind: ElementKind,
) {
    kind.view(view).fill(value, start, end)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_bigint_fill(
    view: *mut u8,
    value: &Integer,
    start: f64,
    end: f64,
    kind: ElementKind,
) {
    kind.view(view).fill_bits(value.bits(), start, end)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_set_from(
    target: *mut u8,
    source: *mut u8,
    offset: f64,
    kind: ElementKind,
) {
    kind.view(target).set_from(kind.view(source), offset)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_typed_array_join(
    view: *mut u8,
    length: f64,
    separator: *mut u8,
    kind: ElementKind,
) -> *mut u8 {
    kind.view(view)
        .join(length as u32, unsafe { runtime::bytes(separator) })
}
