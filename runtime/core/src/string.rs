//! Immutable UTF-8 strings with cached scalar counts and shared append storage.
//! Views retain an owner, byte offset, and length. The cached data pointer keeps boundary
//! transfers direct, and a scalar-position cursor makes sequential non-ASCII indexing linear.
use crate::layout::string::AppendBuffer as Buffer;
pub(crate) use crate::layout::string::Header as Str;
use crate::region::perry_alloc;
// The bounded runtime favours code size; collectible programs scan bulk JSON text.
#[cfg(not(feature = "collectible"))]
use crate::utf8::scalars_length;
#[cfg(feature = "collectible")]
use crate::utf8::scalars_length_wide as scalars_length;
use core::ptr;
mod utf16;

const MIN_BUFFER: u32 = 32;

#[cfg(target_arch = "wasm32")]
const _: () = {
    use crate::layout::string::{
        BUFFER, CURSOR_BYTE, CURSOR_SCALAR, DATA, FLAGS, KIND, LEN, SCALARS, SIZE,
    };
    assert!(core::mem::size_of::<Str>() == SIZE as usize);
    assert!(core::mem::offset_of!(Str, kind) == KIND as usize);
    assert!(core::mem::offset_of!(Str, flags) == FLAGS as usize);
    assert!(core::mem::offset_of!(Str, len) == LEN as usize);
    assert!(core::mem::offset_of!(Str, scalars) == SCALARS as usize);
    assert!(core::mem::offset_of!(Str, data) == DATA as usize);
    assert!(core::mem::offset_of!(Str, owner) == crate::layout::string::OWNER as usize);
    assert!(core::mem::offset_of!(Str, buffer) == BUFFER as usize);
    assert!(core::mem::offset_of!(Str, cursor_scalar) == CURSOR_SCALAR as usize);
    assert!(core::mem::offset_of!(Str, cursor_byte) == CURSOR_BYTE as usize);
};

/// Uninitialized header storage whose shape traces only the owner field.
fn header() -> *mut Str {
    #[cfg(feature = "collectible")]
    {
        static SHAPE: [u32; 3] = [0, 1, core::mem::offset_of!(Str, owner) as u32];
        // SAFETY: the map traces only the immutable payload owner.
        unsafe {
            crate::region::perry_alloc_shaped(core::mem::size_of::<Str>() as u32, SHAPE.as_ptr())
        }
        .cast()
    }
    #[cfg(not(feature = "collectible"))]
    {
        perry_alloc(core::mem::size_of::<Str>() as u32).cast()
    }
}

fn new(len: u32, scalars: u32, data: *mut u8, buffer: *mut Buffer) -> *mut u8 {
    let string = header();
    let owner = if buffer.is_null() {
        data
    } else {
        buffer.cast()
    };
    // SAFETY: freshly allocated, 8-aligned and SIZE bytes long.
    unsafe {
        string.write(Str::new(
            data,
            len,
            scalars,
            buffer,
            owner,
            (data as usize).wrapping_sub(owner as usize) as u32,
        ))
    };
    string as *mut u8
}

/// The UTF-8 bytes of a string.
///
/// # Safety
/// `string` must be a string that outlives the returned slice's use.
pub(crate) unsafe fn bytes(string: *mut u8) -> &'static [u8] {
    let string = string as *mut Str;
    // SAFETY: guaranteed by the caller.
    unsafe { core::slice::from_raw_parts((*string).data, (*string).len as usize) }
}

/// A string over static text.
// Always inline: the text, length and count stay constants instead of an aggregate that
// the Wasm ABI passes by reference from read-only data.
#[inline(always)]
pub(crate) fn from_static(text: crate::utf8::StaticText) -> *mut u8 {
    new(
        text.as_str().len() as u32,
        text.scalar_len(),
        text.as_str().as_ptr() as *mut u8,
        ptr::null_mut(),
    )
}

/// A string over `len` bytes of valid UTF-8 at `data`, which must outlive the task.
///
/// # Safety
/// `data` must point to `len` readable bytes of valid UTF-8.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_string_adopt(data: *mut u8, len: u32) -> *mut u8 {
    // SAFETY: guaranteed by the caller.
    unsafe {
        let bytes = core::slice::from_raw_parts(data, len as usize);
        perry_string_adopt_counted(data, len, scalars_length(bytes))
    }
}

/// A string over immutable UTF-8 with a scalar count computed by its producer.
///
/// # Safety
/// `data` contains `len` valid UTF-8 bytes and exactly `scalars` scalars, and outlives the task.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn perry_string_adopt_counted(
    data: *mut u8,
    len: u32,
    scalars: u32,
) -> *mut u8 {
    new(len, scalars, data, ptr::null_mut())
}

#[inline(always)]
fn append_buffer(len: u32) -> *mut Buffer {
    assert!(len <= (u32::MAX - 8) / 2, "string too long");
    let cap = (len * 2).max(MIN_BUFFER);
    let buffer = perry_alloc(crate::byte_size(cap, 1, 8)) as *mut Buffer;
    // SAFETY: the allocation reserves the header and its capacity; no collection occurs here.
    unsafe { buffer.write(Buffer { cap, used: len }) };
    buffer
}

macro_rules! trim {
    ($name:ident, $trim:ident) => {
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $name(string: *mut u8) -> *mut u8 {
            let text = unsafe { bytes(string) };
            let trimmed = perry_abi::whitespace::$trim(text);
            let start = trimmed.as_ptr() as usize - text.as_ptr() as usize;
            unsafe { perry_string_view(string, start as u32, (start + trimmed.len()) as u32) }
        }
    };
}
trim!(perry_string_trim, trim_bytes);
trim!(perry_string_trim_start, trim_start_bytes);
trim!(perry_string_trim_end, trim_end_bytes);

/// `string` itself when its header is immutable (no buffer: constants and adopted text),
/// otherwise a copy of the header. A header with a buffer is only ever reachable from the
/// value that [perry_string_concat] or [perry_string_append] returned, which is what lets
/// [perry_string_append] update it in place.
#[inline(always)]
unsafe fn shared(string: *mut Str) -> *mut u8 {
    // SAFETY: the caller passes a live string.
    unsafe {
        if (*string).buffer.is_null() {
            return string as *mut u8;
        }
        new(
            (*string).len,
            (*string).scalars,
            (*string).data,
            (*string).buffer,
        )
    }
}

unsafe fn concat<const REUSE: bool, const UNPAIRED: bool>(a: *mut u8, b: *mut u8) -> *mut u8 {
    unsafe {
        let (s, t) = (a.cast::<Str>(), b.cast::<Str>());
        if REUSE {
            if (*t).len == 0 {
                return a;
            }
            if (*s).buffer.is_null() || (*s).len == 0 {
                return perry_string_concat(a, b);
            }
        } else if (*t).len == 0 || (*s).len == 0 {
            return shared(if (*t).len == 0 { s } else { t });
        }
        append_text::<REUSE, UNPAIRED>(s, t)
    }
}

/// Copy immutable text into append storage. The suffix header is only borrowed, so it may
/// reside on the caller's stack. No collection occurs during the operation.
#[inline(always)]
unsafe fn append_text<const REUSE: bool, const UNPAIRED: bool>(
    s: *mut Str,
    suffix: *const Str,
) -> *mut u8 {
    unsafe {
        if UNPAIRED && ((*s).flags | (*suffix).flags) & crate::layout::string::UNPAIRED != 0 {
            return utf16::concat(&*s, &*suffix);
        }
        let len = crate::sequence_length((*s).len, (*suffix).len);
        let scalars = (*s).scalars + (*suffix).scalars;
        let buffer = (*s).buffer;
        if !buffer.is_null() {
            let bytes = (buffer as *mut u8).add(8);
            let at_end = (*s).data.add((*s).len as usize) == bytes.add((*buffer).used as usize);
            if at_end && (*buffer).cap - (*buffer).used >= (*suffix).len {
                ptr::copy_nonoverlapping(
                    (*suffix).data,
                    bytes.add((*buffer).used as usize),
                    (*suffix).len as usize,
                );
                (*buffer).used += (*suffix).len;
                if REUSE {
                    (*s).len = len;
                    (*s).scalars += (*suffix).scalars;
                    return s.cast();
                }
                return new(len, scalars, (*s).data, buffer);
            }
        }
        let fresh = append_buffer(len);
        let bytes = (fresh as *mut u8).add(8);
        ptr::copy_nonoverlapping((*s).data, bytes, (*s).len as usize);
        ptr::copy_nonoverlapping(
            (*suffix).data,
            bytes.add((*s).len as usize),
            (*suffix).len as usize,
        );
        if REUSE && !buffer.is_null() {
            (*s).data = bytes;
            (*s).buffer = fresh;
            (*s).owner = fresh.cast();
            (*s).offset = 8;
            (*s).cursor_scalar = 0;
            (*s).cursor_byte = 0;
            (*s).len = len;
            (*s).scalars += (*suffix).scalars;
            s.cast()
        } else {
            new(len, scalars, bytes, fresh)
        }
    }
}

unsafe fn append_scalar<const REUSE: bool, const UNPAIRED: bool>(
    string: *mut u8,
    scalar: i32,
) -> *mut u8 {
    unsafe {
        if scalar < 0 {
            return if REUSE { string } else { shared(string.cast()) };
        }
        if UNPAIRED && (0xd800..=0xdfff).contains(&scalar) {
            let unit = utf16::perry_string_surrogate(f64::from(scalar));
            return append_text::<REUSE, UNPAIRED>(string.cast(), unit.cast());
        }
        let scalar = char::from_u32_unchecked(scalar as u32);
        let mut bytes = [0; 4];
        let len = scalar.encode_utf8(&mut bytes).len() as u32;
        let suffix = Str::new(
            bytes.as_mut_ptr(),
            len,
            1,
            ptr::null_mut(),
            ptr::null_mut(),
            0,
        );
        append_text::<REUSE, UNPAIRED>(string.cast(), &suffix)
    }
}

// A consuming append may reuse the left header. The linker selects the UTF-8 entry
// when the program has no producer of isolated UTF-16 units.
macro_rules! string_join {
    ($name:ident, $utf8:ident, $join:ident, $reuse:literal, $suffix:ty) => {
        #[inline(never)]
        #[unsafe(no_mangle)]
        pub(crate) unsafe extern "C" fn $name(left: *mut u8, right: $suffix) -> *mut u8 {
            unsafe { $join::<$reuse, true>(left, right) }
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $utf8(left: *mut u8, right: $suffix) -> *mut u8 {
            unsafe { $join::<$reuse, false>(left, right) }
        }
    };
}

string_join!(
    perry_string_concat,
    perry_string_concat_utf8,
    concat,
    false,
    *mut u8
);
string_join!(
    perry_string_append,
    perry_string_append_utf8,
    concat,
    true,
    *mut u8
);
string_join!(
    perry_string_scalar_concat,
    perry_string_scalar_concat_utf8,
    append_scalar,
    false,
    i32
);
string_join!(
    perry_string_scalar_append,
    perry_string_scalar_append_utf8,
    append_scalar,
    true,
    i32
);

/// Compare two strings in Unicode scalar order (the byte order of valid UTF-8):
/// negative, zero or positive. Null (`undefined` in `string | undefined`) equals only null.
///
/// # Safety
/// Both arguments must be strings or null.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn perry_string_compare(a: *const u8, b: *const u8) -> i32 {
    unsafe { compare::<true>(a, b) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn perry_string_compare_utf8(a: *const u8, b: *const u8) -> i32 {
    unsafe { compare::<false>(a, b) }
}

unsafe fn compare<const UNPAIRED: bool>(a: *const u8, b: *const u8) -> i32 {
    if a == b {
        return 0;
    }
    if a.is_null() || b.is_null() {
        return 1;
    }
    let (a, b) = (a.cast::<Str>(), b.cast::<Str>());
    unsafe {
        if UNPAIRED && ((*a).flags | (*b).flags) & crate::layout::string::UNPAIRED != 0 {
            return (*a).code_points().cmp((*b).code_points()) as i32;
        }
    }
    // SAFETY: the caller passes live strings of valid UTF-8.
    let (a, b) = unsafe {
        (
            core::slice::from_raw_parts((*a).data, (*a).len as usize),
            core::slice::from_raw_parts((*b).data, (*b).len as usize),
        )
    };
    compare_bytes(a, b)
}

/// Compare whole words, then the earliest differing byte in little-endian memory order.
fn compare_bytes(a: &[u8], b: &[u8]) -> i32 {
    let common = a.len().min(b.len());
    let (a_words, a_tail) = a[..common].as_chunks::<8>();
    let (b_words, b_tail) = b[..common].as_chunks::<8>();
    for (&a, &b) in a_words.iter().zip(b_words) {
        let (a, b) = (u64::from_le_bytes(a), u64::from_le_bytes(b));
        if a != b {
            let shift = (a ^ b).trailing_zeros() & !7;
            return ((a >> shift) & 255) as i32 - ((b >> shift) & 255) as i32;
        }
    }
    for (&a, &b) in a_tail.iter().zip(b_tail) {
        if a != b {
            return i32::from(a) - i32::from(b);
        }
    }
    match a.len().cmp(&b.len()) {
        core::cmp::Ordering::Less => -1,
        core::cmp::Ordering::Equal => 0,
        core::cmp::Ordering::Greater => 1,
    }
}

/// Shared immutable substring over byte boundaries.
///
/// # Safety
/// `[from, to]` are ordered UTF-8 boundaries in a live string.
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn perry_string_view(string: *mut u8, from: u32, to: u32) -> *mut u8 {
    unsafe { view::<true>(string, from, to) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn perry_string_view_utf8(string: *mut u8, from: u32, to: u32) -> *mut u8 {
    unsafe { view::<false>(string, from, to) }
}

unsafe fn view<const UNPAIRED: bool>(string: *mut u8, from: u32, to: u32) -> *mut u8 {
    unsafe {
        let source = &*(string as *const Str);
        let scalars = scalars_length(core::slice::from_raw_parts(
            source.data.add(from as usize),
            (to - from) as usize,
        ));
        let view = header();
        view.write(Str::new(
            source.data.add(from as usize),
            to - from,
            scalars,
            source.buffer,
            source.owner,
            source.offset + from,
        ));
        if UNPAIRED {
            (*view).flags = source.flags & crate::layout::string::UNPAIRED;
            if (*view).flags != 0 && (*view).unpaired().is_empty() {
                (*view).flags = 0;
            }
        }
        view.cast()
    }
}

#[cfg(test)]
mod tests {
    use super::compare_bytes;

    #[test]
    fn comparison_matches_byte_order_across_lengths_and_alignments() {
        let original = [b'a'; 80];
        for offset in 0..8 {
            for length in 0..40 {
                let a = &original[offset..offset + length];
                for other_length in 0..40 {
                    let mut storage = original;
                    let b = &mut storage[7 - offset..7 - offset + other_length];
                    assert_eq!(compare_bytes(a, b).cmp(&0), a.cmp(b));
                    for index in 0..other_length {
                        for byte in [0, 1, b'Z', b'b', 127, 128, 255] {
                            b[index] = byte;
                            assert_eq!(compare_bytes(a, b).cmp(&0), a.cmp(b));
                            assert_eq!(compare_bytes(b, a).cmp(&0), (&*b).cmp(a));
                            b[index] = b'a';
                        }
                    }
                }
            }
        }
    }
}
