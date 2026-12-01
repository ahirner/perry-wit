//! Allocation-free JSON conventions shared by compiler passes and linked standard libraries.
pub mod kind {
    pub const ABSENT: u32 = 0;
    pub const NULL: u32 = 1;
    pub const BOOLEAN: u32 = 2;
    pub const NUMBER: u32 = 3;
    pub const STRING: u32 = 4;
    pub const ARRAY: u32 = 5;
    pub const OBJECT: u32 = 6;
    pub const EXCEPTION: u32 = 7;
    pub const INT64: u32 = 9;
    pub const UINT64: u32 = 10;
    pub const VIEW: u32 = 11;
    pub const BIGINT: u32 = 12;
    pub const UNDEFINED: u32 = 13;
    pub const FUNCTION: u32 = 14;
    pub const SYMBOL: u32 = 15;
    pub const MEMBER: u32 = 16;
}
pub mod function {
    pub const INDEX: usize = 8;
    pub const CONSTRUCTIBLE: usize = 12;
    pub const ENVIRONMENT: usize = 16;
    pub const PROPERTIES: usize = 20;
    pub const LENGTH: usize = super::METADATA;
}
pub const PROTOTYPE_OFFSET: usize = 12;
pub mod member {
    pub const VALUE: usize = 8;
    pub const SETTER: usize = 16;
    pub const ENUMERABLE: u32 = 1;
    pub const ACCESSOR: u32 = 2;
    pub const SYMBOL_KEY: u32 = 4;
    pub const NATIVE_FIELD: u32 = 8;
    pub const READ_ONLY: u32 = 16;
    pub const PERMANENT: u32 = 32;
}
pub const MAX_DEPTH: u32 = 128;
pub const MEMBER_COUNT: usize = 20;
/// A `STRING` node's key hash with [HASHED] set, which compiled property names carry; zero
/// when lookups compute it.
pub const HASH: usize = 4;
pub const HASHED: u32 = 1 << 31;
pub const METADATA: usize = 28;
pub const NODE_BYTES: u32 = 32;
pub use crate::layout::record::PACKED_FIELDS;
const ONES: u64 = 0x0101_0101_0101_0101;
const HIGHS: u64 = 0x8080_8080_8080_8080;

#[inline]
pub fn key_cmp(left: &[u8], right: &[u8]) -> core::cmp::Ordering {
    left.len().cmp(&right.len()).then_with(|| left.cmp(right))
}

/// Small records keep a sequence of one-based field indices in their header word.
pub fn append_field(mut order: u32, field: u32) -> u32 {
    assert!(field < PACKED_FIELDS as u32, "packed record field");
    let field = field + 1;
    for shift in (0..32).step_by(4) {
        let previous = (order >> shift) & 15;
        if previous == field {
            return order;
        }
        if previous == 0 {
            order |= field << shift;
            return order;
        }
    }
    panic!("packed record order is full")
}

/// Deletion removes the field's position, so a later insertion can append it.
pub fn remove_field(mut order: u32, field: u32) -> u32 {
    let mut kept = 0;
    let mut shift = 0;
    while order != 0 {
        let next = order & 15;
        if next != field + 1 {
            kept |= next << shift;
            shift += 4;
        }
        order >>= 4;
    }
    kept
}

/// The 24-bit hash of a string key, stored beside the key in object layouts.
pub fn key_hash(bytes: &[u8]) -> u32 {
    let full = bytes.iter().fold(0x811c_9dc5u32, |hash, &byte| {
        (hash ^ u32::from(byte)).wrapping_mul(0x0100_0193)
    });
    fold_hash(full)
}

/// A 32-bit hash folded to the 24 bits a layout entry keeps.
pub fn fold_hash(full: u32) -> u32 {
    (full ^ (full >> 24)) & 0x00ff_ffff
}

/// The array index a key names (a canonical decimal below 2³² − 1), if any.
pub fn array_index(key: &[u8]) -> Option<u32> {
    if key.is_empty() || key.len() > 10 || (key[0] == b'0' && key.len() > 1) {
        return None;
    }
    let mut value = 0u64;
    for &digit in key {
        if !digit.is_ascii_digit() {
            return None;
        }
        value = value * 10 + u64::from(digit - b'0');
    }
    (value < u64::from(u32::MAX)).then_some(value as u32)
}

/// The length of the leading run of `bytes` that needs no escape, eight bytes at a time.
pub fn unescaped_prefix(bytes: &[u8]) -> usize {
    let (chunks, tail) = bytes.as_chunks::<8>();
    for (index, &chunk) in chunks.iter().enumerate() {
        let special = special_bytes(u64::from_le_bytes(chunk));
        if special != 0 {
            return index * 8 + special.trailing_zeros() as usize / 8;
        }
    }
    bytes.len() - tail.len()
        + tail
            .iter()
            .position(|&byte| byte < 0x20 || byte == b'"' || byte == b'\\')
            .unwrap_or(tail.len())
}

/// Append the escaped contents of a JSON string literal, without its quotes.
pub fn quote_contents(mut bytes: &[u8], mut emit: impl FnMut(&[u8])) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    loop {
        let (plain, escaped) = bytes.split_at(unescaped_prefix(bytes));
        emit(plain);
        // The prefix ends at a byte that needs an escape, or at the end.
        let Some((&byte, rest)) = escaped.split_first() else {
            return;
        };
        let escape: &[u8] = match byte {
            b'"' => br#"\""#,
            b'\\' => br"\\",
            0x08 => br"\b",
            0x0C => br"\f",
            b'\n' => br"\n",
            b'\r' => br"\r",
            b'\t' => br"\t",
            _ => &[
                b'\\',
                b'u',
                b'0',
                b'0',
                HEX[usize::from(byte >> 4)],
                HEX[usize::from(byte & 15)],
            ],
        };
        emit(escape);
        bytes = rest;
    }
}

/// High bit set in the lowest quote, backslash or control byte of `word`: the bytes a JSON
/// string must escape (bits above the lowest may be spurious).
#[inline(always)]
fn special_bytes(word: u64) -> u64 {
    let quote = zero_bytes(word ^ (ONES * u64::from(b'"')));
    let backslash = zero_bytes(word ^ (ONES * u64::from(b'\\')));
    let control = word.wrapping_sub(ONES * 0x20) & !word & HIGHS;
    quote | backslash | control
}

/// High bit set in the lowest zero byte of `word` (bits above it may be spurious).
#[inline(always)]
fn zero_bytes(word: u64) -> u64 {
    word.wrapping_sub(ONES) & !word & HIGHS
}

/// Emit a JSON parser location using a zero-based byte offset and Unicode columns.
pub fn syntax_message(input: &[u8], offset: u32, mut emit: impl FnMut(&[u8])) {
    let prefix = &input[..(offset as usize).min(input.len())];
    let (mut line, mut column, mut carriage_return) = (1, 1, false);
    for &byte in prefix {
        match byte {
            b'\r' => {
                line += 1;
                column = 1;
                carriage_return = true;
            }
            b'\n' => {
                if !carriage_return {
                    line += 1;
                }
                column = 1;
                carriage_return = false;
            }
            _ => {
                if byte & 0xC0 != 0x80 {
                    column += 1;
                }
                carriage_return = false;
            }
        }
    }
    let mut digits = [0u8; 66];
    for (label, value) in [
        (&b"Invalid JSON at byte "[..], offset),
        (b" (line ", line),
        (b", column ", column),
    ] {
        emit(label);
        emit(crate::number::format_integer(
            u64::from(value),
            false,
            10,
            &mut digits,
        ));
    }
    emit(b")");
}

#[cfg(test)]
mod tests {
    use super::unescaped_prefix;

    #[test]
    fn prefixes_stop_at_escapes_at_word_boundaries() {
        for padding in 0..24 {
            let plain = std::format!("{}é漢🙂", "a".repeat(padding));
            assert_eq!(unescaped_prefix(plain.as_bytes()), plain.len());
            for stop in (0..32).chain(*b"\"\\") {
                let mut input = plain.as_bytes().to_vec();
                input.push(stop);
                input.extend_from_slice("é🙂".as_bytes());
                assert_eq!(unescaped_prefix(&input), plain.len());
            }
        }
        assert_eq!(unescaped_prefix(b""), 0);
    }
}
