//! Allocation-free JSON conventions shared by compiler passes and linked standard libraries.
mod tags;
pub use tags::{kind, member};

pub const SHARED_INTEGERS: usize = 256;

/// Negative zero must keep its own payload.
pub fn shared_integer(value: f64) -> Option<usize> {
    let index = value as u32;
    ((index as usize) < SHARED_INTEGERS && f64::from(index).to_bits() == value.to_bits())
        .then_some(index as usize)
}

/// The same classification supplies both a materialized `typeof` string and
/// the discriminant used when comparing it to a constant.
macro_rules! type_names {
    ($($name:ident => $text:literal),+ $(,)?) => {
        #[repr(u32)]
        pub enum TypeOf { $($name),+ }

        impl TypeOf {
            pub fn text(self) -> crate::utf8::StaticText {
                match self { $(Self::$name => crate::static_text!($text)),+ }
            }

            pub fn from_text(text: &str) -> Option<Self> {
                match text {
                    $($text => Some(Self::$name),)+
                    _ => None,
                }
            }
        }
    };
}

type_names! {
    Undefined => "undefined",
    Function => "function",
    Symbol => "symbol",
    Boolean => "boolean",
    Number => "number",
    String => "string",
    BigInt => "bigint",
    Object => "object",
}

pub mod function {
    /// Function.prototype is callable, has no environment and returns undefined.
    pub const PROTOTYPE: u32 = 0;
    /// For a bound function ENVIRONMENT holds the argument list, and
    /// ARCHETYPE the target function. Dispatch uses the target's index.
    pub const BOUND: u32 = u32::MAX;
    pub const fn arm(index: usize) -> u64 {
        PROTOTYPE as u64 + 1 + index as u64
    }

    pub const INDEX: usize = 8;
    pub const CONSTRUCTIBLE: usize = 12;
    /// The `CONSTRUCTIBLE` word of a built-in constructor, which makes its objects itself.
    pub const BUILTIN_CONSTRUCTOR: u32 = 4;
    /// The least `CONSTRUCTIBLE` word of a built-in constructor whose call without `new` runs
    /// another arm, the word less this one: `Date()` gives a string.
    pub const BUILTIN_CALL: u32 = 8;
    /// A function and a synchronous generator both own their environment here.
    pub const ENVIRONMENT: usize = super::METADATA;
    pub const PROPERTIES: usize = 20;
    /// The shared layout of the last instance `new` finished, which the next one follows.
    pub const ARCHETYPE: usize = 24;
}
pub const PROTOTYPE_OFFSET: usize = 12;
/// An `OBJECT` or `FUNCTION` node's flags word.
pub const NODE_FLAGS: usize = 4;
/// Node flag of a frozen object or function.
pub const FROZEN: u32 = 1;
/// Node flag of a sealed object or function: it admits no new property and deletes none.
pub const SEALED: u32 = 8;
/// Node flag of an object or function that admits no new property.
pub const NON_EXTENSIBLE: u32 = 16;
/// An ordinary object with the `[[ParameterMap]]` slot of unmapped arguments.
pub const ARGUMENTS: u32 = 32;
/// The private pointer of an ordinary object is separate from all own properties.
#[derive(Clone, Copy)]
#[repr(u32)]
pub enum ObjectSlot {
    Primitive = 1 << 6,
    Generator = 2 << 6,
    AsyncGenerator = 3 << 6,
}

impl ObjectSlot {
    pub fn matches(self, flags: u32) -> bool {
        flags & (3 << 6) == self as u32
    }
}

/// Node flag of a built-in prototype. `node --frozen-intrinsics` shows each of its configurable
/// data properties as a getter and a setter, which defines an own property on an inheriting
/// object.
pub const INTRINSIC: u32 = 2;
/// Node flag of `Array.prototype`, which is an array with no elements.
pub const ARRAY_PROTOTYPE: u32 = 4;
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum PrivateAccess {
    BrandCheck,
    Read,
    Write,
}

pub const MAX_DEPTH: u32 = 128;
pub const MEMBER_COUNT: usize = 20;
/// A `STRING` node's flags word.
pub const STRING_FLAGS: usize = crate::layout::string::FLAGS as usize;
/// String flag of a compiled property name: one node per name and module, so two atoms with
/// different addresses name different keys.
pub const ATOM: u32 = 1;
/// A synchronous generator stores its arm here and keeps all properties out of line.
pub const RESUME_INDEX: usize = 24;
/// Private slot on objects, tuple tail offset on arrays.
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

/// ToPropertyKey turns `-0` into `"0"`. Array indices stop before `u32::MAX`.
pub fn numeric_index(value: f64) -> Option<u32> {
    let index = value as u32;
    (index < u32::MAX && f64::from(index) == value).then_some(index)
}

mod index;
pub use index::array_index;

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
                if !crate::utf8::is_continuation(byte) {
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
