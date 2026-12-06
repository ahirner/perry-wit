//! Error messages of operations that few programs reach.
//!
//! The guest linker copies a runtime artifact's whole data section, so a message stored in the
//! standard library costs every program that links it. These messages live in their own
//! artifact, which the linker adds only when a raise site is reachable.
use crate::StaticText;

/// A message of [ROWS].
#[derive(Clone, Copy)]
pub enum Message {
    /// A `%TypedArray%.prototype` method called on another receiver.
    NotTypedArray,
    /// A `Date.prototype` method called on another receiver.
    NotDate,
    /// A definition at a numeric key that names no typed array element.
    InvalidTypedArrayIndex,
    /// The prefix of a rejected typed array element redefinition; the key follows.
    RedefineProperty,
    /// A BigInt converted as a typed array element or a typed array method argument.
    BigIntToNumber,
    /// A `delete` of a non-configurable property, which throws in strict code.
    DeleteProperty,
    /// A property descriptor field held by a getter, which the runtime cannot call.
    DescriptorGetter,
    /// The prefix of a property descriptor that is not an object; the value follows.
    DescriptorObject,
    /// The prefix of a descriptor `get` that is neither a function nor undefined; it follows.
    GetterFunction,
    /// The prefix of a descriptor `set` that is neither a function nor undefined; it follows.
    SetterFunction,
    /// The prefix of a descriptor with both accessor and data fields; the object follows.
    AccessorAndValue,
    /// `Object.defineProperty` on a primitive.
    DefinePropertyTarget,
    /// `Object.defineProperties` on a primitive.
    DefinePropertiesTarget,
    /// The prefix of an array element or length definition as an accessor or with a fixed
    /// attribute; the key follows.
    ArrayAttributes,
}

/// The text of each [Message], in declaration order.
const ROWS: [&str; 14] = [
    "this is not a typed array.",
    "this is not a Date object.",
    "Invalid typed array index",
    "Cannot redefine property: ",
    "Cannot convert a BigInt value to a number",
    "Cannot delete a non-configurable property",
    "Property descriptor getters are not supported",
    "Property description must be an object: ",
    "Getter must be a function: ",
    "Setter must be a function: ",
    "Invalid property descriptor. Cannot both specify accessors and a value or writable attribute, ",
    "Object.defineProperty called on non-object",
    "Object.defineProperties called on non-object",
    "An array element or length is a writable data property here: ",
];

/// The text of `message`.
pub fn text(message: Message) -> StaticText {
    let row = message as usize;
    // SAFETY: the linked artifact returns its immutable static table.
    let Table { text, ends } = unsafe { &*perry_messages() };
    // SAFETY: a variant's row is below `ROWS.len()`, and the row spans from the end of the
    // previous row to its own end.
    unsafe {
        let (start, end) = (*ends.get_unchecked(row), *ends.get_unchecked(row + 1));
        let row = text.get_unchecked(usize::from(start)..usize::from(end));
        StaticText::new(core::str::from_utf8_unchecked(row))
    }
}

#[repr(C)]
struct Table {
    text: [u8; TEXT_BYTES],
    ends: [u16; ROWS.len() + 1],
}

const TEXT_BYTES: usize = {
    let (mut bytes, mut rest) = (0, ROWS.as_slice());
    while let [row, tail @ ..] = rest {
        (bytes, rest) = (bytes + row.len(), tail);
    }
    assert!(bytes <= u16::MAX as usize, "row ends must fit 16 bits");
    bytes
};

// The guest linker supplies the table when a raise site is reachable.
#[cfg(all(target_arch = "wasm32", not(feature = "messages")))]
#[link(wasm_import_module = "__perry_helper")]
unsafe extern "C" {
    fn perry_messages() -> *const Table;
}

#[cfg(any(not(target_arch = "wasm32"), feature = "messages"))]
#[cfg_attr(target_arch = "wasm32", unsafe(no_mangle))]
unsafe extern "C" fn perry_messages() -> *const Table {
    static TABLE: Table = {
        let mut text = [0; TEXT_BYTES];
        let mut ends = [0; ROWS.len() + 1];
        let mut row = 0;
        while row < ROWS.len() {
            let (bytes, start) = (ROWS[row].as_bytes(), ends[row] as usize);
            let (_, free) = text.split_at_mut(start);
            free.split_at_mut(bytes.len()).0.copy_from_slice(bytes);
            ends[row + 1] = (start + bytes.len()) as u16;
            row += 1;
        }
        Table { text, ends }
    };
    &TABLE
}
