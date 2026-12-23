//! Error messages of operations that few programs reach.
//!
//! The guest linker copies a runtime artifact's whole data section, so a message stored in the
//! standard library costs every program that links it. These messages live in their own
//! artifact, which the linker adds only when a raise site is reachable.
use crate::StaticText;

macro_rules! messages {
    ($($name:ident => $text:literal,)+) => {
        #[derive(Clone, Copy)]
        pub enum Message { $($name,)+ }

        const ROWS: &[&str] = &[$($text,)+];
    };
}

messages! {
    NotDate => "this is not a Date object.",
    InvalidTypedArrayIndex => "Invalid typed array index",
    RedefineProperty => "Cannot redefine property: ",
    MixedBigInt => "Cannot mix BigInt and other types, use explicit conversions",
    NumberToBigInt => "Cannot convert a number to a BigInt",
    BigIntToNumber => "Cannot convert a BigInt value to a number",
    DeleteProperty => "Cannot delete property",
    AssignReadOnly => "Cannot assign to read only property",
    AddProperty => "Cannot add property",
    DefineNewProperty => "Cannot define property",
    NotExtensible => " is not extensible",
    SetGetterOnly => "Cannot set property",
    DescriptorGetter => "Property descriptor getters are not supported",
    DescriptorObject => "Property description must be an object: ",
    GetterFunction => "Getter must be a function: ",
    SetterFunction => "Setter must be a function: ",
    AccessorAndValue => "Invalid property descriptor. Cannot both specify accessors and a value or writable attribute, ",
    DefinePropertyTarget => "Object.defineProperty called on non-object",
    DefinePropertiesTarget => "Object.defineProperties called on non-object",
    SetProperties => "Cannot set properties of ",
    Setting => " (setting '",
    SetPrototypeTarget => "Object.setPrototypeOf called on null or undefined",
    PrototypeValue => "Object prototype may only be an Object or null: ",
    ErrorGetter => "Error property getters are not supported",
    ErrorText => "An error's name or message is not a string",
    ErrorToStringTarget => "Error.prototype.toString requires that 'this' be an Object",
    StackAccessors => "The functions of an error's stack accessor are not available",
    FixedValue => "Own properties and prototype changes of this statically typed value are not supported",
}

/// The text of `message`.
pub fn text(message: Message) -> StaticText {
    // SAFETY: Message variants follow ROWS in order.
    StaticText::new(unsafe { table_text(message as usize) })
}

crate::utf8::linked_text!(perry_messages, "messages", u16, ROWS, row => row);
