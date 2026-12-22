macro_rules! tags {
    ($($(#[$attr:meta])* $name:ident = $value:expr,)*) => {
        $(
            $(#[$attr])*
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_spec)]
            pub const $name: u32 = $value;
        )*
    };
}

pub mod kind {
    tags! {
        ABSENT = 0,
        NULL = 1,
        BOOLEAN = 2,
        NUMBER = 3,
        STRING = 4,
        ARRAY = 5,
        OBJECT = 6,
        EXCEPTION = 7,
        INT64 = 9,
        UINT64 = 10,
        VIEW = 11,
        BIGINT = 12,
        UNDEFINED = 13,
        FUNCTION = 14,
        SYMBOL = 15,
        MEMBER = 16,
        ITERATOR = 17,
    }
}

/// A native slot distinguishes a present `undefined` from a deleted property.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Absent {
    Undefined,
    Null,
    Omitted,
}

impl Absent {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns Self::from_json(raw)))]
    pub fn from_json(raw: u32) -> Option<Self> {
        match raw {
            kind::NULL => Some(Self::Null),
            kind::UNDEFINED => Some(Self::Undefined),
            kind::ABSENT => Some(Self::Omitted),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns value matches Some(v) && !(v is Null)))]
    pub fn reads_undefined(value: Option<Self>) -> bool {
        matches!(value, Some(Self::Undefined | Self::Omitted))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns if self is Null { ValueClass::Null } else { ValueClass::Undefined }))]
    pub fn class(self) -> ValueClass {
        if Self::reads_undefined(Some(self)) {
            ValueClass::Undefined
        } else {
            ValueClass::Null
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns if self is Null { "null" } else { "undefined" }))]
    pub fn text(self) -> &'static str {
        match self.class() {
            ValueClass::Null => "null",
            class => class.type_of().name(),
        }
    }
}

pub mod member {
    pub const VALUE: usize = 8;
    pub const SETTER: usize = 16;
    tags! {
        ENUMERABLE = 1,
        ACCESSOR = 2,
        SYMBOL_KEY = 4,
        NATIVE_FIELD = 8,
        READ_ONLY = 16,
        PERMANENT = 32,
        /// A private name of a class, which no reflection lists.
        PRIVATE = 64,
    }
}

/// A materialized `typeof` string and its discriminant in constant comparisons.
macro_rules! type_names {
    ($($raw:pat => $name:ident = $text:literal),+ $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        #[repr(u32)]
        pub enum TypeOf { $($name),+ }

        /// What value tests can observe without inspecting the payload. Only null
        /// shares its type name with a different truth value.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum ValueClass { Null, $($name),+ }

        impl ValueClass {
            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns Self::from_tag(tag)))]
            pub fn from_tag(tag: u32) -> Option<Self> {
                use kind::*;
                match tag { NULL => Some(Self::Null), $($raw => Some(Self::$name),)+ _ => None }
            }

            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.type_of()))]
            pub fn type_of(self) -> TypeOf {
                match self { Self::Null => TypeOf::Object, $(Self::$name => TypeOf::$name),+ }
            }
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl TypeOf {
            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.name()))]
            pub fn name(self) -> &'static str {
                match self { $(Self::$name => $text),+ }
            }

            #[cfg(not(verus_keep_ghost))]
            pub fn text(self) -> crate::utf8::StaticText {
                match self { $(Self::$name => crate::static_text!($text)),+ }
            }

            #[cfg_attr(verus_keep_ghost, verus_spec(out =>
                ensures forall |tag: Self| (out == Some(tag)) == ((#[trigger] tag.name())@ == text@)))]
            pub fn from_text(text: &str) -> Option<Self> {
                $(if text == $text { return Some(Self::$name); })+
                None
            }
        }
    };
}

type_names! {
    ABSENT | UNDEFINED => Undefined = "undefined",
    FUNCTION => Function = "function",
    SYMBOL => Symbol = "symbol",
    BOOLEAN => Boolean = "boolean",
    NUMBER | INT64 | UINT64 => Number = "number",
    STRING => String = "string",
    BIGINT => BigInt = "bigint",
    ARRAY | OBJECT | EXCEPTION | VIEW | ITERATOR => Object = "object",
}

impl ValueClass {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.constant_truth()))]
    pub fn constant_truth(self) -> Option<bool> {
        match self {
            Self::Null | Self::Undefined => Some(false),
            Self::Object | Self::Function | Self::Symbol => Some(true),
            Self::Number | Self::String | Self::Boolean | Self::BigInt => None,
        }
    }
}
