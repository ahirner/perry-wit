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
