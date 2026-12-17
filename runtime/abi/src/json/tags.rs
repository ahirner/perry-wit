macro_rules! parameters {
    ($($(#[$attr:meta])* $name:ident: $ty:ty = $value:expr,)*) => {
        #[cfg(verus_keep_ghost)]
        use vstd::prelude::*;
        $(
            $(#[$attr])*
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub const $name: $ty = $value;
        )*
    };
}

pub mod kind {
    parameters! {
        ABSENT: u32 = 0,
        NULL: u32 = 1,
        BOOLEAN: u32 = 2,
        NUMBER: u32 = 3,
        STRING: u32 = 4,
        ARRAY: u32 = 5,
        OBJECT: u32 = 6,
        EXCEPTION: u32 = 7,
        INT64: u32 = 9,
        UINT64: u32 = 10,
        VIEW: u32 = 11,
        BIGINT: u32 = 12,
        UNDEFINED: u32 = 13,
        FUNCTION: u32 = 14,
        SYMBOL: u32 = 15,
        MEMBER: u32 = 16,
        ITERATOR: u32 = 17,
    }
}

pub mod member {
    parameters! {
        VALUE: usize = 8,
        SETTER: usize = 16,
        ENUMERABLE: u32 = 1,
        ACCESSOR: u32 = 2,
        SYMBOL_KEY: u32 = 4,
        NATIVE_FIELD: u32 = 8,
        READ_ONLY: u32 = 16,
        PERMANENT: u32 = 32,
        /// A private name of a class, which no reflection lists.
        PRIVATE: u32 = 64,
    }
}
