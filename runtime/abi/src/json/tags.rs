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
    pub const ITERATOR: u32 = 17;
}

pub mod member {
    pub const VALUE: usize = 8;
    pub const SETTER: usize = 16;
    pub const ENUMERABLE: u32 = 1;
    pub const ACCESSOR: u32 = 2;
    pub const SYMBOL_KEY: u32 = 4;
    pub const NATIVE_FIELD: u32 = 8;
    pub const READ_ONLY: u32 = 16;
    pub const PERMANENT: u32 = 32;
    /// A private name of a class, which no reflection lists.
    pub const PRIVATE: u32 = 64;
}
