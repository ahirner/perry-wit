//! Raw-pointer access to runtime JSON nodes.
pub use perry_abi::json::*;
pub mod object;

pub const DECLARED_INTEGER: usize = 12;
pub fn declared_integer(bits: u64, signed: bool) -> *mut u8 {
    let value = new_node(kind::BIGINT);
    unsafe {
        set_word(value, 8, address(crate::new_integer(bits, signed).cast()));
        set_word(value, DECLARED_INTEGER, 1);
    }
    value
}

/// The unused half of a number node is zero (live) or holds the lexical integer.
///
/// # Safety
/// The node must be an aligned, zero-initialized or previously tagged NUMBER of NODE_BYTES bytes.
pub unsafe fn integer_token(number: *mut u8) -> *mut crate::layout::numeric::IntegerToken {
    const { assert!(16 + size_of::<crate::layout::numeric::IntegerToken>() <= NODE_BYTES as usize) };
    unsafe { number.add(16).cast() }
}

/// Read a 32-bit word at `offset` bytes from `node`.
///
/// # Safety
/// `node.add(offset)` must be valid for an aligned 32-bit read.
pub unsafe fn word(node: *mut u8, offset: usize) -> u32 {
    unsafe { *(node.add(offset) as *const u32) }
}

/// Read a Wasm32 pointer field.
///
/// # Safety
/// The field at `offset` must be an aligned, initialized address.
pub unsafe fn pointer(base: *mut u8, offset: usize) -> *mut u8 {
    node(unsafe { word(base, offset) })
}

/// Write a 32-bit word at `offset` bytes from `node`.
///
/// # Safety
/// `node.add(offset)` must be valid for an aligned 32-bit write.
pub unsafe fn set_word(node: *mut u8, offset: usize, value: u32) {
    unsafe { *(node.add(offset) as *mut u32) = value }
}

pub fn node(address: u32) -> *mut u8 {
    address as usize as *mut u8
}

/// A string node naming a property the runtime installs, shared by every object instead of
/// allocated per use. It is no [ATOM]: a module's compiled atom of the same name is another node.
#[repr(transparent)]
pub struct StaticKey(core::cell::UnsafeCell<crate::layout::string::Header>);

// SAFETY: the single guest thread owns the runtime; reads only update the header's cursors.
unsafe impl Sync for StaticKey {}

impl StaticKey {
    const fn new(name: &'static str) -> Self {
        Self(core::cell::UnsafeCell::new(
            crate::layout::string::Header::new(
                name.as_ptr().cast_mut(),
                name.len() as u32,
                perry_abi::utf8::scalars_length(name.as_bytes()),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
            ),
        ))
    }

    pub fn node(&'static self) -> *mut u8 {
        self.0.get().cast()
    }
}

/// Property names the runtime installs.
pub mod keys {
    use super::StaticKey;
    pub static CONFIGURABLE: StaticKey = StaticKey::new("configurable");
    pub static CONSTRUCTOR: StaticKey = StaticKey::new("constructor");
    pub static DONE: StaticKey = StaticKey::new("done");
    pub static ENUMERABLE: StaticKey = StaticKey::new("enumerable");
    pub static GET: StaticKey = StaticKey::new("get");
    pub static GLOBAL_THIS: StaticKey = StaticKey::new("globalThis");
    pub static LENGTH: StaticKey = StaticKey::new("length");
    pub static NAME: StaticKey = StaticKey::new("name");
    pub static PROTOTYPE: StaticKey = StaticKey::new("prototype");
    pub static SET: StaticKey = StaticKey::new("set");
    pub static TAG: StaticKey = StaticKey::new("tag");
    pub static VAL: StaticKey = StaticKey::new("val");
    pub static VALUE: StaticKey = StaticKey::new("value");
    pub static WRITABLE: StaticKey = StaticKey::new("writable");
}

pub fn address(node: *mut u8) -> u32 {
    node as usize as u32
}

/// A fresh zeroed node of `kind`.
#[inline]
pub fn new_node(kind: u32) -> *mut u8 {
    use self::kind::*;
    let shape: &'static [u32] = match kind {
        STRING => panic!("a string node is a header the string runtime makes"),
        FUNCTION => &[
            0,
            3,
            function::ENVIRONMENT as u32,
            function::PROPERTIES as u32,
            function::ARCHETYPE as u32,
        ],
        OBJECT => return object::new_object(core::ptr::null_mut()),
        ARRAY => return object::with_capacity(0),
        EXCEPTION | VIEW | BIGINT | MEMBER | SYMBOL | ITERATOR => &[0, 2, 8, 16],
        _ => &[0, 0],
    };
    allocate_node(kind, shape)
}

#[inline(never)]
fn allocate_node(kind: u32, shape: &'static [u32]) -> *mut u8 {
    unsafe {
        let node = crate::alloc_zeroed(NODE_BYTES, shape);
        set_word(node, 0, kind);
        node
    }
}

/// Look up a field in the compiler's table sorted by UTF-8 length, then bytes.
///
/// # Safety
/// `table` contains `count` pairs of live string addresses and field indices.
pub unsafe fn field_index(
    table: *const u32,
    count: u32,
    compare: impl Fn(&[u8]) -> core::cmp::Ordering,
) -> u32 {
    if count == 0 {
        return 0;
    }
    let names = unsafe { core::slice::from_raw_parts(table, count as usize * 2) }
        .as_chunks::<2>()
        .0;
    let compare = |entry: &[u32; 2]| compare(unsafe { crate::bytes(node(entry[0])) }).reverse();
    let index = if count < 16 {
        names.iter().position(|entry| compare(entry).is_eq())
    } else {
        names.binary_search_by(compare).ok()
    };
    index.map_or(count, |i| names[i][1])
}

/// Resolve a storage index in the compiler's indexed name table.
///
/// # Safety
/// `table` contains `count` pairs with each field index exactly once.
pub unsafe fn field_name(table: *const u32, count: u32, index: u32) -> *mut u8 {
    let names = unsafe { core::slice::from_raw_parts(table, count as usize * 2) }
        .as_chunks::<2>()
        .0;
    node(
        names
            .iter()
            .find(|entry| entry[1] == index)
            .expect("record field in schema")[0],
    )
}
