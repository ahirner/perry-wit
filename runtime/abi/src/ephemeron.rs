//! Weak collection entries. The collector traces `value` only when `key` is reachable.
#[repr(C)]
pub struct Entry {
    pub key: *mut u8,
    pub value: *mut u8,
    pub next: *mut Entry,
}

pub const STRIDE: u32 = u32::MAX;
pub static SHAPE: [u32; 2] = [STRIDE, 0];

/// The instance indexes registries weakly. A detached batch of cleanup jobs stays rooted
/// while callbacks run and may unregister other jobs in that batch.
#[repr(C)]
pub struct Finalizers {
    pub registries: *mut Entry,
    pub ready: *mut u8,
    pub collected: bool,
}
