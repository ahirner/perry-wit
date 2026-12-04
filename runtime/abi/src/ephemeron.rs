//! Weak collection entries. The collector traces `value` only when `key` is reachable.
#[repr(C)]
pub struct Entry {
    pub key: *mut u8,
    pub value: *mut u8,
    pub next: *mut Entry,
}

pub const STRIDE: u32 = u32::MAX;
pub static SHAPE: [u32; 2] = [STRIDE, 0];
