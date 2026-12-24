/// A weak collection entry. The collector traces `value` only when `key` is reachable.
#[repr(C)]
pub struct Entry {
    pub key: *mut u8,
    pub value: *mut u8,
    pub next: *mut Entry,
}

pub const STRIDE: u32 = u32::MAX;
#[cfg_attr(verus_keep_ghost, verus_verify(external))]
pub static SHAPE: [u32; 2] = [STRIDE, 0];

/// The buckets of a table that is full with `held` entries, of which `live` still have a key.
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires live <= held <= usize::MAX / 8, ensures roomy(live as int, out as int)))]
pub fn buckets(held: usize, live: usize) -> usize {
    let _ = live;
    if held < 4 { 8 } else { 2 * held }
}
