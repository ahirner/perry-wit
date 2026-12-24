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

/// The instance indexes registries weakly. A detached batch of cleanup jobs stays rooted
/// while callbacks run and may unregister other jobs in that batch.
#[repr(C)]
pub struct Finalizers {
    pub registries: *mut Entry,
    pub ready: *mut u8,
    pub collected: bool,
}

/// The buckets of a table that leaves room for as many entries as are `live`.
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires live <= usize::MAX / 8, ensures roomy(live as int, out as int)))]
pub fn buckets(live: usize) -> usize {
    let mut buckets = 8;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant doubled(buckets as int), buckets == 8 || buckets < 4 * live, decreases usize::MAX - buckets))]
    while buckets < 2 * live {
        buckets *= 2;
    }
    buckets
}
