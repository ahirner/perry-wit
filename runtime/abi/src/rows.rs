use crate::ephemeron::{Entry, Table};
use core::ptr;

/// A view of the rows in a traced allocation.
pub struct Rows<T> {
    start: *mut T,
    len: usize,
}

impl<T: Copy> Rows<T> {
    /// # Safety
    /// `start` addresses `len` initialized rows that stay reachable while this view is in use.
    pub(crate) unsafe fn new(start: *mut T, len: usize) -> Self {
        Self { start, len }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn read(&mut self, row: usize) -> T {
        assert!(row < self.len);
        // SAFETY: the bounds check guarantees `row < len`, and `new` requires initialized rows.
        unsafe { self.start.add(row).read() }
    }

    pub fn set(&mut self, row: usize, value: T) {
        assert!(row < self.len);
        // SAFETY: the bounds check guarantees `row < len`, and `new` requires initialized rows.
        unsafe { self.start.add(row).write(value) }
    }
}

pub(crate) fn hash(key: *mut u8) -> usize {
    let hash = (key.addr() >> 3).wrapping_mul(0x9e37_79b1);
    hash ^ (hash >> 16)
}

/// Where a [Table] keeps its rows.
#[repr(C)]
pub struct Storage<const N: usize> {
    pub entries: *mut Entry,
    pub links: *mut u32,
    pub capacity: usize,
    pub used: usize,
}

impl<const N: usize> Storage<N> {
    pub const EMPTY: Self = Self {
        entries: ptr::null_mut(),
        links: ptr::null_mut(),
        capacity: 0,
        used: 0,
    };

    /// # Safety
    /// `entries` addresses `capacity` rows and `links` twice as many links, or `capacity` is zero.
    pub unsafe fn table(&self) -> Table<N> {
        // SAFETY: the caller supplies both allocations.
        unsafe {
            Table {
                rows: Rows::new(self.entries.cast(), self.capacity),
                newest: Rows::new(self.links, self.capacity),
                older: Rows::new(self.links.wrapping_add(self.capacity), self.capacity),
            }
        }
    }
}

/// Registrations of the instance for `FinalizationRegistry`: a registry with the held value, a
/// target and an unregister token.
#[repr(C)]
pub struct Finalizers {
    pub registrations: Storage<3>,
    /// The registrations that the current checkpoint has yet to visit.
    pub rest: usize,
    /// A collection may have cleared targets since the last checkpoint.
    pub collected: bool,
}
