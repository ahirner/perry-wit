use crate::rows::{Rows, hash};
use core::ptr;

/// The collector traces `value` while `key` is reachable and then clears both.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Entry {
    pub key: *mut u8,
    pub value: *mut u8,
}

pub const STRIDE: u32 = u32::MAX;
pub static SHAPE: [u32; 2] = [STRIDE, 0];

/// Rows in insertion order. The first entry of a row decides how long it lives, and the key of its
/// last entry finds it. Links count rows from one, so zeroed links form an empty index.
pub struct Table<const N: usize> {
    pub rows: Rows<[Entry; N]>,
    /// The newest row of each bucket.
    pub(crate) newest: Rows<u32>,
    /// The next older row in the bucket of each row.
    pub(crate) older: Rows<u32>,
}

/// The rows of a table that leaves room for as many as are `live`.
pub fn capacity(live: usize) -> usize {
    let mut capacity = 8;
    while capacity < 2 * live {
        capacity *= 2;
    }
    capacity
}

impl<const N: usize> Table<N> {
    fn bucket(&mut self, key: *mut u8) -> usize {
        let buckets = self.newest.len();
        assert!(buckets > 0);
        hash(key) & (buckets - 1)
    }

    /// The next row that `key` finds. `link` then leads to the older ones.
    fn next(&mut self, key: *mut u8, link: &mut u32) -> Option<(usize, [Entry; N])> {
        while *link != 0 {
            let at = *link as usize - 1;
            *link = self.older.read(at);
            let row = self.rows.read(at);
            if row[N - 1].key == key {
                return Some((at, row));
            }
        }
        None
    }

    pub fn find(&mut self, key: *mut u8) -> Option<(usize, [Entry; N])> {
        let bucket = self.bucket(key);
        let mut link = self.newest.read(bucket);
        self.next(key, &mut link)
    }

    /// Add a row after `used` others.
    pub fn put(&mut self, used: usize, row: [Entry; N]) {
        self.rows.set(used, row);
        let key = row[N - 1].key;
        if !key.is_null() {
            let bucket = self.bucket(key);
            let newest = self.newest.read(bucket);
            self.older.set(used, newest);
            self.newest.set(bucket, used as u32 + 1);
        }
    }

    /// How many of the first `rows` rows live.
    pub fn live(&mut self, rows: usize) -> usize {
        let mut live = 0;
        for row in 0..rows {
            if !self.rows.read(row)[0].key.is_null() {
                live += 1;
            }
        }
        live
    }

    /// Move the live rows of `from` to this empty table and count them.
    pub fn adopt(&mut self, from: &mut Self) -> usize {
        let mut used = 0;
        for row in 0..from.rows.len() {
            let row = from.rows.read(row);
            if !row[0].key.is_null() {
                self.put(used, row);
                used += 1;
            }
        }
        used
    }

    /// Move the live rows, all among the first `used`, to a table with room for as many again.
    /// Returns it and how many moved. `allocate` returns an empty table of the size it gets.
    pub fn rebuild(&mut self, used: usize, allocate: impl FnOnce(usize) -> Self) -> (Self, usize) {
        let mut table = allocate(capacity(self.live(used)));
        let used = table.adopt(self);
        (table, used)
    }
}

/// Rows of a registry with the held value, a target and an unregister token.
impl Table<3> {
    pub fn unregister(&mut self, registry: *mut u8, token: *mut u8) -> bool {
        let mut removed = false;
        let bucket = self.bucket(token);
        let mut link = self.newest.read(bucket);
        while let Some((at, row)) = self.next(token, &mut link) {
            if row[0].key == registry {
                self.rows.set(at, vacant());
                removed = true;
            }
        }
        removed
    }

    /// Remove the newest of the first `rest` rows whose target is gone. Rows from `rest` on have
    /// had their turn.
    pub fn take(&mut self, rest: &mut usize) -> Option<Entry> {
        while *rest > 0 {
            *rest -= 1;
            let row = self.rows.read(*rest);
            if !row[0].key.is_null() && row[1].key.is_null() {
                self.rows.set(*rest, vacant());
                return Some(row[0]);
            }
        }
        None
    }
}

pub fn vacant<const N: usize>() -> [Entry; N] {
    let (key, value) = (ptr::null_mut(), ptr::null_mut());
    [Entry { key, value }; N]
}
