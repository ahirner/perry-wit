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
#[cfg_attr(verus_keep_ghost, verus_verify(external))]
pub static SHAPE: [u32; 2] = [STRIDE, 0];

/// Rows in insertion order. The first entry of a row decides how long it lives, and the key of its
/// last entry finds it. Links count rows from one, so zeroed links form an empty index.
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(N))]
pub struct Table<const N: usize> {
    pub rows: Rows<[Entry; N]>,
    /// The newest row of each bucket.
    pub newest: Rows<u32>,
    /// The next older row in the bucket of each row.
    pub older: Rows<u32>,
}

/// The rows of a table that leaves room for as many as are `live`.
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires live <= usize::MAX / 8, ensures roomy(live as int, out as int)))]
pub fn capacity(live: usize) -> usize {
    let mut capacity = 8;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant doubled(capacity as int), capacity == 8 || capacity < 4 * live, decreases usize::MAX - capacity))]
    while capacity < 2 * live {
        capacity *= 2;
    }
    capacity
}

impl<const N: usize> Table<N> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires 0 < old(self).size() <= u32::MAX, old(self).newest@.items.len() == old(self).size(), ensures *final(self) == *old(self), out == hashed(key@.addr) & ((old(self).size() - 1) as usize), out < old(self).size()))]
    fn bucket(&mut self, key: *mut u8) -> usize {
        hash(key) & (self.newest.len() - 1)
    }

    /// The next row that `key` finds. `link` then leads to the older ones.
    #[cfg_attr(verus_keep_ghost, verus_spec(found => requires old(self).filled(old(self).size()), *old(link) <= old(self).size(), ensures old(self).searched(*final(self), key, *old(link), *final(link), found), found.is_none() ==> *final(link) == 0))]
    fn next(&mut self, key: *mut u8, link: &mut u32) -> Option<(usize, [Entry; N])> {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).filled(old(self).size()), old(self).searched(*self, key, *old(link), *link, None), decreases *link))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(found => requires old(self).filled(old(self).size()), key@.addr != 0, ensures final(self).filled(final(self).size()), final(self).rows() == old(self).rows(), match found { Some((at, row)) => at < old(self).size() && row == old(self).rows()[at as int] && crate::ephemeron::key(row) == key@.addr, None => forall |i: int| 0 <= i < old(self).size() ==> crate::ephemeron::key(#[trigger] old(self).rows()[i]) != key@.addr }))]
    pub fn find(&mut self, key: *mut u8) -> Option<(usize, [Entry; N])> {
        let bucket = self.bucket(key);
        let mut link = self.newest.read(bucket);
        self.next(key, &mut link)
    }

    /// Add a row after `used` others.
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).filled(used as int), used < old(self).size(), ensures final(self).filled(used + 1), final(self).rows() == old(self).rows().update(used as int, row)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(live => requires 0 < N, rows <= old(self).size(), ensures final(self).rows() == old(self).rows(), final(self).newest@ == old(self).newest@, final(self).older@ == old(self).older@, live == kept(old(self).rows(), rows as int).len(), live <= rows))]
    pub fn live(&mut self, rows: usize) -> usize {
        let mut live = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant 0 < N, rows <= self.size(), self.rows() == old(self).rows(), self.newest@ == old(self).newest@, self.older@ == old(self).older@, live == kept(self.rows(), it.index@ as int).len(), live <= it.index@))]
        for row in 0..rows {
            if !self.rows.read(row)[0].key.is_null() {
                live += 1;
            }
        }
        live
    }

    /// Move the live rows of `from` to this empty table and count them.
    #[cfg_attr(verus_keep_ghost, verus_spec(used => requires old(self).filled(0), kept(old(from).rows(), old(from).size()).len() <= old(self).size(), ensures final(self).filled(used as int), final(self).size() == old(self).size(), used == kept(old(from).rows(), old(from).size()).len(), final(self).rows().take(used as int) =~= kept(old(from).rows(), old(from).size())))]
    pub fn adopt(&mut self, from: &mut Self) -> usize {
        let mut used = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant from.rows() == old(from).rows(), self.filled(used as int), used <= it.index@, self.size() == old(self).size(), self.rows().take(used as int) =~= kept(from.rows(), it.index@ as int)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).filled(used as int), used <= u32::MAX / 8, forall |n: usize| 0 < n <= u32::MAX ==> allocate.requires((n,)), forall |n: usize, table: Self| 0 < n <= u32::MAX && allocate.ensures((n,), table) ==> table.filled(0) && table.size() == n, ensures out.0.filled(out.1 as int), out.0.rows().take(out.1 as int) =~= kept(old(self).rows(), old(self).size()), roomy(out.1 as int, out.0.size())))]
    pub fn rebuild(&mut self, used: usize, allocate: impl FnOnce(usize) -> Self) -> (Self, usize) {
        let mut table = allocate(capacity(self.live(used)));
        let used = table.adopt(self);
        (table, used)
    }
}

/// Rows of a registry with the held value, a target and an unregister token.
impl Table<3> {
    #[cfg_attr(verus_keep_ghost, verus_spec(removed => requires old(self).filled(old(self).size()), registry@.addr != 0, token@.addr != 0, ensures old(self).canceling(*final(self), registry, token, 0), removed == old(self).revoked(*final(self), registry, token)))]
    pub fn unregister(&mut self, registry: *mut u8, token: *mut u8) -> bool {
        let mut removed = false;
        let bucket = self.bucket(token);
        let mut link = self.newest.read(bucket);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.filled(self.size()), registry@.addr != 0, token@.addr != 0, old(self).canceling(*self, registry, token, link), removed == old(self).revoked(*self, registry, token), decreases link))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(holding => requires *old(rest) <= old(self).size(), ensures old(self).takes(*final(self), *old(rest) as int, *final(rest) as int, holding)))]
    pub fn take(&mut self, rest: &mut usize) -> Option<Entry> {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant *old(rest) <= self.size(), old(self).passes(*self, *old(rest) as int, *rest as int), decreases *rest))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(row => ensures is_vacant(row)))]
pub fn vacant<const N: usize>() -> [Entry; N] {
    let (key, value) = (ptr::null_mut(), ptr::null_mut());
    [Entry { key, value }; N]
}
