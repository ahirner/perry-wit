use core::marker::PhantomData;
use core::ptr;

/// The collector traces `value` while `key` is reachable and then clears both.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Entry {
    pub key: *mut u8,
    pub value: *mut u8,
}

impl Entry {
    pub const VACANT: Self = Self {
        key: ptr::null_mut(),
        value: ptr::null_mut(),
    };
}

/// One `FinalizationRegistry` registration: a registry with its held value, a target, and an
/// optional unregister token.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Registration {
    pub holding: Entry,
    pub target: Entry,
    pub token: Entry,
}

const _: () = assert!(size_of::<Registration>() == 3 * size_of::<Entry>());

/// A fixed-width row of weak entries stored in a [Table].
pub trait Row: Copy {
    const ENTRIES: usize;
    const VACANT: Self;

    /// The key deciding whether this row stays live across collection.
    fn life(&self) -> *mut u8;

    /// The key indexing this row in its bucket chain.
    fn key(&self) -> *mut u8;
}

impl Row for Entry {
    const ENTRIES: usize = 1;
    const VACANT: Self = Self::VACANT;

    fn life(&self) -> *mut u8 {
        self.key
    }

    fn key(&self) -> *mut u8 {
        self.key
    }
}

impl Row for Registration {
    const ENTRIES: usize = 3;
    const VACANT: Self = Self {
        holding: Entry::VACANT,
        target: Entry::VACANT,
        token: Entry::VACANT,
    };

    fn life(&self) -> *mut u8 {
        self.holding.key
    }

    fn key(&self) -> *mut u8 {
        self.token.key
    }
}

pub const STRIDE: u32 = u32::MAX;
pub static SHAPE: [u32; 2] = [STRIDE, 0];

/// A view of the rows in a traced allocation.
pub struct Rows<T> {
    start: *mut T,
    len: usize,
}

impl<T: Copy> Rows<T> {
    /// # Safety
    /// `start` addresses `len` initialized rows that stay reachable while this view is in use.
    unsafe fn new(start: *mut T, len: usize) -> Self {
        Self { start, len }
    }

    fn len(&self) -> usize {
        self.len
    }

    fn read(&mut self, row: usize) -> T {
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

fn hash(key: *mut u8) -> usize {
    let hash = (key.addr() >> 3).wrapping_mul(0x9e37_79b1);
    hash ^ (hash >> 16)
}

/// Where a [Table] keeps its rows.
#[repr(C)]
pub struct Storage<R> {
    pub entries: *mut Entry,
    pub links: *mut u32,
    pub capacity: usize,
    pub used: usize,
    _row: PhantomData<R>,
}

impl<R> Storage<R> {
    pub const EMPTY: Self = Self {
        entries: ptr::null_mut(),
        links: ptr::null_mut(),
        capacity: 0,
        used: 0,
        _row: PhantomData,
    };

    pub const fn new(entries: *mut Entry, links: *mut u32, capacity: usize) -> Self {
        Self {
            entries,
            links,
            capacity,
            used: 0,
            _row: PhantomData,
        }
    }
}

impl<R: Row> Storage<R> {
    /// # Safety
    /// `entries` addresses `capacity` rows and `links` twice as many links, or `capacity` is zero.
    pub unsafe fn table(&self) -> Table<R> {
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

/// Registrations of the instance for `FinalizationRegistry`.
#[repr(C)]
pub struct Finalizers {
    pub registrations: Storage<Registration>,
    /// The registrations that the current checkpoint has yet to visit.
    pub rest: usize,
    /// A collection may have cleared targets since the last checkpoint.
    pub collected: bool,
}

/// Rows in insertion order. Links count rows from one, so zeroed links form an empty index.
pub struct Table<R> {
    pub rows: Rows<R>,
    /// The newest row of each bucket.
    newest: Rows<u32>,
    /// The next older row in the bucket of each row.
    older: Rows<u32>,
}

/// The rows of a table that leaves room for as many as are `live`.
pub fn capacity(live: usize) -> usize {
    let mut capacity = 8;
    while capacity < 2 * live {
        capacity *= 2;
    }
    capacity
}

impl<R: Row> Table<R> {
    fn bucket(&mut self, key: *mut u8) -> usize {
        hash(key) & self.newest.len().wrapping_sub(1)
    }

    /// The next row that `key` finds. `link` then leads to the older ones.
    fn next(&mut self, key: *mut u8, link: &mut u32) -> Option<(usize, R)> {
        while *link != 0 {
            let at = *link as usize - 1;
            *link = self.older.read(at);
            let row = self.rows.read(at);
            if row.key() == key {
                return Some((at, row));
            }
        }
        None
    }

    pub fn find(&mut self, key: *mut u8) -> Option<(usize, R)> {
        let bucket = self.bucket(key);
        let mut link = self.newest.read(bucket);
        self.next(key, &mut link)
    }

    /// Add a row after `used` others.
    pub fn put(&mut self, used: usize, row: R) {
        self.rows.set(used, row);
        let key = row.key();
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
            if !self.rows.read(row).life().is_null() {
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
            if !row.life().is_null() {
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

impl Table<Registration> {
    pub fn unregister(&mut self, registry: *mut u8, token: *mut u8) -> bool {
        let mut removed = false;
        let bucket = self.bucket(token);
        let mut link = self.newest.read(bucket);
        while let Some((at, row)) = self.next(token, &mut link) {
            if row.holding.key == registry {
                self.rows.set(at, Registration::VACANT);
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
            if !row.holding.key.is_null() && row.target.key.is_null() {
                self.rows.set(*rest, Registration::VACANT);
                return Some(row.holding);
            }
        }
        None
    }
}
