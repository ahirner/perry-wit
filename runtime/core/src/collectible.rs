//! Non-moving collectible storage. Compiled safe points publish roots before calling
//! `collect`. Shapes describe exact pointer offsets and an optional repetition stride, while
//! byte payloads use a null shape. Small objects occupy size-class pages with allocation and
//! mark bitmaps beside the payload. Each collection sweeps every page right after marking, so
//! marks never outlive their collection.
use alloc::{
    alloc::{alloc, dealloc, handle_alloc_error},
    boxed::Box,
    vec::Vec,
};
use core::{
    alloc::Layout,
    ptr::{self, NonNull},
};

const PAGE: usize = crate::layout::ALLOCATION_PAGE as usize;
// Leave room for talc's boundary metadata before the next aligned page. A full aligned
// payload would force the allocator to skip almost another page for every small page.
const PAYLOAD: usize = PAGE - 64;
const MAX_SMALL: usize = PAGE / 2;
/// Powers of two and their three-quarter midpoints, including the object header.
/// Eight-byte alignment is preserved while common 32-byte payloads fit 48-byte cells.
const CLASSES: usize = 11;

/// Size-class lookup table with one entry per eight-byte increment, derived at compile time
/// from the cell layout for direct indexing during allocation and release.
#[cfg(feature = "collectible")]
const CLASS_FOR_SIZE: [u8; MAX_SMALL / 8] = {
    let mut classes = [0; MAX_SMALL / 8];
    let mut index = 0;
    let mut class = 0;
    while index < classes.len() {
        while cell_of(class) < (index + 1) * 8 {
            class += 1;
        }
        classes[index] = class as u8;
        index += 1;
    }
    classes
};

#[cfg(feature = "collectible")]
fn class_of(required: usize) -> usize {
    usize::from(CLASS_FOR_SIZE[(required - 1) / 8])
}

// The bounded runtime shares these definitions but must not carry collectible lookup data.
#[cfg(not(feature = "collectible"))]
fn class_of(required: usize) -> usize {
    let power = required.max(16).next_power_of_two();
    let rank = power.trailing_zeros() as usize - 4;
    2 * rank - usize::from(rank > 0 && required <= power / 4 * 3)
}

const fn cell_of(class: usize) -> usize {
    if class.is_multiple_of(2) {
        16 << (class / 2)
    } else {
        24 << (class / 2)
    }
}

/// Allocation volume between collections of a small live heap. Each collection has a fixed
/// cost (roots, resources, the page walk), and one MiB still stays cache-resident.
const MIN_THRESHOLD: usize = 1024 * 1024;

#[repr(C)]
struct Header {
    shape: *const u32,
    size: usize,
}
const HEADER: usize = core::mem::size_of::<Header>();
#[cfg(target_arch = "wasm32")]
const _: () = assert!(HEADER == crate::layout::ALLOCATION_HEADER as usize);

/// Occupancy bitmap with one bit per slot for small pages holding at most 64 slots.
const fn bit(index: usize) -> u64 {
    1 << index
}
const _: () = assert!(PAYLOAD / cell_of(0) <= 64);

/// The bitmap of slots `0..slots`, for `1 <= slots <= 64`.
const fn all_slots(slots: usize) -> u64 {
    u64::MAX >> (64 - slots)
}

struct Page {
    memory: NonNull<u8>,
    layout: Layout,
    cell: usize,
    slots: usize,
    /// Slot bitmaps: live allocations, marked in the current collection, and free.
    allocated: u64,
    marked: u64,
    free: u64,
    poison: bool,
    listed: bool,
}

impl Page {
    /// A fresh page holding one new allocation in its first slot.
    fn with_allocation(
        cell: usize,
        poison: bool,
        size: usize,
        shape: *const u32,
    ) -> (Self, *mut u8) {
        let bytes = if cell <= MAX_SMALL {
            PAYLOAD
        } else {
            cell.next_multiple_of(PAGE)
        };
        let layout = Layout::from_size_align(bytes, PAGE).expect("page layout");
        // SAFETY: nonzero layout. Each payload is initialized before allocation publishes it.
        let memory =
            NonNull::new(unsafe { alloc(layout) }).unwrap_or_else(|| handle_alloc_error(layout));
        let slots = if cell > MAX_SMALL { 1 } else { PAYLOAD / cell };
        let mut page = Self {
            memory,
            layout,
            cell,
            slots,
            allocated: 0,
            marked: 0,
            free: all_slots(slots),
            poison: poison || cfg!(test),
            listed: false,
        };
        if page.poison {
            // SAFETY: this page exclusively owns its entire fresh allocation.
            unsafe { ptr::write_bytes(page.memory.as_ptr(), 0xdd, bytes) };
        }
        let object = page.initialize(0, size, shape);
        (page, object)
    }

    fn slot(&self, index: usize) -> *mut u8 {
        // SAFETY: callers use an index below `slots`.
        unsafe { self.memory.as_ptr().add(index * self.cell) }
    }

    fn release(&mut self, index: usize) {
        let slot = self.slot(index);
        // SAFETY: the entire slot belongs to this page and is no longer reachable.
        unsafe {
            if self.poison {
                ptr::write_bytes(slot, 0xdd, self.cell);
            }
        }
        self.free |= bit(index);
        self.allocated &= !bit(index);
    }

    /// Free unmarked allocations and clear the marks of this collection.
    fn sweep(&mut self, reclaimed: &mut usize) {
        let dead = self.allocated & !self.marked;
        *reclaimed += dead.count_ones() as usize * self.cell;
        if self.poison {
            let mut remaining = dead;
            while remaining != 0 {
                let slot = self.slot(remaining.trailing_zeros() as usize);
                // SAFETY: each selected slot is dead and belongs to this page.
                unsafe { ptr::write_bytes(slot, 0xdd, self.cell) };
                remaining &= remaining - 1;
            }
        }
        self.free |= dead;
        self.allocated &= self.marked;
        self.marked = 0;
    }

    fn allocate(&mut self, size: usize, shape: *const u32) -> Option<*mut u8> {
        if self.free == 0 {
            return None;
        }
        Some(self.initialize(self.free.trailing_zeros() as usize, size, shape))
    }

    fn initialize(&mut self, index: usize, size: usize, shape: *const u32) -> *mut u8 {
        let slot = self.slot(index);
        // SAFETY: the slot is free and large enough for header and payload.
        unsafe {
            (slot as *mut Header).write(Header { shape, size });
            ptr::write_bytes(slot.add(HEADER), 0, size);
        }
        self.free &= !bit(index);
        self.allocated |= bit(index);
        // SAFETY: every cell reserves HEADER bytes.
        unsafe { slot.add(HEADER) }
    }
}

impl Drop for Page {
    fn drop(&mut self) {
        // SAFETY: this page owns the allocation with its current layout.
        unsafe { dealloc(self.memory.as_ptr(), self.layout) };
    }
}

#[cfg(target_arch = "wasm32")]
struct DirectoryTable {
    /// Populated page entries, where a large allocation spans multiple entries.
    occupied: usize,
    pages: [*mut Page; 1024],
}

/// Two-level direct lookup for the guest's 32-bit address space. The host test version uses
/// the host address space without reserving a directory proportional to native addresses.
#[cfg(target_arch = "wasm32")]
#[derive(Default)]
struct Directory {
    tables: Vec<Option<Box<DirectoryTable>>>,
}
#[cfg(not(target_arch = "wasm32"))]
#[derive(Default)]
struct Directory {
    pages: alloc::collections::BTreeMap<usize, *mut Page>,
}

impl Directory {
    const fn new() -> Self {
        #[cfg(target_arch = "wasm32")]
        {
            Self { tables: Vec::new() }
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            Self {
                pages: alloc::collections::BTreeMap::new(),
            }
        }
    }

    fn get(&self, address: usize) -> *mut Page {
        let number = address / PAGE;
        #[cfg(target_arch = "wasm32")]
        {
            self.tables
                .get(number >> 10)
                .and_then(Option::as_ref)
                .map_or(ptr::null_mut(), |table| table.pages[number & 1023])
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.pages.get(&number).copied().unwrap_or(ptr::null_mut())
        }
    }

    fn set(&mut self, address: usize, page: *mut Page) {
        let number = address / PAGE;
        #[cfg(target_arch = "wasm32")]
        {
            let high = number >> 10;
            if self.tables.len() <= high {
                self.tables.resize_with(high + 1, || None);
            }
            let slot = &mut self.tables[high];
            if slot.is_none() && page.is_null() {
                return;
            }
            let table = slot.get_or_insert_with(|| {
                // SAFETY: zero is a valid count and null pointer; initialize directly on the heap.
                unsafe { Box::<DirectoryTable>::new_zeroed().assume_init() }
            });
            let previous = core::mem::replace(&mut table.pages[number & 1023], page);
            match (previous.is_null(), page.is_null()) {
                (true, false) => table.occupied += 1,
                (false, true) => table.occupied -= 1,
                _ => {}
            }
            if table.occupied == 0 {
                *slot = None;
            }
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            if page.is_null() {
                self.pages.remove(&number);
            } else {
                self.pages.insert(number, page);
            }
        }
    }
}

#[derive(Default, Debug, Clone, Copy)]
pub(crate) struct Counters {
    pub(crate) allocations: u64,
    pub(crate) collections: u64,
    pub(crate) live_bytes: usize,
    pub(crate) reserved_bytes: usize,
}

/// Bytes of marked payloads and of the memory that marking them read.
#[derive(Clone, Copy)]
struct Marked {
    live: usize,
    traced: usize,
}

/// A weak entry of a marked object.
#[cfg(any(feature = "ephemerons", test))]
struct Weak(*mut perry_abi::ephemeron::Entry);

#[cfg(any(feature = "ephemerons", test))]
impl Weak {
    fn key(&self) -> *mut u8 {
        // SAFETY: the marked object keeps its entries.
        unsafe { (*self.0).key }
    }

    fn value(&self) -> *mut u8 {
        // SAFETY: the marked object keeps its entries.
        unsafe { (*self.0).value }
    }

    fn clear(self) {
        // SAFETY: the marked object keeps its entries.
        unsafe {
            (*self.0).key = ptr::null_mut();
            (*self.0).value = ptr::null_mut();
        }
    }
}

/// Shapes are static arrays `[stride, number_of_offsets, offsets…]`. A zero stride traces
/// a single object, and a nonzero stride repeats the offsets across array storage. A stride of
/// [perry_abi::TAIL] | `start` traces the offsets once, then every pointer from `start` on.
/// Offsets identify native pointer fields.
pub(crate) struct Collector {
    pages: Vec<Option<Box<Page>>>,
    directory: Directory,
    available: [Vec<NonNull<Page>>; CLASSES],
    vacant: Vec<usize>,
    work: Vec<*mut u8>,
    /// Allocated cell bytes, including headers and size-class padding.
    volume: usize,
    threshold: usize,
    pressure_threshold: usize,
    /// Whether the last collection reclaimed most of what was allocated before it.
    recycles: bool,
    poison: bool,
    counters: Counters,
}

impl Default for Collector {
    fn default() -> Self {
        Self::new()
    }
}

impl Collector {
    pub(crate) const fn new() -> Self {
        Self {
            pages: Vec::new(),
            directory: Directory::new(),
            available: [const { Vec::new() }; CLASSES],
            vacant: Vec::new(),
            work: Vec::new(),
            volume: 0,
            threshold: MIN_THRESHOLD,
            pressure_threshold: 4096,
            recycles: false,
            poison: false,
            counters: Counters {
                allocations: 0,
                collections: 0,
                live_bytes: 0,
                reserved_bytes: 0,
            },
        }
    }

    /// Allocate zero-initialized storage of `size` bytes with pointer map `shape`.
    /// Callers establish safe points between allocation bursts and initialize described
    /// pointer fields before the next collection.
    ///
    /// # Safety
    /// `shape` is null or a static shape as documented on [Collector]. All described pointer
    /// fields must lie inside each object/repetition and be initialized before collection.
    pub(crate) unsafe fn allocate(&mut self, size: usize, shape: *const u32) -> *mut u8 {
        let size = size.max(1);
        let required = size.checked_add(HEADER).expect("allocation size overflow");
        let (class, cell) = if required <= MAX_SMALL {
            let class = class_of(required);
            (Some(class), cell_of(class))
        } else {
            (
                None,
                required.next_multiple_of(core::mem::align_of::<Header>()),
            )
        };
        self.volume = self.volume.saturating_add(cell);
        self.counters.allocations += 1;
        self.counters.live_bytes += size;
        if let Some(class) = class {
            while let Some(&pointer) = self.available[class].last() {
                // SAFETY: small pages have stable boxed storage owned until collector drop.
                let page = unsafe { &mut *pointer.as_ptr() };
                if let Some(object) = page.allocate(size, shape) {
                    return object;
                }
                page.listed = false;
                self.available[class].pop();
            }
        }
        // Keep allocation metadata below the payload so a large tail block can grow.
        let (mut page, object) = if cell > MAX_SMALL {
            if self.vacant.is_empty() {
                self.pages.reserve(1);
            }
            let storage = Box::<Page>::new_uninit();
            let (page, object) = Page::with_allocation(cell, self.poison, size, shape);
            (Box::write(storage, page), object)
        } else {
            let (page, object) = Page::with_allocation(cell, self.poison, size, shape);
            (Box::new(page), object)
        };
        let pointer = NonNull::from(&mut *page);
        for offset in (0..page.layout.size()).step_by(PAGE) {
            self.directory
                .set(page.memory.as_ptr() as usize + offset, pointer.as_ptr());
        }
        self.counters.reserved_bytes += page.layout.size();
        if let Some(class) = class {
            self.available[class].push(pointer);
            page.listed = true;
        }
        if let Some(index) = self.vacant.pop() {
            self.pages[index] = Some(page);
        } else {
            self.pages.push(Some(page));
        }
        object
    }

    /// Payload size at an exact live allocation start.
    pub(crate) fn allocation_size(&self, allocation: *mut u8) -> Option<usize> {
        self.allocated_slot(allocation)?;
        // SAFETY: an allocated slot starts with an initialized header.
        Some(unsafe { (*allocation.sub(HEADER).cast::<Header>()).size })
    }

    /// The page and slot index of an exact payload start, allocated or not.
    fn exact_slot(&self, object: *mut u8) -> Option<(*mut Page, usize)> {
        let page = self.directory.get(object as usize);
        if page.is_null() {
            return None;
        }
        // SAFETY: the directory refers to stable pages owned by this collector.
        let (memory, cell, slots) = unsafe { ((*page).memory, (*page).cell, (*page).slots) };
        let offset = (object as usize).wrapping_sub(memory.as_ptr() as usize + HEADER);
        let index = offset / cell;
        (index < slots && offset.is_multiple_of(cell)).then_some((page, index))
    }

    /// [Self::exact_slot] of a currently allocated payload.
    fn allocated_slot(&self, object: *mut u8) -> Option<(*mut Page, usize)> {
        self.exact_slot(object).filter(|&(page, index)| {
            // SAFETY: as in `exact_slot`.
            unsafe { (*page).allocated & bit(index) != 0 }
        })
    }

    /// Enlarge an exclusive payload in place and zero newly exposed bytes.
    ///
    /// # Safety
    /// `object` is the exact start of a live allocation, with no interior aliases or host borrows.
    /// Its shape remains valid for `size` bytes. Failure preserves its pointer, size and contents.
    pub(crate) unsafe fn grow_in_place(&mut self, object: *mut u8, size: usize) -> bool {
        let Some((page, _)) = self.allocated_slot(object) else {
            return false;
        };
        // SAFETY: directory pages are owned by this collector; no other page reference is live.
        let page = unsafe { &mut *page };
        let header = unsafe { &mut *object.sub(HEADER).cast::<Header>() };
        let old_cell = page.cell;
        let old_size = header.size;
        if size <= old_size {
            return size == old_size;
        }
        let Some(required) = size.checked_add(HEADER) else {
            return false;
        };
        if page.cell <= MAX_SMALL {
            if required > page.cell {
                return false;
            }
        } else {
            let Some(cell) = required.checked_next_multiple_of(core::mem::align_of::<Header>())
            else {
                return false;
            };
            if cell > page.layout.size() {
                let Some(bytes) = cell.checked_next_multiple_of(PAGE) else {
                    return false;
                };
                let Ok(layout) = Layout::from_size_align(bytes, PAGE) else {
                    return false;
                };
                #[cfg(all(target_arch = "wasm32", feature = "collectible"))]
                let grown = unsafe {
                    crate::ALLOCATOR.grow_in_place(page.memory.as_ptr(), page.layout, bytes)
                };
                #[cfg(not(all(target_arch = "wasm32", feature = "collectible")))]
                let grown = false;
                if !grown {
                    return false;
                }
                for offset in (page.layout.size()..bytes).step_by(PAGE) {
                    self.directory
                        .set(page.memory.as_ptr() as usize + offset, page);
                }
                self.counters.reserved_bytes += bytes - page.layout.size();
                page.layout = layout;
            }
            page.cell = cell;
        }
        // SAFETY: the old payload survived growth; the new range is owned and unobserved.
        unsafe { ptr::write_bytes(object.add(old_size), 0, size - old_size) };
        header.size = size;
        self.volume = self.volume.saturating_add(page.cell - old_cell);
        self.counters.live_bytes += size - old_size;
        true
    }

    pub(crate) fn due(&self) -> bool {
        let due = self.volume >= self.threshold;
        #[cfg(all(target_arch = "wasm32", feature = "collectible"))]
        let due = due
            || self.volume >= self.pressure_threshold && {
                let unusable = if self.recycles {
                    crate::ALLOCATOR.fragments()
                } else {
                    0
                };
                crate::ALLOCATOR.available() < 8192 + unusable
            };
        due
    }
    pub(crate) fn counters(&self) -> Counters {
        self.counters
    }

    pub(crate) fn directory_tables(&self) -> usize {
        #[cfg(target_arch = "wasm32")]
        {
            self.directory.tables.iter().flatten().count()
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            0
        }
    }

    pub(crate) fn set_poison(&mut self, enabled: bool) {
        self.poison = enabled;
        for page in self.pages.iter_mut().flatten() {
            page.poison = enabled || cfg!(test);
        }
    }

    /// Release a proven non-escaping small frame at activation exit by direct page lookup.
    ///
    /// # Safety
    /// `object` is an exact allocation pointer with no remaining aliases or retained children.
    pub(crate) unsafe fn release_frame(&mut self, object: *mut u8) {
        let (page, index) = self
            .allocated_slot(object)
            .expect("a released frame starts a live allocation and is released once");
        // SAFETY: directory pages are owned by this collector; no other page reference is live.
        let page = unsafe { &mut *page };
        assert!(page.cell <= MAX_SMALL, "frame exceeds small storage");
        // SAFETY: an allocated slot starts with an initialized header.
        let size = unsafe { object.sub(HEADER).cast::<Header>().read().size };
        self.counters.live_bytes -= size;
        page.release(index);
        if !page.listed {
            let class = class_of(page.cell);
            self.available[class].push(NonNull::from(&mut *page));
            page.listed = true;
        }
    }

    fn mark(&mut self, object: *mut u8) {
        let page = self.directory.get(object as usize);
        if page.is_null() {
            return;
        }
        // SAFETY: the directory only holds stable boxed pages owned by this collector.
        let page = unsafe { &mut *page };
        let offset = (object as usize).wrapping_sub(page.memory.as_ptr() as usize);
        if offset < HEADER {
            return;
        }
        let index = (offset - HEADER) / page.cell;
        if index >= page.slots {
            return;
        }
        // Only allocated slots may provide an interior owner, and each is traced once.
        if page.allocated & bit(index) == 0 || page.marked & bit(index) != 0 {
            return;
        }
        let payload = page.slot(index);
        // SAFETY: an allocated slot starts with an initialized header.
        let size = unsafe { (*(payload as *const Header)).size };
        let within = offset - index * page.cell;
        if within < HEADER || within >= HEADER + size {
            return;
        }
        page.marked |= bit(index);
        // SAFETY: the exact pointer lies within this allocated payload.
        self.work.push(unsafe { payload.add(HEADER) });
    }

    /// Mark what is reachable, where the value of a weak entry is once its key is. Returns the
    /// marked byte totals and the entries whose keys are unreachable.
    #[cfg(any(feature = "ephemerons", test))]
    fn reach(&mut self) -> (Marked, Vec<Weak>) {
        let mut marked = Marked { live: 0, traced: 0 };
        let mut pending = Vec::new();
        loop {
            let step = self.drain(&mut pending);
            marked.live += step.live;
            marked.traced += step.traced;
            if !self.settle(&mut pending) {
                return (marked, pending);
            }
        }
    }

    /// Mark the values of entries whose keys are alive, and forget those entries. Returns whether
    /// there were any.
    #[cfg(any(feature = "ephemerons", test))]
    fn settle(&mut self, pending: &mut Vec<Weak>) -> bool {
        let waiting = pending.len();
        let mut at = 0;
        while at < pending.len() {
            if self.lives(pending[at].key()) {
                self.mark(pending[at].value());
                pending.swap_remove(at);
            } else {
                at += 1;
            }
        }
        pending.len() < waiting
    }

    fn drain(
        &mut self,
        #[cfg(any(feature = "ephemerons", test))] pending: &mut Vec<Weak>,
    ) -> Marked {
        let mut live = 0;
        let mut traced = 0;
        while let Some(object) = self.work.pop() {
            // SAFETY: mark only enqueues allocated payload starts.
            let header = unsafe { &*object.sub(HEADER).cast::<Header>() };
            live += header.size;
            traced += HEADER;
            if header.shape.is_null() {
                continue;
            }
            traced += header.size;
            // SAFETY: shape validity is guaranteed by allocate's contract.
            let (stride, count) =
                unsafe { (*header.shape as usize, *header.shape.add(1) as usize) };
            #[cfg(any(feature = "ephemerons", test))]
            if stride == perry_abi::ephemeron::STRIDE as usize {
                let entries = object.cast::<perry_abi::ephemeron::Entry>();
                let count = header.size / size_of::<perry_abi::ephemeron::Entry>();
                pending.extend(
                    (0..count)
                        // SAFETY: the shape describes an allocation full of entries.
                        .map(|index| Weak(unsafe { entries.add(index) }))
                        .filter(|entry| !entry.key().is_null()),
                );
                continue;
            }
            let (stride, tail) = if stride & perry_abi::TAIL as usize == 0 {
                (stride, None)
            } else {
                (0, Some(stride & !(perry_abi::TAIL as usize)))
            };
            let mut base = 0;
            loop {
                for field in 0..count {
                    let offset = unsafe { *header.shape.add(2 + field) as usize };
                    assert!(
                        base + offset + core::mem::size_of::<*mut u8>() <= header.size,
                        "pointer outside allocation"
                    );
                    let child =
                        unsafe { object.add(base + offset).cast::<*mut u8>().read_unaligned() };
                    self.mark(child);
                }
                if stride == 0 || base + stride >= header.size {
                    break;
                }
                base += stride;
            }
            if let Some(start) = tail {
                let word = core::mem::size_of::<*mut u8>();
                for at in (start..header.size.saturating_sub(word - 1)).step_by(word) {
                    // SAFETY: `at` addresses a whole pointer inside the payload.
                    self.mark(unsafe { object.add(at).cast::<*mut u8>().read_unaligned() });
                }
            }
        }
        Marked { live, traced }
    }

    /// Keys outside the collectible heap have instance lifetime.
    #[cfg(any(feature = "ephemerons", test))]
    fn lives(&self, key: *mut u8) -> bool {
        self.directory.get(key as usize).is_null() || self.is_marked(key)
    }

    /// Trace `roots` without a weak-owner finalization callback.
    ///
    /// # Safety
    /// All live pointer fields satisfy their allocation's shape.
    #[cfg(test)]
    pub(crate) unsafe fn collect(&mut self, roots: &[*mut u8]) {
        unsafe { self.collect_with(roots, |_| {}) };
    }

    /// The exact allocation was marked in this collection. Only valid between marking and sweep.
    #[cfg(any(feature = "collectible", not(target_arch = "wasm32")))]
    pub(crate) fn is_marked(&self, object: *mut u8) -> bool {
        self.exact_slot(object).is_some_and(|(page, index)| {
            // SAFETY: directory entries refer to stable, allocated pages.
            unsafe { (*page).marked & bit(index) != 0 }
        })
    }

    /// Trace the supplied precise roots, run `finalize` on weak external owners, then sweep
    /// every page. Dead large blocks and surplus empty small pages return to talc.
    ///
    /// # Safety
    /// All live pointer fields satisfy their allocation's shape.
    pub(crate) unsafe fn collect_with(&mut self, roots: &[*mut u8], finalize: impl FnOnce(&Self)) {
        self.work.clear();
        for &root in roots {
            self.mark(root);
        }
        #[cfg(any(feature = "ephemerons", test))]
        let Marked { live, traced } = {
            let (marked, dead) = self.reach();
            for entry in dead {
                entry.clear();
            }
            marked
        };
        #[cfg(not(any(feature = "ephemerons", test)))]
        let Marked { live, traced } = self.drain();
        finalize(self);
        for list in &mut self.available {
            list.clear();
        }
        let threshold = live.max(MIN_THRESHOLD);
        // Empty small pages kept for the allocations before the next collection. Releasing
        // the rest keeps each collection's page walk proportional to the live heap.
        let mut spare = threshold.div_ceil(PAYLOAD);
        let mut reclaimed = 0;
        for (index, entry) in self.pages.iter_mut().enumerate() {
            let Some(page) = entry else {
                continue;
            };
            page.sweep(&mut reclaimed);
            let small = page.cell <= MAX_SMALL;
            if page.allocated == 0 && (!small || spare == 0) {
                for offset in (0..page.layout.size()).step_by(PAGE) {
                    self.directory
                        .set(page.memory.as_ptr() as usize + offset, ptr::null_mut());
                }
                self.counters.reserved_bytes -= page.layout.size();
                *entry = None;
                self.vacant.push(index);
                continue;
            }
            spare -= usize::from(page.allocated == 0);
            page.listed = small && page.free != 0;
            if page.listed {
                self.available[class_of(page.cell)].push(NonNull::from(&mut **page));
            }
        }
        // Back off unproductive pressure collections with the traced graph's size. Opaque
        // payloads cost one mark; a retained byte buffer must not delay header reclamation.
        self.recycles = live == 0 || reclaimed >= (self.volume / 2).max(2048);
        self.pressure_threshold = if self.recycles {
            4096
        } else {
            traced.max(4096)
        };
        self.volume = 0;
        #[cfg(feature = "ephemerons")]
        {
            self.pressure_threshold = self.pressure_threshold.max(traced / 2);
        }
        self.threshold = threshold;
        self.counters.collections += 1;
        self.counters.live_bytes = live;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const LINK: [u32; 3] = [0, 1, 0];

    #[test]
    fn weak_values_survive_only_while_their_keys_are_reachable() {
        use perry_abi::ephemeron::{Entry, SHAPE};
        let mut heap = Collector::new();
        unsafe {
            let first = heap.allocate(1, ptr::null());
            let second = heap.allocate(1, ptr::null());
            let value = heap.allocate(1, ptr::null());
            let table = heap
                .allocate(3 * size_of::<Entry>(), SHAPE.as_ptr())
                .cast::<[Entry; 3]>();
            (*table)[0] = Entry { key: second, value };
            (*table)[2] = Entry {
                key: first,
                value: second,
            };
            heap.collect(&[table.cast(), first]);
            assert!(heap.allocation_size(value).is_some());
            (*table)[2].value = first;
            heap.collect(&[table.cast()]);
            for object in [first, second, value] {
                assert!(heap.allocation_size(object).is_none());
            }
            assert!((*table).iter().all(|entry| entry.key.is_null()));
        }
    }

    #[test]
    fn midpoint_classes_preserve_alignment_and_trace_recycled_slots() {
        for required in 1..=MAX_SMALL {
            let class = class_of(required);
            let cell = cell_of(class);
            assert!(cell >= required && cell.is_multiple_of(8));
            assert!(class == 0 || cell_of(class - 1) < required);
        }
        let mut heap = Collector::new();
        let mut roots = Vec::new();
        unsafe {
            for class in 1..CLASSES {
                let size = cell_of(class) - HEADER;
                for _ in 0..100 {
                    let child = heap.allocate(8, ptr::null());
                    let parent = heap.allocate(size, LINK.as_ptr());
                    assert_eq!(parent as usize % 8, 0);
                    parent.cast::<*mut u8>().write(child);
                    roots.push(parent);
                }
            }
            heap.collect(&roots);
            for parent in roots {
                assert!(
                    heap.allocation_size(parent.cast::<*mut u8>().read())
                        .is_some()
                );
            }
            heap.collect(&[]);
            assert_eq!(heap.counters().live_bytes, 0);
        }
    }

    #[test]
    fn fresh_and_recycled_payloads_are_zeroed() {
        let mut heap = Collector::new();
        for size in [1, 7, 8, 15, 16, 24, 56, 128, 256, 500, 600, 4096] {
            for _ in 0..2 {
                // SAFETY: these opaque allocations are live until collection and hold no pointers.
                unsafe {
                    let object = heap.allocate(size, ptr::null());
                    let bytes = core::slice::from_raw_parts_mut(object, size);
                    assert!(bytes.iter().all(|&byte| byte == 0));
                    bytes.fill(0xa5);
                    heap.collect(&[]);
                }
            }
        }
    }

    #[test]
    fn cycles_survive_and_overwritten_edges_are_reclaimed() {
        let mut heap = Collector::new();
        // SAFETY: each object contains exactly one initialized pointer; roots are explicit.
        unsafe {
            let a = heap.allocate(core::mem::size_of::<usize>(), LINK.as_ptr());
            let b = heap.allocate(core::mem::size_of::<usize>(), LINK.as_ptr());
            a.cast::<*mut u8>().write(b);
            b.cast::<*mut u8>().write(a);
            heap.collect(&[a]);
            assert_eq!(
                heap.counters().live_bytes,
                2 * core::mem::size_of::<usize>()
            );
            a.cast::<*mut u8>().write(ptr::null_mut());
            heap.collect(&[a]);
            assert_eq!(heap.counters().live_bytes, core::mem::size_of::<usize>());
            assert!(heap.counters().reserved_bytes <= PAGE);
            heap.collect(&[]);
            assert_eq!(heap.counters().live_bytes, 0);
        }
    }

    #[test]
    fn volume_triggers_and_size_classes_reuse_dead_slots() {
        let mut heap = Collector::new();
        // SAFETY: opaque payloads contain no pointers and are dead before each collection.
        unsafe {
            let count = MIN_THRESHOLD.div_ceil(cell_of(class_of(HEADER + 1)));
            for _ in 0..3 {
                for _ in 0..count {
                    assert!(!heap.due());
                    let slot = heap.allocate(1, ptr::null());
                    assert!(heap.grow_in_place(slot, 2));
                }
                assert!(heap.due());
                assert_eq!(heap.counters().live_bytes, 2 * count);
                heap.collect(&[]);
            }
        }
        assert!(heap.counters().collections > 1);
        assert_eq!(heap.counters().live_bytes, 0);
        assert!(heap.counters().reserved_bytes <= 3 * MIN_THRESHOLD);
    }

    #[test]
    fn repeated_pointer_slots_trace_without_recursion() {
        const ARRAY: [u32; 3] = [core::mem::size_of::<usize>() as u32, 1, 0];
        let mut heap = Collector::new();
        // SAFETY: the array is zeroed on allocation; all occupied slots hold payload starts.
        unsafe {
            let array = heap.allocate(10_000 * core::mem::size_of::<usize>(), ARRAY.as_ptr());
            for index in 0..10_000 {
                let node = heap.allocate(8, ptr::null());
                array.cast::<*mut u8>().add(index).write(node);
            }
            heap.collect(&[array, core::ptr::dangling_mut::<u8>()]);
            assert_eq!(
                heap.counters().live_bytes,
                10_000 * (8 + core::mem::size_of::<usize>())
            );
            let before = heap.counters().reserved_bytes;
            heap.collect(&[]);
            assert_eq!(heap.counters().live_bytes, 0);
            let after = heap.counters().reserved_bytes;
            assert_eq!(
                before - after,
                (10_000 * core::mem::size_of::<usize>() + HEADER).next_multiple_of(PAGE)
            );
            for _ in 0..10_000 {
                heap.allocate(8, ptr::null());
            }
            assert_eq!(heap.counters().reserved_bytes, after);
            heap.collect(&[]);
            // A tail shape traces its fixed field once, skips the word before the tail, then
            // traces every tail word.
            let word = core::mem::size_of::<usize>();
            let shape = [perry_abi::TAIL | (2 * word as u32), 1, 0];
            let node = heap.allocate(4 * word, shape.as_ptr());
            for index in 0..4 {
                node.cast::<*mut u8>()
                    .add(index)
                    .write(heap.allocate(8, ptr::null()));
            }
            heap.collect(&[node]);
            assert_eq!(heap.counters().live_bytes, 4 * word + 3 * 8);
        }
    }
    #[test]
    fn grown_pointer_storage_is_zeroed_traced_and_reclaimed() {
        const ARRAY: [u32; 3] = [core::mem::size_of::<usize>() as u32, 1, 0];
        let mut heap = Collector::new();
        // SAFETY: the exclusive pointer array grows within its allocated page. Each pointer
        // is initialized before collection; only the explicit interior root remains live.
        unsafe {
            let array = heap.allocate(600, ARRAY.as_ptr());
            let first = heap.allocate(8, ptr::null());
            array.cast::<*mut u8>().write(first);
            let reserved = heap.counters().reserved_bytes;
            assert!(heap.grow_in_place(array, 800));
            assert_eq!(heap.counters().reserved_bytes, reserved);
            assert!(
                core::slice::from_raw_parts(array.add(600), 200)
                    .iter()
                    .all(|&byte| byte == 0)
            );
            let last = heap.allocate(8, ptr::null());
            array.add(792).cast::<*mut u8>().write(last);
            assert_eq!(heap.allocation_size(array), Some(800));
            assert_eq!(heap.allocation_size(array.add(1)), None);
            heap.collect(&[array.add(799)]);
            assert_eq!(heap.counters().live_bytes, 816);
            assert_eq!(array.cast::<*mut u8>().read(), first);
            assert_eq!(array.add(792).cast::<*mut u8>().read(), last);
            heap.collect(&[]);
            assert_eq!(heap.counters().live_bytes, 0);
        }
    }
}
