//! Precise roots at generated safe points. Each compiled activation keeps its references in a
//! root frame, and suspended operations hold independent pin tokens until acknowledgement.
use crate::collectible::Collector;
use crate::instance::instance_state;
use alloc::{boxed::Box, vec::Vec};
use core::ptr::{self, NonNull};

/// A pin table entry: an owner pinned for a task, or a free entry. A free entry is a null
/// owner, so an entry takes two words.
#[derive(Clone, Copy)]
enum Pin {
    Held {
        object: NonNull<u8>,
        task: *mut crate::region::Task,
    },
    /// Links the free entries: the token of the next one, or 0.
    Free { next: u32 },
}

impl Pin {
    fn object(&self) -> Option<*mut u8> {
        match *self {
            Pin::Held { object, .. } => Some(object.as_ptr()),
            Pin::Free { .. } => None,
        }
    }

    /// Free the entry with `token`, ahead of the free list that `free` starts.
    fn release(&mut self, token: u32, free: &mut u32) {
        *self = Pin::Free { next: *free };
        *free = token;
    }
}

#[cfg(target_arch = "wasm32")]
const _: () = {
    use crate::layout::roots::{BOTTOM, LIMIT, TOP};
    assert!(core::mem::size_of::<Pin>() == 2 * core::mem::size_of::<usize>());
    assert!(core::mem::offset_of!(RootStack, top) == TOP as usize);
    assert!(core::mem::offset_of!(RootStack, bottom) == BOTTOM as usize);
    assert!(core::mem::offset_of!(RootStack, limit) == LIMIT as usize);
};

/// Slots of the first chunk. Each later chunk doubles, for up to eight doublings, and a larger
/// frame gets a chunk of its own size.
const FIRST_CHUNK: usize = 256;
/// Chunks of a root stack: more slots than the guest's native stack has room for frames.
const CHUNKS: usize = 24;

/// Root slots in chunks that never move, so a frame's address stays valid while nested calls
/// reserve more. Generated code reads the descriptor prefix: it reserves `[top, top + n)` in
/// place when that range lies within `[bottom, limit)`, restores `top` to release, and calls
/// [perry_roots_frame] otherwise. Released frames lower `top` without switching chunks, so
/// `top` may lie in an earlier chunk than the descriptor until the next reservation.
#[repr(C)]
pub struct RootStack {
    top: *mut *mut u8,
    bottom: *mut *mut u8,
    limit: *mut *mut u8,
    /// Chunks in stack order. Those beyond the one holding `top` hold no frames and no saved
    /// marks, and wait for reuse.
    chunks: [Chunk; CHUNKS],
}

/// The slots `[start, end)` of one allocation, or none yet. The allocation has one more slot
/// past `end`, so no other chunk starts at `end` and each address lies in at most one chunk's
/// `[start, end]`.
struct Chunk {
    start: *mut *mut u8,
    end: *mut *mut u8,
    /// End of the frames reserved here when a later chunk became current.
    frozen: *mut *mut u8,
}

impl Chunk {
    const NONE: Self = Self {
        start: ptr::null_mut(),
        end: ptr::null_mut(),
        frozen: ptr::null_mut(),
    };

    fn capacity(&self) -> usize {
        (self.end as usize - self.start as usize) / core::mem::size_of::<*mut u8>()
    }

    fn holds(&self, address: *mut *mut u8) -> bool {
        self.start <= address && address <= self.end
    }

    /// Make this the chunk at stack position `index`, with room for at least `count` slots.
    fn provide(&mut self, index: usize, count: usize) {
        if count <= self.capacity() {
            return;
        }
        let size = count.max(FIRST_CHUNK << index.min(8));
        let start =
            Box::leak(alloc::vec![ptr::null_mut(); size + 1].into_boxed_slice()).as_mut_ptr();
        // The replaced chunk drops, which frees its slots.
        *self = Self {
            start,
            end: start.wrapping_add(size),
            frozen: start,
        };
    }
}

impl Drop for Chunk {
    fn drop(&mut self) {
        if !self.start.is_null() {
            let slots = ptr::slice_from_raw_parts_mut(self.start, self.capacity() + 1);
            // SAFETY: `provide` leaked these slots as a boxed slice.
            drop(unsafe { Box::from_raw(slots) });
        }
    }
}

/// The slots from `from` to `to`.
///
/// # Safety
/// `from <= to` lie in one chunk's `[start, end]`.
unsafe fn slots<'a>(from: *mut *mut u8, to: *mut *mut u8) -> &'a [*mut u8] {
    unsafe { core::slice::from_raw_parts(from, to.offset_from_unsigned(from)) }
}

impl RootStack {
    const fn new() -> Self {
        Self {
            top: ptr::null_mut(),
            bottom: ptr::null_mut(),
            limit: ptr::null_mut(),
            chunks: [const { Chunk::NONE }; CHUNKS],
        }
    }

    /// Reserve `count` zeroed slots at `top`, or at the start of the next chunk when they do
    /// not fit in the chunk holding `top`. That chunk keeps its slots even without frames,
    /// since a saved mark may point at its start.
    fn frame(&mut self, count: u32) -> *mut *mut u8 {
        let count = count as usize;
        let top = self.top;
        let holding = self
            .chunks
            .iter_mut()
            .enumerate()
            .find(|(_, chunk)| !top.is_null() && chunk.holds(top));
        let (index, base) = match holding {
            Some((index, chunk)) if top.wrapping_add(count) <= chunk.end => (index, Some(top)),
            Some((index, chunk)) => {
                chunk.frozen = top;
                (index + 1, None)
            }
            None => {
                assert!(top.is_null(), "root stack top outside its chunks");
                (0, None)
            }
        };
        let Some(chunk) = self.chunks.get_mut(index) else {
            panic!("root stack exhausted");
        };
        let base = base.unwrap_or_else(|| {
            chunk.provide(index, count);
            chunk.start
        });
        // SAFETY: the `count` slots at `base` lie in the chunk.
        unsafe { ptr::write_bytes(base, 0, count) };
        self.bottom = chunk.start;
        self.limit = chunk.end;
        self.top = base.wrapping_add(count);
        base
    }

    /// Whether no frame holds a slot. A chunk that froze without frames below `top` reads as
    /// holding one, which only defers task-end collection.
    fn is_empty(&self) -> bool {
        let [first, ..] = &self.chunks;
        self.top.is_null() || self.top == first.start
    }

    /// Append the slots reserved since `mark`, an earlier `top`, to `roots`, bottom first; a
    /// null mark is the bottom of the stack.
    // One copy serves every collector.
    #[inline(never)]
    fn copy_since(&self, mark: *mut *mut u8, roots: &mut Vec<*mut u8>) {
        let top = self.top;
        let mut reached = mark.is_null();
        if !top.is_null() {
            for chunk in &self.chunks {
                let holding = chunk.holds(top);
                let end = if holding { top } else { chunk.frozen };
                let from = if reached {
                    Some(chunk.start)
                } else {
                    (chunk.start <= mark && mark <= end).then_some(mark)
                };
                if let Some(from) = from {
                    reached = true;
                    // SAFETY: a chunk up to the current one was current once, so its frames
                    // end at `frozen`, or at `top` in the chunk holding it, and `mark` lies
                    // within them.
                    roots.extend_from_slice(unsafe { slots(from, end) });
                }
                if holding {
                    break;
                }
            }
        }
        assert!(reached, "root mark outside the reserved slots");
    }
}

#[derive(Default)]
struct GrowthMetrics {
    in_place: u64,
    fallback: u64,
    copied: u64,
}

/// Resize private buffer storage after any host transfer has acknowledged completion.
///
/// # Safety
/// A non-null `old` is an exact live allocation of `old_size` bytes with `initialized` live bytes.
/// The caller owns it exclusively, with no shared slices or outstanding mutable host borrow.
/// `shape` remains valid for the new size. No collection occurs inside this helper.
pub(crate) unsafe fn resize_buffer(
    old: *mut u8,
    old_size: u32,
    new_size: u32,
    initialized: u32,
    shape: *const u32,
) -> *mut u8 {
    assert!(
        initialized <= old_size && old_size <= new_size,
        "buffer resize bounds"
    );
    let roots = roots();
    if !old.is_null() {
        let pinned = !roots.pins.is_empty()
            && roots.heap.allocation_size(old).is_some_and(|size| {
                roots
                    .pins
                    .iter()
                    .filter_map(Pin::object)
                    .any(|object| (object as usize).wrapping_sub(old as usize) < size)
            });
        if !pinned && unsafe { roots.heap.grow_in_place(old, new_size as usize) } {
            if let Some(metrics) = &mut roots.growth_metrics {
                metrics.in_place += 1;
            }
            return old;
        }
        if let Some(metrics) = &mut roots.growth_metrics {
            metrics.fallback += 1;
        }
    }
    let new = unsafe { roots.heap.allocate(new_size as usize, shape) };
    if initialized != 0 {
        unsafe { ptr::copy_nonoverlapping(old, new, initialized as usize) };
        if let Some(metrics) = &mut roots.growth_metrics {
            metrics.copied += u64::from(initialized);
        }
    }
    new
}

pub(crate) struct Roots {
    heap: Collector,
    stack: RootStack,
    pins: Vec<Pin>,
    /// Token of the first free pin entry, or 0.
    free_pin: u32,
    tasks: Vec<*mut crate::region::Task>,
    /// Roots gathered for one collection or capture, empty in between.
    snapshot: Vec<*mut u8>,
    globals: Vec<*mut *mut u8>,
    force_collection: bool,
    growth_metrics: Option<Box<GrowthMetrics>>,
    transfer_copied_bytes: u64,
}

impl Roots {
    const fn new() -> Self {
        Self {
            heap: Collector::new(),
            stack: RootStack::new(),
            pins: Vec::new(),
            free_pin: 0,
            tasks: Vec::new(),
            snapshot: Vec::new(),
            globals: Vec::new(),
            force_collection: false,
            growth_metrics: None,
            transfer_copied_bytes: 0,
        }
    }

    unsafe fn collect(&mut self) {
        self.snapshot.clear();
        self.stack.copy_since(ptr::null_mut(), &mut self.snapshot);
        // SAFETY: compiled module cells are static, pointer-typed storage.
        self.snapshot
            .extend(self.globals.iter().map(|slot| unsafe { **slot }));
        self.snapshot
            .extend(self.pins.iter().filter_map(Pin::object));
        for &task in &self.tasks {
            // SAFETY: tasks register on entry and unregister before their storage is released.
            unsafe { (*task).trace_roots(&mut self.snapshot) };
        }
        // SAFETY: the caller established a safe point and registered all temporary roots.
        #[cfg(any(feature = "collectible", not(target_arch = "wasm32")))]
        unsafe {
            crate::resources::trace(&mut self.snapshot)
        };
        unsafe {
            self.heap.collect_with(&self.snapshot, |heap| {
                #[cfg(any(feature = "collectible", not(target_arch = "wasm32")))]
                crate::resources::finalize(heap);
                #[cfg(all(not(feature = "collectible"), target_arch = "wasm32"))]
                let _ = heap;
            })
        };
        self.snapshot.clear();
    }

    /// Pin `object` for `task`; returns the token that releases it.
    fn pin(&mut self, object: *mut u8, task: *mut crate::region::Task) -> u32 {
        let Some(object) = NonNull::new(object) else {
            panic!("a pin needs an owner");
        };
        let held = Pin::Held { object, task };
        let token = self.free_pin;
        // Token 0 wraps to an index no pin table reaches.
        if let Some(entry) = self.pins.get_mut(token.wrapping_sub(1) as usize) {
            let Pin::Free { next } = core::mem::replace(entry, held) else {
                panic!("the free pin list reaches a held pin");
            };
            self.free_pin = next;
            return token;
        }
        self.pins.push(held);
        u32::try_from(self.pins.len()).expect("too many pins")
    }

    fn unpin(&mut self, token: u32) {
        // Token 0 wraps to an index no pin table reaches.
        let pin = self
            .pins
            .get_mut(token.wrapping_sub(1) as usize)
            .expect("invalid pin token");
        assert!(pin.object().is_some(), "pin released twice");
        pin.release(token, &mut self.free_pin);
    }
}

instance_state!(ROOTS, roots_state, roots, Option<Box<Roots>>, None);

#[allow(clippy::mut_from_ref)]
fn roots() -> &'static mut Roots {
    // SAFETY: called synchronously on the component instance's only guest thread.
    unsafe {
        let state = &mut *roots_state();
        state.get_or_insert_with(initialize_roots)
    }
}

/// Keep the one-time initializer's stack temporaries out of ordinary root lookups.
#[cold]
fn initialize_roots() -> Box<Roots> {
    Box::new(Roots::new())
}

/// Allocate collectible storage without running a collection.
///
/// # Safety
/// `shape` obeys [Collector::allocate]'s static shape contract.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_gc_alloc(size: u32, shape: *const u32) -> *mut u8 {
    // SAFETY: shape validity is the caller's contract.
    unsafe { roots().heap.allocate(size as usize, shape) }
}

/// # Safety
/// `frame` has the nonescaping lifetime established by the MIR frame-storage pass.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_frame_free(frame: *mut u8) {
    unsafe { roots().heap.release_frame(frame) };
}

/// The descriptor stays at one address for the instance lifetime.
#[unsafe(no_mangle)]
pub extern "C" fn perry_roots_state() -> *mut RootStack {
    &raw mut roots().stack
}

/// Reserve `count` zeroed root slots without collecting; they stay in place until generated
/// code restores `top` to the returned address.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_roots_frame(count: u32) -> *mut *mut u8 {
    roots().stack.frame(count)
}

/// Collect at a generated safe point when allocation volume reaches the live-size threshold.
///
/// # Safety
/// Every live reference is in the root stack, a pin, or reachable through a precise shape.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_gc_check() {
    let roots = roots();
    if roots.force_collection || roots.heap.due() {
        // SAFETY: the caller established a safe point.
        unsafe { roots.collect() };
    }
}

/// Collect at a component return boundary, with output owners pinned for canonical lifting.
///
/// # Safety
/// All surviving compiled values are pinned or registered roots, and runtime helpers have completed.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_gc_boundary() {
    unsafe { roots().collect() };
}

/// Reclaim an empty instance heap after post-return. A surviving activation, module root or
/// host pin keeps normal volume-based collection in effect instead.
///
/// # Safety
/// The completed task has released its results after lifting/acknowledgement, and all other
/// instance references are represented by the root stack or pins.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_gc_task_end() {
    let roots = roots();
    if roots.stack.is_empty()
        && roots.pins.iter().all(|pin| pin.object().is_none())
        && roots.tasks.is_empty()
        && (roots.force_collection
            || roots.heap.due()
            // SAFETY: registered module cells remain allocated for the instance lifetime.
            || roots.globals.iter().all(|cell| unsafe { (**cell).is_null() }))
    {
        // SAFETY: surviving module cells are included in the collection snapshot.
        unsafe { roots.collect() };
    }
}

/// Register the current task's scheduler roots once, including canonical argument lowering.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_gc_task_enter() {
    let task = crate::region::perry_task_current();
    assert!(!task.is_null(), "collectible task requires an active task");
    let roots = roots();
    if !roots.tasks.contains(&task) {
        roots.tasks.push(task);
    }
}

/// Detach scheduler roots after all host transfers and cancellation acknowledgements finish.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_gc_task_leave() {
    let task = crate::region::perry_task_current();
    #[cfg(any(feature = "collectible", not(target_arch = "wasm32")))]
    unsafe {
        crate::resources::leave(task)
    };
    let roots = roots();
    roots.tasks.retain(|&active| active != task);
    for (token, pin) in (1..).zip(&mut roots.pins) {
        if matches!(*pin, Pin::Held { task: owner, .. } if owner == task) {
            pin.release(token, &mut roots.free_pin);
        }
    }
}

/// Pin an owner independently of the current task's activation stack.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_gc_pin(owner: *mut u8) -> u32 {
    roots().pin(owner, crate::region::perry_task_current())
}

/// Pin an allocation during canonical lowering outside a guest task until its owner releases the pin on lift.
#[cfg(feature = "collectible")]
pub(crate) fn pin_external(owner: *mut u8) -> u32 {
    roots().pin(owner, ptr::null_mut())
}

/// Release a pin after the host acknowledged completion or cancellation.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_gc_unpin(token: u32) {
    roots().unpin(token);
}

/// Register a static module cell once so subsequent stores replace its root in place.
///
/// # Safety
/// `cell` contains an exact pointer at byte 0 and a zero-initialized registration flag at 12.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_gc_global(cell: *mut u8) {
    // SAFETY: the compiler allocates sixteen static bytes for each module cell.
    unsafe {
        let registered = cell
            .add(crate::layout::cell::REGISTERED as usize)
            .cast::<u32>();
        if *registered == 0 {
            roots().globals.push(cell.cast());
            *registered = 1;
        }
    }
}

#[cfg(all(test, feature = "collectible"))]
pub(crate) fn counters() -> crate::collectible::Counters {
    roots().heap.counters()
}

/// Test controls: force collection (1), poison reclamation (2), enable growth metrics (4).
#[unsafe(no_mangle)]
pub extern "C" fn perry_gc_debug(flags: u32) {
    let roots = roots();
    roots.force_collection = flags & 1 != 0;
    if flags & 4 != 0 && roots.growth_metrics.is_none() {
        roots.growth_metrics = Some(Box::default());
    }
    roots.heap.set_poison(flags & 2 != 0);
}

/// Read collector telemetry counters. Indices 0–6 report allocations, collections, live bytes,
/// reserved bytes, transfer-copy bytes, active pins, and roots. Compiled wrappers supply
/// reserved root slots at index 7, indices 8–10 report in-place growths, copy fallbacks, and
/// growth-copy bytes, and index 11 counts live WebAssembly address-lookup tables.
#[unsafe(no_mangle)]
pub extern "C" fn perry_gc_counter(index: u32) -> u64 {
    let roots = roots();
    let counters = roots.heap.counters();
    match index {
        0 => counters.allocations,
        1 => counters.collections,
        2 => counters.live_bytes as u64,
        3 => counters.reserved_bytes as u64,
        4 => roots.transfer_copied_bytes,
        5 => roots.pins.iter().filter_map(Pin::object).count() as u64,
        6 => {
            roots.stack.copy_since(ptr::null_mut(), &mut roots.snapshot);
            let count = roots.snapshot.len() as u64;
            roots.snapshot.clear();
            count
        }
        8 => roots.growth_metrics.as_ref().map_or(0, |m| m.in_place),
        9 => roots.growth_metrics.as_ref().map_or(0, |m| m.fallback),
        10 => roots.growth_metrics.as_ref().map_or(0, |m| m.copied),
        11 => roots.heap.directory_tables() as u64,
        _ => panic!("unknown memory counter"),
    }
}

#[cfg(feature = "collectible")]
pub(crate) fn transfer_copied(bytes: u32) {
    roots().transfer_copied_bytes += u64::from(bytes);
}

/// Copy the root slots reserved since `mark` into collectible owner storage for suspension.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_roots_capture(mark: *mut *mut u8) -> *mut u8 {
    const STRIDE: usize = core::mem::size_of::<*mut u8>();
    static SHAPE: [u32; 3] = [STRIDE as u32, 1, 0];
    let roots = roots();
    roots.stack.copy_since(mark, &mut roots.snapshot);
    let count = roots.snapshot.len();
    // SAFETY: exact pointer slots, no internal collection, and newly allocated storage that
    // holds `count` slots.
    let owner = unsafe {
        let owner = roots
            .heap
            .allocate((count * STRIDE).max(STRIDE), SHAPE.as_ptr());
        ptr::copy_nonoverlapping(roots.snapshot.as_ptr(), owner.cast(), count);
        owner
    };
    roots.snapshot.clear();
    owner
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn growth_preserves_empty_marks_and_the_roots_above_them() {
        let mut stack = RootStack::new();
        let mark = stack.frame(1);
        stack.top = mark;
        let nested = stack.frame(FIRST_CHUNK as u32 + 1);
        let mut value = 0u8;
        let object = &raw mut value;
        unsafe { nested.write(object) };
        let mut roots = Vec::new();
        stack.copy_since(mark, &mut roots);
        assert_eq!(roots.len(), FIRST_CHUNK + 1);
        assert_eq!(roots[0], object);
        stack.top = mark;
        assert_eq!(stack.frame(1), mark);
        assert!(!stack.is_empty());
    }

    #[test]
    fn interior_borrows_prevent_growth_until_release() {
        crate::RuntimeInstance::default().enter(|| {
            // SAFETY: all allocations are opaque, roots stay pinned across collection, and
            // each resize receives its live allocation size and initialized prefix.
            unsafe {
                for offset in [0, 599] {
                    let old = perry_gc_alloc(600, ptr::null());
                    ptr::write_bytes(old, 0x5a, 600);
                    let borrow = perry_gc_pin(old.add(offset));
                    let copy = resize_buffer(old, 600, 800, 600, ptr::null());
                    assert_ne!(copy, old);
                    let copied = perry_gc_pin(copy);
                    roots().collect();
                    assert_eq!(core::slice::from_raw_parts(old, 600), &[0x5a; 600]);
                    assert_eq!(core::slice::from_raw_parts(copy, 600), &[0x5a; 600]);
                    perry_gc_unpin(borrow);
                    perry_gc_unpin(copied);
                    assert_eq!(resize_buffer(copy, 800, 900, 600, ptr::null()), copy);
                    roots().collect();
                }
            }
        });
    }

    #[test]
    fn active_pins_survive_other_tasks_and_completed_pins_stop_rooting() {
        crate::RuntimeInstance::default().enter(|| {
            let mut roots = Roots::new();
            // SAFETY: no object has pointer fields; only registered roots are used after collect.
            unsafe {
                let first = roots.heap.allocate(128, ptr::null());
                let second = roots.heap.allocate(256, ptr::null());
                let pin_first = roots.pin(first, ptr::null_mut());
                let pin_second = roots.pin(second, ptr::null_mut());
                roots.collect();
                assert_eq!(roots.heap.counters().live_bytes, 384);
                roots.unpin(pin_first);
                roots.collect();
                assert_eq!(roots.heap.counters().live_bytes, 256);
                assert!(roots.snapshot.is_empty());
                let next = roots.heap.allocate(128, ptr::null());
                assert_eq!(roots.pin(next, ptr::null_mut()), pin_first);
                roots.unpin(pin_first);
                roots.unpin(pin_second);
                roots.collect();
                assert_eq!(roots.heap.counters().live_bytes, 0);
            }
        });
    }
}
