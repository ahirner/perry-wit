//! Growable, non-moving chunked scalar/value stack for the register-bytecode VM.
//!
//! Each chunk owns a `Box<[u64]>` with one extra sentinel word at the end so every frame mark
//! belongs to at most one chunk. Chunks never move once allocated, and released frames simply
//! reset `top` so subsequent calls reuse already-allocated chunks in LIFO order.
use crate::instance::instance_state;
use alloc::{boxed::Box, vec::Vec};
use core::{cell::Cell, ptr};

/// Words (8 bytes each) in the first chunk (4 KiB). Later chunks double up to 1 MiB.
const FIRST_CHUNK: usize = 512;

struct Chunk {
    slots: Box<[Cell<u64>]>,
}

impl Chunk {
    fn new(index: usize, words: usize) -> Self {
        let size = words.max(FIRST_CHUNK << index.min(8));
        Self {
            slots: alloc::vec![Cell::new(0u64); size.saturating_add(1)].into_boxed_slice(),
        }
    }

    fn start(&self) -> *mut u64 {
        self.slots[0].as_ptr()
    }

    fn limit(&self) -> *mut u64 {
        self.start().wrapping_add(self.slots.len() - 1)
    }

    fn holds(&self, address: *mut u64) -> bool {
        self.start() <= address && address <= self.limit()
    }
}

pub(crate) struct VmStack {
    top: *mut u64,
    chunks: Vec<Chunk>,
}

impl VmStack {
    pub(crate) const fn new() -> Self {
        Self {
            top: ptr::null_mut(),
            chunks: Vec::new(),
        }
    }

    fn frame(&mut self, words: u32) -> *mut u64 {
        let words = words as usize;
        if words == 0 {
            return ptr::null_mut();
        }
        let top = self.top;
        let holding = self
            .chunks
            .iter()
            .enumerate()
            .find(|(_, chunk)| chunk.holds(top));
        if let Some((_, chunk)) = holding
            && words <= (chunk.limit() as usize - top as usize) / core::mem::size_of::<u64>()
        {
            self.top = top.wrapping_add(words);
            return top;
        }
        let next = holding.map_or(0, |(index, _)| index + 1);
        if next == self.chunks.len() {
            self.chunks.push(Chunk::new(next, words));
        } else if self.chunks[next].slots.len() <= words {
            self.chunks[next] = Chunk::new(next, words);
        }
        let base = self.chunks[next].start();
        self.top = base.wrapping_add(words);
        base
    }

    fn reset(&mut self, mark: *mut u64) {
        if !mark.is_null() {
            self.top = mark;
        }
    }
}

instance_state!(
    VM_STACK,
    vm_stack_state,
    vm_stack,
    Option<Box<VmStack>>,
    None
);

#[allow(clippy::mut_from_ref)]
fn vm_stack() -> &'static mut VmStack {
    // SAFETY: called synchronously on the component instance's only guest thread.
    unsafe { (*vm_stack_state()).get_or_insert_with(initialize_vm_stack) }
}

#[cold]
fn initialize_vm_stack() -> Box<VmStack> {
    Box::new(VmStack::new())
}

/// Reserve `words` 8-byte slots on the VM scratch stack and return their base address (also the
/// mark passed to [perry_vm_reset]).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_vm_frame(words: u32) -> *mut u64 {
    if words == 0 {
        return ptr::null_mut();
    }
    vm_stack().frame(words)
}

/// Release the VM scratch frame reserved at `mark`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_vm_reset(mark: *mut u64) {
    if !mark.is_null() {
        vm_stack().reset(mark);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grows_across_chunks_without_moving_and_reuses_on_reset() {
        crate::RuntimeInstance::default().enter(|| {
            assert!(perry_vm_frame(0).is_null());
            perry_vm_reset(ptr::null_mut());

            let mut frames: Vec<(*mut u64, u64)> = Vec::new();
            for depth in 0..2_000u64 {
                let ptr = perry_vm_frame(8);
                assert!(!ptr.is_null());
                unsafe { ptr.write(depth) };
                frames.push((ptr, depth));
            }
            for &(ptr, depth) in frames.iter().rev() {
                assert_eq!(unsafe { ptr.read() }, depth);
                perry_vm_reset(ptr);
            }
            // Re-entering after unwinding reuses chunk 0 at the original base address.
            let reused = perry_vm_frame(8);
            assert_eq!(reused, frames[0].0);
            perry_vm_reset(reused);
        });
    }
}
