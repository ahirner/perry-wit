//! Built-ins of compiled programs beyond the core runtime: dynamic values and their property
//! reflection (`JSON`), exceptions, BigInt, number formatting, weak collections and randomness.
//!
//! Compiled as a position-independent standard library over imported linear memory: the linker
//! includes reachable `std_*` exports on demand and resolves core runtime calls through
//! `__perry_helper` imports ([perry_rt_sys]).
#![no_std]

#[cfg(not(target_arch = "wasm32"))]
extern crate std;

use perry_bytes as bytes;
#[cfg(target_arch = "wasm32")]
mod date;
mod exception;
mod integers;
mod json;
mod math;
mod number;
mod random;
mod weak;

use perry_rt_sys as runtime;

#[cfg(all(target_arch = "wasm32", feature = "bigint"))]
mod scratch {
    use core::alloc::{GlobalAlloc, Layout};

    #[link(wasm_import_module = "__perry_helper")]
    unsafe extern "C" {
        fn perry_scratch_alloc(size: usize, align: usize) -> *mut u8;
        fn perry_scratch_free(ptr: *mut u8, size: usize, align: usize);
    }

    struct Scratch;
    #[global_allocator]
    static SCRATCH: Scratch = Scratch;

    // Temporary library allocations share the core heap and never escape a guest call.
    unsafe impl GlobalAlloc for Scratch {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            unsafe { perry_scratch_alloc(layout.size(), layout.align()) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { perry_scratch_free(ptr, layout.size(), layout.align()) }
        }
    }
}
