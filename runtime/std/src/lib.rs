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
