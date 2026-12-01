//! Shared JSON grammar: validation, and parsing into traced JSON graphs.
#![no_std]

mod cursor;
#[cfg(target_arch = "wasm32")]
mod guest;
mod parse;
mod pool;
mod reader;
mod storage;

const NODE_BYTES: usize = 32;
const MAX_DEPTH: usize = 128;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Error {
    Syntax(usize),
    UnpairedSurrogate(usize),
    Depth(usize),
    Capacity,
}
