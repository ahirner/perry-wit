//! Shared JSON grammar: validation, and parsing into traced JSON graphs.
#![no_std]

extern crate alloc;

mod choice;
mod cursor;
mod parse;
mod pool;
mod reader;
mod storage;

const MAX_DEPTH: usize = perry_rt_sys::json::MAX_DEPTH as usize;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Error {
    Syntax(usize),
    UnpairedSurrogate(usize),
    Depth(usize),
    Capacity,
}
