//! Both literal and runtime patterns use the same syntax, limits and bytecode.
#![no_std]

extern crate alloc;

use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use regex_syntax::hir::Hir;

#[derive(Debug)]
pub enum Error {
    Unsupported(String),
    Build(String),
}

impl Error {
    fn build(error: impl core::fmt::Display) -> Self {
        Self::Build(error.to_string())
    }
}

type Result<T> = core::result::Result<T, Error>;

macro_rules! require {
    ($condition:expr, $($message:tt)*) => {
        if !$condition { return Err(Error::Unsupported(format!($($message)*))); }
    };
}

mod flags;
#[cfg(all(feature = "guest", target_arch = "wasm32"))]
mod guest;
mod syntax;
mod tables;

pub use syntax::parse;
pub use tables::compile;

pub struct ParsedRegex {
    options: flags::Flags,
    hir: Hir,
    ranges: Ranges,
    pub captures: Captures,
}

enum Ranges {
    Whole,
    Program,
}

#[derive(Default)]
pub struct Captures {
    pub count: u8,
    pub names: Vec<(usize, String)>,
}

impl ParsedRegex {
    pub fn global(&self) -> bool {
        self.options.global
    }

    pub fn flags(&self) -> String {
        self.options
            .ordered()
            .into_iter()
            .filter_map(|(c, enabled)| enabled.then_some(char::from(c)))
            .collect()
    }
}

pub fn source(pattern: &str) -> String {
    if pattern.is_empty() {
        return "(?:)".into();
    }
    let mut escaped = false;
    let mut in_class = false;
    let mut source = String::new();
    for ch in pattern.chars() {
        match ch {
            '/' if !escaped && !in_class => source.push_str(r"\/"),
            '\n' => source.push_str(if escaped { "n" } else { r"\n" }),
            '\r' => source.push_str(if escaped { "r" } else { r"\r" }),
            '\u{2028}' => source.push_str(if escaped { "u2028" } else { r"\u2028" }),
            '\u{2029}' => source.push_str(if escaped { "u2029" } else { r"\u2029" }),
            _ => source.push(ch),
        }
        if !escaped && matches!(ch, '[' | ']') {
            in_class = ch == '[';
        }
        escaped = ch == '\\' && !escaped;
    }
    source
}
