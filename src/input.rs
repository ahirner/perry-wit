//! In-memory TypeScript modules and WIT packages.

use perry_wit_diagnostics::Result;

#[derive(Clone, Debug, Default)]
pub struct Source {
    /// Optional diagnostic name. For a TypeScript entrypoint, this also serves as its logical identity.
    pub name: Option<String>,
    pub contents: Vec<u8>,
}

impl From<&[u8]> for Source {
    fn from(contents: &[u8]) -> Self {
        Self {
            contents: contents.to_vec(),
            name: None,
        }
    }
}

/// A supplied dependency module resolved from in-memory contents by package-relative name.
#[derive(Clone, Debug)]
pub struct Module {
    pub name: String,
    pub contents: Vec<u8>,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub source: Source,
    pub modules: Vec<Module>,
}

#[derive(Clone, Debug)]
pub enum Package {
    Sources(Vec<Source>),
    Encoded(Vec<u8>),
}

impl From<&[u8]> for Package {
    fn from(contents: &[u8]) -> Self {
        Self::Sources(vec![contents.into()])
    }
}

#[derive(Clone, Debug)]
pub struct Wit {
    pub application: Package,
    pub dependencies: Vec<Package>,
}

pub(crate) fn text<'a>(contents: &'a [u8], name: Option<&str>) -> Result<&'a str> {
    std::str::from_utf8(contents).map_err(|error| {
        crate::Diagnostic::new(
            crate::codes::INVALID_UTF8,
            format!("{} is not UTF-8", name.unwrap_or("input")),
        )
        .with_source_notes(&error)
    })
}
