//! Parse source files and bind the resulting HIR to WIT declarations.
pub mod binding;
pub mod builtin;
mod embedded;
pub mod expressions;
pub mod hir_compat;
pub mod imports;
mod modules;
pub mod names;
pub mod sdk;
pub mod services;
pub mod source;
pub mod source_files;
pub mod wit;

use perry_wit_diagnostics::Result;
use std::collections::BTreeMap;

pub struct Program<'s, 'r> {
    pub source: source::SourceModule<'s>,
    pub exports: Vec<hir_compat::SourceWitness<'r>>,
}

pub fn prepare<'s, 'r>(
    source: &'s str,
    identity: &str,
    sources: &'s BTreeMap<String, String>,
    types: &wit::WorldTypes,
    world: Option<(&'r wit_parser::Resolve, wit_parser::WorldId)>,
) -> Result<Program<'s, 'r>> {
    let loaded = modules::load(source, identity, sources, types.foreign())?;
    let (source, exports) = hir_compat::lower(loaded, identity, world)?;
    Ok(Program { source, exports })
}

pub(crate) fn is_identifier(name: &str) -> bool {
    perry_parser::swc_ecma_ast::Ident::verify_symbol(name).is_ok()
}
