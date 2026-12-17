//! TypeScript parsing, Perry HIR compatibility, specialization and source metadata.
use perry_wit_diagnostics::Result;
use pliron::context::Context;
use std::collections::BTreeMap;

// The verification crate imports these erased macros from vstd.
macro_rules! proof_decl {
    ($($tokens:tt)*) => {};
}
macro_rules! proof {
    ($($tokens:tt)*) => {};
}

mod lower;
pub use lower::{ExportTarget, LoweredProgram, MAIN};
mod completion;
pub(crate) mod engine;
mod hir_compat;
mod modules;
mod narrowing;
pub mod sdk;
mod shapes;
mod source;
pub mod source_files;
pub mod wit;
use perry_mir::Absence;
pub fn lower_sources(
    ctx: &mut Context,
    source: &str,
    identity: &str,
    sources: &BTreeMap<String, String>,
    types: &wit::WorldTypes,
) -> Result<pliron::builtin::ops::ModuleOp> {
    Ok(lower_world(ctx, source, identity, sources, types, None)?.module)
}

pub fn lower_world<'r>(
    ctx: &mut Context,
    source: &str,
    identity: &str,
    sources: &BTreeMap<String, String>,
    types: &wit::WorldTypes,
    world: Option<(&'r wit_parser::Resolve, wit_parser::WorldId)>,
) -> Result<LoweredProgram<'r>> {
    let loaded = modules::load(source, identity, sources, types.foreign())?;
    let (source, exports) = hir_compat::lower(loaded, identity, world)?;
    engine::lower_module(ctx, source, exports, types)
}

pub(crate) fn is_identifier(name: &str) -> bool {
    perry_parser::swc_ecma_ast::Ident::verify_symbol(name).is_ok()
}
