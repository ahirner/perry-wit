//! Infer storage and call effects from resolved inputs and emit typed MIR.
use perry_wit_diagnostics::Result;
use pliron::context::Context;
use std::collections::BTreeMap;

macro_rules! proof_decl {
    ($($ghost:tt)*) => {};
}

mod engine;
use perry_input::wit;
type TypeName = pliron::uniqued_any::Uniqued<String>;
#[cfg(test)]
mod tests;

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
    let input = perry_input::prepare(source, identity, sources, types, world)?;
    engine::solve::analyze(ctx, input.source, input.exports, types)
}

use pliron::builtin::ops::{FuncOp, ModuleOp};
/// The function `wasi:cli/run` binds to: the top-level statements of a module without exported
/// functions, otherwise an entry point awaiting module initialization.
pub const MAIN: &str = "perry_main";

pub enum ExportTarget<'r> {
    Destructor(FuncOp, String),
    Function(
        FuncOp,
        Option<perry_contract::WorldFunction<'r>>,
        Vec<Option<perry_wit_diagnostics::SourceSpan>>,
        Option<String>,
    ),
    Command(FuncOp, perry_contract::WorldFunction<'r>),
}

pub struct LoweredProgram<'r> {
    pub module: ModuleOp,
    pub exports: Vec<ExportTarget<'r>>,
}
