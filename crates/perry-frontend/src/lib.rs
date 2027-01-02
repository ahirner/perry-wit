//! Specialization and MIR lowering of bound Perry HIR.
use perry_wit_diagnostics::Result;
use pliron::context::Context;
use std::collections::BTreeMap;

mod index;
mod lower;
pub use lower::{Argument, Closure, Declaration, ExportTarget, LoweredProgram, MAIN};
mod completion;
pub(crate) mod engine;
use perry_input::{hir_compat, source, wit};
mod narrowing;
mod shapes;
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
    let perry_input::Program {
        mut source,
        exports,
    } = perry_input::prepare(source, identity, sources, types, world)?;
    let plan = engine::specialize(ctx, &mut source, exports, types)?;
    lower::program::build_module(ctx, plan)
}
