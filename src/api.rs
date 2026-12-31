//! Content-based compiler API over caller-supplied sources and modules.
//!
//! [`compile`] validates a WIT world and returns its core module plus an optional
//! [`crate::ComponentOutput`] containing both component forms. [`Options::core_only`]
//! returns only the world-bound core module. [`compile_core`] exports raw TypeScript
//! functions with core signatures.
//!
//! ```
//! # fn main() -> Result<(), perry_wit::CompileError> {
//! use perry_wit::api::{compile_core, Program};
//! let program = Program {
//!     source: b"export function twice(n: number): number { return n * 2; }".as_slice().into(),
//!     ..Default::default()
//! };
//! let core = compile_core(&program)?;
//! # assert!(!core.is_empty());
//! # Ok(())
//! # }
//! ```

use perry_codegen::Exports;
use perry_wit_diagnostics::{Result, ensure_diag};
use std::collections::BTreeMap;

use crate::input::text;
pub use crate::input::{Module, Package, Program, Source, Wit};

#[derive(Clone, Debug, Default)]
pub struct Options {
    pub world: Option<String>,
    /// Emit the linked core Wasm module directly while preserving the selected WIT world's ABI.
    pub core_only: bool,
}

pub use perry_frontend::sdk::Declaration as Artifact;

fn module_name(name: &str) -> Result<&str> {
    ensure_diag!(
        !name.is_empty()
            && !name.contains(['\\', '\0', ':'])
            && name
                .split('/')
                .all(|part| !part.is_empty() && part != "." && part != ".."),
        crate::codes::INVALID_INPUT,
        "module identity must be package-relative: {name:?}"
    );
    Ok(name)
}

fn program(input: &Program) -> Result<(&str, &str, BTreeMap<String, String>)> {
    let identity = module_name(input.source.name.as_deref().unwrap_or("input.ts"))?;
    let mut modules = BTreeMap::new();
    for source in &input.modules {
        let name = module_name(&source.name)?;
        ensure_diag!(
            name != identity && !modules.contains_key(name),
            crate::codes::INVALID_INPUT,
            "duplicate module identity: {name}"
        );
        modules.insert(
            name.to_owned(),
            text(&source.contents, Some(name))?.to_owned(),
        );
    }
    Ok((
        text(&input.source.contents, Some(identity))?,
        identity,
        modules,
    ))
}

/// Compile in-memory TypeScript source modules and WIT package definitions into a
/// validated WASI 0.3 WebAssembly component.
///
/// ```
/// # fn main() -> Result<(), perry_wit::CompileError> {
/// use perry_wit::api::{self, Options, Program, Wit};
///
/// let program = Program {
///     source: br#"
///         export function authorize(token: string): boolean {
///             return token.startsWith("Bearer ") && token.length > 16;
///         }
///     "#
///     .as_slice()
///     .into(),
///     modules: vec![],
/// };
///
/// let wit = Wit {
///     application: br#"
///         package example:auth@0.1.0;
///         world filter {
///             export authorize: func(token: string) -> bool;
///         }
///     "#
///     .as_slice()
///     .into(),
///     dependencies: vec![],
/// };
///
/// let compiled = api::compile(&program, &wit, &Options::default())?;
/// assert!(!compiled.core.is_empty());
/// assert!(compiled.component.is_some_and(|component| !component.bytes.is_empty()));
/// # Ok(())
/// # }
/// ```
pub fn compile(
    input: &Program,
    wit: &Wit,
    options: &Options,
) -> Result<crate::Compiled, crate::CompileError> {
    let (source, identity, modules) = program(input)?;
    let (resolve, package) = crate::component::wit::resolve_contents(wit)?;
    let world = crate::component::wit::select_world(&resolve, package, options.world.as_deref())?;
    crate::compiler::compile_sources(
        source,
        identity,
        modules,
        &resolve,
        world,
        crate::compiler::WorldOptions {
            componentize: !options.core_only,
            ..Default::default()
        },
    )
    .map_err(Into::into)
}

/// Compile raw TypeScript exports with core signatures from supplied in-memory sources.
pub fn compile_core(input: &Program) -> Result<Vec<u8>, crate::CompileError> {
    let (source, identity, modules) = program(input)?;
    crate::compiler::compile_core_sources(source, identity, &modules, &Exports::Raw)
        .map_err(Into::into)
}

/// Generate declaration contents for the selected world.
pub fn generate_sdk(wit: &Wit, world: Option<&str>) -> Result<Vec<Artifact>, crate::CompileError> {
    let (resolve, package) = crate::component::wit::resolve_contents(wit)?;
    let world = crate::component::wit::select_world(&resolve, package, world)?;
    perry_frontend::sdk::declarations(&resolve, world).map_err(Into::into)
}
