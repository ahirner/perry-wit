//! Load TypeScript and bind entry-module exports to world declarations.
mod binding;
pub use intrinsics::{
    ArrayVisit, GlobalMember, GlobalValue, Method, PromiseOperation, PrototypeCall, may_be_builtin,
    method,
};
mod hir_compat;
mod intrinsics;
mod operation;
pub use operation::{Math, Routine, Stream};
mod modules;
mod names;
pub use intrinsics::{
    GeneratorRequest, Helper, Invocation, VIEWS, array_method, collection_getter, external_helper,
    global_constructor, helper, prototype_call, receiver_routine, view_method,
};
pub use source::constructors::{Constructor, RegExpArguments, binary_data, collection, regexp};
pub mod sdk;
mod source;
mod source_files;
pub mod wit;

pub use binding::Binding;
pub use hir_compat::{
    Access, ExportDeclaration, IteratorAction, IteratorRecords, MemberKey, Reference,
    ResourceClasses, SourceWitness, Target, Witness, Witnesses, adapter_name,
};
pub use source::{
    Bodies, ClassHome, ClassId, LiteralShapes, LocalDeclaration, SourceModule, normalize,
};
pub use source_files::load;

use perry_wit_diagnostics::Result;
use std::collections::BTreeMap;

pub struct Program<'s, 'r> {
    pub source: SourceModule<'s>,
    pub exports: Vec<SourceWitness<'r>>,
}

pub fn prepare<'s, 'r>(
    text: &'s str,
    file: &str,
    sources: &'s BTreeMap<String, String>,
    types: &wit::WorldTypes,
    world: Option<(&'r wit_parser::Resolve, wit_parser::WorldId)>,
) -> Result<Program<'s, 'r>> {
    let loaded = modules::load(text, file, sources, types.foreign())?;
    let (mut source, exports) = hir_compat::lower(loaded, file, world)?;
    source.resolve_integers(types);
    Ok(Program { source, exports })
}

fn is_identifier(name: &str) -> bool {
    perry_parser::swc_ecma_ast::Ident::verify_symbol(name).is_ok()
}
