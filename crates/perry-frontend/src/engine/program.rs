//! Instantiated functions and classes passed to MIR lowering.
use perry_hir::{
    ir::{Class, Stmt},
    types::FuncId,
};
use perry_wit_diagnostics::Result;
pub(crate) struct InstanceFunction<'s> {
    pub(crate) template: crate::engine::types::TemplateId,
    pub(crate) id: FuncId,
    pub(crate) name: std::borrow::Cow<'s, str>,
    pub(crate) inline: bool,
    pub(crate) environment: Option<crate::engine::types::FuncIdentity>,
    pub(crate) receiver: Option<crate::engine::types::Ty>,
    pub(crate) result: crate::engine::InstanceResult,
    pub(crate) builtin_arm: Option<crate::engine::types::InstanceId>,
}

pub(crate) struct InstanceClass<'s> {
    pub(crate) instance: Option<crate::engine::types::Ty>,
    pub(crate) declaration: &'s Class,
    pub(crate) name: String,
    pub(crate) fields: Vec<(&'s perry_hir::ir::ClassField, crate::engine::types::Ty)>,
    pub(crate) mode: crate::engine::decisions::ClassMode,
    pub(crate) per_evaluation: bool,
    /// A presence-only read installs the member without constructing its function.
    pub(crate) members: Vec<(
        perry_input::source::NamedMember<'s>,
        Option<crate::engine::types::BoxedId>,
    )>,
    pub(crate) initializer: Option<FuncId>,
    pub(crate) parent: Option<crate::engine::types::ClassInstId>,
    pub(crate) constructor: Option<InstanceFunction<'s>>,
    pub(crate) direct_constructor: bool,
}

impl InstanceClass<'_> {
    pub(crate) fn runtime_parent(&self) -> bool {
        perry_input::source::has_parent(self.declaration)
    }
    pub(crate) fn factory(&self) -> Result<FuncId> {
        self.constructor.as_ref().map(|f| f.id).ok_or_else(|| {
            perry_wit_diagnostics::internal!("missing constructor for {}", self.name)
        })
    }
}

pub(crate) struct InstanceBodies<'s> {
    pub(crate) native: Vec<(FuncId, crate::engine::NativeFunction)>,
    pub(crate) init: &'s [Stmt],
    pub(crate) functions: indexmap::IndexMap<FuncId, InstanceFunction<'s>>,
    pub(crate) classes:
        crate::engine::types::IdxVec<crate::engine::types::ClassInstId, InstanceClass<'s>>,
}
