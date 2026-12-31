//! Solver output consumed by instance planning.
use super::super::BitSet;
use super::super::decisions::*;
use super::super::types::{ClassInstId, IdxVec, InstanceId, LocId, TemplateId, Ty};
use crate::hir_compat;

pub(crate) use super::super::types::Receiver;

pub(crate) enum ExportRoot {
    Source(InstanceId),
    Wit {
        target: hir_compat::Target<InstanceId>,
        params: super::super::types::TypeListId,
        result: Ty,
    },
}

pub(in crate::engine) struct Inference<'r> {
    pub(in crate::engine) function_ids: super::super::function_ids::FunctionIds,
    pub(in crate::engine) exports: hir_compat::Witnesses<'r, ExportRoot>,
    pub(in crate::engine) solved: Solved,
}

pub(in crate::engine) struct Solved {
    pub(crate) exception_displays: super::ExceptionDisplays,
    pub(crate) resources: crate::hir_compat::ResourceClasses<ClassInstId>,
    pub(crate) init_inst: InstanceId,
    pub(crate) instances: IdxVec<InstanceId, Instance>,
    pub(crate) class_insts: IdxVec<ClassInstId, ClassInst>,
    pub(crate) locations: IdxVec<LocId, Ty>,
    pub(in crate::engine) dispatch_arms: DispatchArms,
    pub(crate) boxed: IdxVec<super::BoxedId, DispatchArm>,
    pub(in crate::engine) template_uses: IdxVec<TemplateId, super::TemplateUse>,
    pub(in crate::engine) helpers: Helpers,
    pub(in crate::engine) collapsed_locals: IdxVec<super::LocalIdx, Option<LocId>>,
    pub(in crate::engine) inst_sites: IdxVec<InstanceId, InstanceSites>,
    pub(crate) live_instances: BitSet,
    pub(in crate::engine) live_helpers: std::collections::BTreeSet<HelperId>,
    pub(crate) escaping_env_templates: BitSet,
    pub(crate) flags: super::ProgramFlags,
    pub(in crate::engine) declared: rustc_hash::FxHashMap<LocId, Ty>,
    pub(in crate::engine) present_receivers: BitSet,
    pub(in crate::engine) builtins: Vec<super::super::InstalledBuiltin>,
    /// Per instance, the [super::Runtime] functions its code calls, a bit each.
    pub(crate) generated_calls: super::GeneratedCalls,
}
