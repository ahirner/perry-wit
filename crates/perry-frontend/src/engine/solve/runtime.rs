use super::*;
impl Runtime {
    fn uses_primitive_conversion(self) -> bool {
        matches!(
            self,
            Self::ToPrimitive
                | Self::Join
                | Self::DefineProperty
                | Self::ReflectDefineProperty
                | Self::DefineProperties
                | Self::ErrorToString
        )
    }

    pub(crate) const fn implementation(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
            JsonHasProperty => Some(Self::HasProperty),
            JsonDescriptor => Some(Self::GetOwnPropertyDescriptor),
            JsonDefineProperty => Some(Self::DefineProperty),
            JsonReflectDefineProperty => Some(Self::ReflectDefineProperty),
            JsonDefineProperties => Some(Self::DefineProperties),
            JsonCreateWith => Some(Self::Create),
            JsonArrayJoin => Some(Self::Join),
            JsonErrorToString => Some(Self::ErrorToString),
            _ => None,
        }
    }

    pub(super) const fn for_intrinsic(op: perry_mir::Intrinsic) -> Option<Self> {
        use perry_mir::Intrinsic::*;
        match op {
            JsonString | JsonDisplay | JsonToNumber | JsonNumberCall => Some(Self::ToPrimitive),
            _ => Self::implementation(op),
        }
    }
}

use super::protocol::{Sites, at};
use crate::engine::types::ExprIdx;
use std::collections::BTreeMap;

#[derive(Default)]
pub(crate) struct GeneratedCalls {
    pub(super) by_body: IdxVec<InstanceId, Sites<InstanceId>>,
    pub(super) iterations: Sites<IteratorTargets>,
    pub(in crate::engine) shared: BTreeMap<Runtime, InstanceId>,
}

impl GeneratedCalls {
    pub(super) fn register_body(&mut self) {
        self.by_body.push(BTreeMap::new());
    }

    pub(crate) fn iteration(
        &self,
        caller: InstanceId,
        site: Option<ExprIdx>,
    ) -> Option<IteratorTargets> {
        at(&self.iterations, site, caller.raw())
    }

    pub(crate) fn target(
        &self,
        caller: Option<InstanceId>,
        site: Option<ExprIdx>,
        function: Runtime,
    ) -> Option<InstanceId> {
        if let Some(&target) = self.shared.get(&function) {
            return Some(target);
        }
        at(&self.by_body[caller?], site, function as u32)
    }
}
