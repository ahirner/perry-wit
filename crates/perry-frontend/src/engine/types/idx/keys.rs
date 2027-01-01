use super::{CaptureOwner, FuncIdentity};
use crate::Absence;
use perry_mir::join::Monotone;

use crate::index::sealed;
pub(crate) use crate::index::{ClassInstId, Idx};
pub(crate) fn known<'a, I: Idx + 'a, T: Eq + Copy, F: FnMut(&'a I) -> Option<T>>(
    answers: &mut core::iter::Map<core::slice::Iter<'a, I>, F>,
) -> Option<T> {
    perry_mir::join::consensus(answers, Some(None)).unwrap_or(None)
}

crate::index::id_type!(
    ExprIdx,
    DeclaredId,
    Ty,
    TemplateId,
    InstanceId,
    LocId,
    ObjectId,
    NameId,
    PropertiesId,
    CasesId,
    TypeListId,
    LocalIdx,
    BoxedId,
    DispatcherId,
    TimerId,
    ArmsId,
    PatternScope,
);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ObjectProp {
    pub(crate) name: NameId,
    pub(crate) ty: Ty,
    pub(crate) optional: bool,
    pub(crate) readonly: bool,
}

impl TemplateId {
    pub(crate) const INIT: Self = Self(0);
    #[cfg(test)]
    pub(crate) fn test_id(n: u32) -> Self {
        Self(n)
    }

    pub(crate) fn uncaptured(self) -> FuncIdentity {
        FuncIdentity {
            template: self,
            capture_owner: CaptureOwner::None,
        }
    }
}

impl Ty {
    pub(crate) fn primitive(ty: &perry_hir::types::Type) -> Option<Self> {
        use perry_hir::types::Type;
        Some(match ty {
            Type::Never => Self::NEVER,
            Type::Void => Self::VOID,
            Type::Null => Self::NULL,
            Type::Boolean => Self::BOOLEAN,
            Type::Number => Self::NUMBER,
            Type::Int32 => Self::INT32,
            Type::BigInt => Self::BIGINT,
            Type::String => Self::STRING,
            Type::Symbol => Self::SYMBOL,
            _ => return None,
        })
    }

    pub(crate) fn excluding(
        excluded: Absence,
        removed: &mut Option<Absence>,
    ) -> impl FnMut(&Ty) -> bool {
        move |member| match member.absence_in(excluded) {
            Some(state) => {
                removed.advance(Some(state));
                false
            }
            _ => true,
        }
    }
}
