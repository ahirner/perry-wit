use super::{CaptureOwner, FuncIdentity};
use crate::Absence;
use perry_mir::join::Monotone;

pub(super) mod sealed {
    use super::*;

    pub(crate) trait MintIdx: Idx {
        fn from_usize(n: usize) -> Self;
    }
    pub(crate) trait MintSpan: Copy + Eq {
        fn from_range(start: usize, len: usize) -> Self;
        fn range(self) -> std::ops::Range<usize>;
    }
}

pub(crate) trait Idx: Copy + Eq {
    fn index(self) -> usize {
        self.raw() as usize
    }

    fn raw(self) -> u32;
}

pub(crate) fn known<'a, I: Idx + 'a, T: Eq + Copy, F: FnMut(&'a I) -> Option<T>>(
    answers: &mut core::iter::Map<core::slice::Iter<'a, I>, F>,
) -> Option<T> {
    perry_mir::join::consensus(answers, Some(None)).unwrap_or(None)
}

macro_rules! id_type {
    ($($name:ident),* $(,)?) => {
        $(
            // Byte alignment lets a tagged ID carry its discriminant without padding.
            #[repr(Rust, packed)]
            #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
            pub(crate) struct $name(pub(super) u32);
            impl Idx for $name {
                fn raw(self) -> u32 { self.0 }
            }
            impl sealed::MintIdx for $name {
                fn from_usize(n: usize) -> Self {
                    assert!(n <= u32::MAX as usize, "index table overflow");
                    Self(n as u32)
                }
            }
        )*
    };
}

id_type!(
    ExprIdx,
    DeclaredId,
    Ty,
    TemplateId,
    InstanceId,
    ClassInstId,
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ClassId(pub(crate) u32);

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

impl ClassId {
    pub(crate) fn of(class: &perry_hir::ir::Class) -> Option<Self> {
        (!crate::hir_compat::is_object_literal(&class.name)).then_some(Self(class.id))
    }
}
