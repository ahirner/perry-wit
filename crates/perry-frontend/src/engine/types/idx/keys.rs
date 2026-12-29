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
    OriginId,
    InventoryId,
    TransferId,
    SubstitutionId,
    SetImageId,
    ProjectionId,
    EdgeId,
    InvocationId,
    OriginSetId,
    WordId,
    NameId,
    PropertiesId,
    CasesId,
    TypeListId,
    LocalIdx,
    BoxedId,
    DispatcherId,
    TimerId,
    ArmsId,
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
