pub(super) mod sealed {
    pub(crate) trait MintIdx: super::Idx {
        fn from_usize(n: usize) -> Self;
    }
    pub(crate) trait MintSpan: Copy + Eq {
        fn from_range(start: usize, len: usize) -> Self;
        fn range(self) -> std::ops::Range<usize>;
    }
}

pub(crate) trait Idx: Copy + Eq {
    fn index(self) -> usize;
}

macro_rules! id_type {
    ($($name:ident),* $(,)?) => {
        $(
            // Byte alignment lets a tagged ID carry its discriminant without padding.
            #[repr(Rust, packed)]
            #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub(crate) struct $name(pub(super) u32);
            impl Idx for $name {
                fn index(self) -> usize { self.0 as usize }
            }
            impl sealed::MintIdx for $name {
                fn from_usize(n: usize) -> Self {
                    assert!(n<=u32::MAX as usize, "index table overflow");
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
    OriginId,
    InventoryId,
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
