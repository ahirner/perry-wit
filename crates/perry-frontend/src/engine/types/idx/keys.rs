#[cfg(not(verus_keep_ghost))]
use core::marker::Copy as IdModel;
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait IdModel:Copy {
        spec fn ordinal_index(self)->usize;
    }
}

pub(super) mod sealed {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;
    pub(crate) trait MintIdx: super::Idx {
        #[cfg_attr(verus_keep_ghost,verus_spec(out=>
            requires n<=u32::MAX,ensures out.ordinal_index()==n,
        ))]
        fn from_usize(n: usize) -> Self;
    }
    pub(crate) trait MintSpan: Copy + Eq {
        fn from_range(start: usize, len: usize) -> Self;
        fn range(self) -> std::ops::Range<usize>;
    }
}

pub(crate) trait Idx: IdModel + Eq {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.ordinal_index()))]
    fn index(self) -> usize;
}

macro_rules! order_by {
    ($name:ident,$item:ident=>$rank:expr) => {
        #[cfg(verus_keep_ghost)]
        structural_order!($name,$item=>$rank);
        impl Ord for $name {
            #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==vstd::std_specs::cmp::OrdSpec::cmp_spec(self,other)))]
            fn cmp(&self,other:&Self)->std::cmp::Ordering {
                let left={let $item=*self;$rank};
                let right={let $item=*other;$rank};
                left.cmp(&right)
            }
        }
        impl PartialOrd for $name {
            #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==vstd::std_specs::cmp::PartialOrdSpec::partial_cmp_spec(self,other)))]
            fn partial_cmp(&self,other:&Self)->Option<std::cmp::Ordering> { Some(self.cmp(other)) }
        }
    };
}
pub(crate) use order_by;

macro_rules! id_type {
    ($($name:ident),* $(,)?) => {
        $(
            #[cfg(verus_keep_ghost)]
            structural_equality!($name);
            #[cfg_attr(verus_keep_ghost, derive(Structural))]
            // Byte alignment lets a tagged ID carry its discriminant without padding.
            #[repr(Rust, packed)]
            #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
            pub(crate) struct $name(pub(super) u32);
            order_by!($name,id=>id.0);
            impl Idx for $name {
                #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.0))]
                fn index(self) -> usize { self.0 as usize }
            }
            #[cfg(verus_keep_ghost)]
            verus! {
                impl IdModel for $name {
                    open spec fn ordinal_index(self)->usize { self.0 as usize }
                }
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

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ObjectProp {
    pub(crate) name: NameId,
    pub(crate) ty: Ty,
    pub(crate) optional: bool,
    pub(crate) readonly: bool,
}

impl crate::engine::sorted::Rank for Ty {
    fn rank(self) -> u64 {
        self.0 as u64
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ClassId(pub(crate) u32);
