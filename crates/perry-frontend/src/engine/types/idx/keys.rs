#[cfg(not(verus_keep_ghost))]
use core::marker::Copy as Structural;
pub(super) mod sealed {
    use super::*;

    pub(crate) trait MintIdx: Idx {
        #[cfg_attr(verus_keep_ghost, verus_spec(out => requires n <= u32::MAX, ensures out.ordinal() == n))]
        fn from_usize(n: usize) -> Self;
    }
    pub(crate) trait MintSpan: Copy + Eq {
        fn from_range(start: usize, len: usize) -> Self;
        fn range(self) -> std::ops::Range<usize>;
    }
}

pub(crate) trait Idx: Copy + Eq {
    #[cfg(verus_keep_ghost)]
    #[verus_spec]
    #[verifier::spec]
    fn ordinal(self) -> usize;

    #[cfg_attr(verus_keep_ghost, verifier::when_used_as_spec(ordinal), verus_spec(returns self.ordinal()))]
    fn index(self) -> usize {
        self.raw() as usize
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out as usize == self.ordinal()))]
    fn raw(self) -> u32;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures crate::order::agreement(*old(answers), *final(answers), Some(None), if out.is_some() { Some(out) } else { None })))]
pub(crate) fn known<'a, I: Idx + 'a, T: Eq + Structural, F: FnMut(&'a I) -> Option<T>>(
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
            #[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
            pub(crate) struct $name(pub(super) u32);
            impl Idx for $name {
                #[cfg(verus_keep_ghost)]
                verus_trait_impl! { open spec fn ordinal(self) -> usize { self.0 as usize } }
                fn raw(self) -> u32 { proof! { let _ = <$name as Idx>::ordinal(self); } self.0 }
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
