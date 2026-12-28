pub(super) mod sealed {
    use super::*;

    pub(crate) trait MintIdx: Idx {
        fn from_usize(n: usize) -> Self;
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
            pub(crate) struct $name(pub(crate) u32);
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
    Ty,
    TemplateId,
    InstanceId,
    ClassInstId,
    LocId,
    InvocationId,
    NameId,
    PropertiesId,
    CasesId,
    TypeListId,
    LocalIdx,
);
