#[cfg(not(verus_keep_ghost))]
use core::marker::{Copy as IdModel, Copy as Structural};
pub(super) mod sealed {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;
    pub(crate) trait MintIdx: super::Idx {
        #[cfg_attr(verus_keep_ghost, verus_spec(out => requires n <= u32::MAX, ensures out.ordinal_index() == n))]
        fn from_usize(n: usize) -> Self;
    }
    pub(crate) trait MintSpan: Copy + Eq {
        fn from_range(start: usize, len: usize) -> Self;
        fn range(self) -> std::ops::Range<usize>;
    }
}

pub(crate) trait Idx: IdModel + Eq {
    #[cfg(verus_keep_ghost)]
    verus! { open spec fn ordinal(self) -> usize { self.ordinal_index() } }

    #[cfg_attr(verus_keep_ghost, verifier::when_used_as_spec(ordinal))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.ordinal_index()))]
    fn index(self) -> usize;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let a = *old(answers);
        let s = a.remaining();
        let used = s.len() - (*final(answers)).remaining().len();
        &&& out == if s.len() > 0 && s.all(|x| x == s[0]) { s[0] } else { None }
        &&& crate::work() ==> {
            &&& forall |i: int| 0 <= i < used ==> a.produces()[i]
            &&& used > 1 ==> s[0].is_some() && forall |i: int| 0 <= i < used - 2 ==> s.drop_first()[i] == s[0]
            &&& used == s.len() || (used > 0 && (s[0].is_none() || s[used - 1] != s[0]))
        }
    }),
))]
pub(crate) fn known<'a, I: Idx + 'a, T: Eq + Structural, F: FnMut(&'a I) -> Option<T>>(
    answers: &mut core::iter::Map<core::slice::Iter<'a, I>, F>,
) -> Option<T> {
    let first = answers.next()?;
    let same = first.is_some()
        && answers.all(
            #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (next == first)))]
            |next: Option<T>| -> bool { next == first },
        );
    if same { first } else { None }
}

macro_rules! id_type {
    ($($name:ident),* $(,)?) => {
        $(
            #[cfg(verus_keep_ghost)]
            model_id!($name);
            #[cfg_attr(verus_keep_ghost, derive(Structural))]
            // Byte alignment lets a tagged ID carry its discriminant without padding.
            #[repr(Rust, packed)]
            #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
            pub(crate) struct $name(pub(super) u32);
            impl Ord for $name {
                #[cfg_attr(verus_keep_ghost, verus_spec(returns self.cmp_spec(other)))]
                fn cmp(&self, other: &Self) -> std::cmp::Ordering {
                    self.index().cmp(&other.index())
                }
            }

            impl PartialOrd for $name {
                #[cfg_attr(verus_keep_ghost, verus_spec(returns self.partial_cmp_spec(other)))]
                fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
                    Some(self.cmp(other))
                }
            }

            impl Idx for $name {
                fn index(self) -> usize { self.0 as usize }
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
