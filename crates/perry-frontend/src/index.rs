//! Dense identity shared by declarations and specialized bodies.
pub(crate) mod sealed {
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

pub(crate) use id_type;

id_type!(ClassInstId);
