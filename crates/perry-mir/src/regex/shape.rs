use crate::join::{Monotone, consensus};

#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct RegexShape {
    pub global: Option<bool>,
    pub captures: Option<(u8, bool)>,
}

impl Monotone for RegexShape {
    fn join(self, other: Self) -> Self {
        Self {
            global: consensus(&mut [self.global, other.global].into_iter(), None).unwrap_or(None),
            captures: consensus(&mut [self.captures, other.captures].into_iter(), None)
                .unwrap_or(None),
        }
    }
}
