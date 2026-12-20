use crate::join::{Monotone, consensus};

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct RegexShape {
    pub global: Option<bool>,
    pub captures: Option<(u8, bool)>,
}

impl Monotone for RegexShape {
    fn join(self, other: Self) -> Self {
        Self {
            global: consensus([self.global, other.global].into_iter()).unwrap_or(None),
            captures: consensus([self.captures, other.captures].into_iter()).unwrap_or(None),
        }
    }
}
