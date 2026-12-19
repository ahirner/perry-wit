use crate::join::Monotone;

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct RegexShape {
    pub global: Option<bool>,
    pub captures: Option<(u8, bool)>,
}

impl Monotone for RegexShape {
    fn join(self, other: Self) -> Self {
        Self {
            global: if self.global == other.global {
                self.global
            } else {
                None
            },
            captures: if self.captures == other.captures {
                self.captures
            } else {
                None
            },
        }
    }
}
