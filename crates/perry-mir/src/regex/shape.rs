use crate::join::Monotone;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
