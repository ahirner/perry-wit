use super::Ty;

impl Ty {
    /// An empty slot has no evidence against any contextual type.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self == Ty::BOTTOM ==> out, self == Ty::NEVER ==> out, out ==> self == Ty::BOTTOM || self == Ty::NEVER))]
    pub(super) fn is_empty(self) -> bool {
        matches!(self, Self::BOTTOM | Self::NEVER)
    }
}
