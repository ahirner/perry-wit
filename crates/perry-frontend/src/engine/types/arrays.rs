use super::Ty;

impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns admits(declared, self)))]
    pub(in crate::engine) fn widens_array(self, declared: bool) -> bool {
        self != Self::DYNAMIC || !declared
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures keyed(stored, declared, out)))]
    pub(in crate::engine) fn array_input(self, stored: Ty, declared: bool, callable: bool) -> Ty {
        if callable || stored == Self::DYNAMIC || !self.widens_array(declared) {
            stored
        } else {
            self
        }
    }

    /// The type of an element that a replaced iterator yields for an array of `self`.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures keyed(self, declared, out)))]
    pub(in crate::engine) fn yielded(self, declared: bool, reference: bool) -> Ty {
        if declared && !reference {
            self
        } else {
            Self::DYNAMIC
        }
    }
}
