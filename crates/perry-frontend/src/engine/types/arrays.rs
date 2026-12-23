use super::Ty;

impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns admits(declared, self)))]
    pub(in crate::engine) fn widens_array(self, declared: bool) -> bool {
        self != Self::DYNAMIC || !declared
    }

    /// The element that an instance key gives an array, and whether the key marks it as declared.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures keyed(stored, declared, out.0), out.1 == declared))]
    pub(in crate::engine) fn array_key(
        self,
        stored: Ty,
        declared: bool,
        callable: bool,
        inferred: bool,
    ) -> (Ty, bool) {
        let element = if callable || stored == Self::DYNAMIC || !self.widens_array(declared) {
            stored
        } else {
            self
        };
        (element, declared || !inferred)
    }

    /// The type of an element that a replaced iterator yields for an array of `self`.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures keyed(self, declared, out)))]
    pub(in crate::engine) fn yielded(self, declared: bool) -> Ty {
        if declared { self } else { Self::DYNAMIC }
    }
}
