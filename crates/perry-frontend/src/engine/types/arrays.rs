use super::Ty;

/// What code does with an array where a type gives its elements.
#[derive(Clone, Copy)]
pub(in crate::engine) enum Placement {
    Read,
    Variable,
    #[allow(dead_code)]
    Entry {
        inferred: bool,
    },
}

impl Placement {
    /// Whether the type of the place declares the storage of the array itself.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns keeps(self) && written(self)))]
    pub(in crate::engine) fn declares(self) -> bool {
        !matches!(self, Self::Read)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::engine) enum Alignment {
    /// One place holds both arrays.
    Storage,
    /// A later change can still give the call another instance.
    Call,
}

impl Alignment {
    /// Whether two arrays share storage although their elements differ.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.unites(declared.0, declared.1)))]
    pub(in crate::engine) fn merges(self, declared: (bool, bool), flat: bool) -> bool {
        matches!((self, declared), (Self::Call, (false, false))) && flat
    }
}

impl Ty {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns admits(declared, self)))]
    pub(in crate::engine) fn widens_array(self, declared: bool) -> bool {
        self != Self::DYNAMIC || !declared
    }

    /// The element that an instance key gives an array, and whether the key marks it as declared.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns key(Storage { stored, declared }, (self, callable))))]
    pub(in crate::engine) fn array_key(
        self,
        stored: Ty,
        declared: bool,
        callable: bool,
    ) -> (Ty, bool) {
        let element = if callable || stored == Self::DYNAMIC || !self.widens_array(declared) {
            stored
        } else {
            self
        };
        (element, declared)
    }

    /// The type of an element that a replaced iterator yields for an array of `self`.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures declared ==> out == self, lasts(Storage { stored: self, declared }, out)))]
    pub(in crate::engine) fn yielded(self, declared: bool) -> Ty {
        if declared { self } else { Self::DYNAMIC }
    }
}
