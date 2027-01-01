/// What declares a name in a block between a statement and its function.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Declarer {
    Parameter,
    Caught,
    Function,
    Lexical,
}

/// One declaration of a name.
#[derive(Clone, Copy)]
pub(super) struct Declared {
    pub(super) block: usize,
    pub(super) by: Declarer,
}

impl Declared {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns hides(self)))]
    fn hides_var(self) -> bool {
        matches!(self.by, Declarer::Function | Declarer::Lexical)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns bars(self, block)))]
    fn bars_function(self, block: usize) -> bool {
        let own = self.block == block && matches!(self.by, Declarer::Function);
        matches!(self.by, Declarer::Parameter) || self.hides_var() && !own
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == var_allowed(declared@)))]
pub(super) fn admits_var(declared: &[Declared]) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int| 0 <= i < it.index@ ==> !hides(#[trigger] declared@[i])))]
    for declaration in declared {
        if declaration.hides_var() {
            return false;
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == also_var(declared@, block)))]
pub(super) fn function_is_var(declared: &[Declared], block: usize) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int| 0 <= i < it.index@ ==> !bars(#[trigger] declared@[i], block)))]
    for declaration in declared {
        if declaration.bars_function(block) {
            return false;
        }
    }
    true
}
