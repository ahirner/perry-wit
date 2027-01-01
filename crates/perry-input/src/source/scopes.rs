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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.permits(replaced)))]
    fn allows(self, replaced: Option<usize>) -> bool {
        match self.by {
            Declarer::Caught => true,
            Declarer::Parameter => replaced.is_none(),
            Declarer::Function => replaced == Some(self.block),
            Declarer::Lexical => false,
        }
    }
}

/// Whether a `var` is allowed next to the declarations of its name, or could take the place of the
/// function in block `replaced`.
#[cfg_attr(verus_keep_ghost, verus_spec(returns declared@.all(|d: Declared| d.permits(replaced))))]
pub(super) fn admits_var(declared: &[Declared], replaced: Option<usize>) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant declared@.take(it.index@).all(|d: Declared| d.permits(replaced))))]
    for &d in declared {
        if !d.allows(replaced) {
            return false;
        }
    }
    true
}
