/// What declares a name in a block between a statement and its function.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Declarer {
    Parameter,
    Caught,
    Function,
    Lexical,
}

/// One declaration of a name, in the block at `depth`.
#[derive(Clone, Copy)]
pub(super) struct Declared {
    pub(super) depth: usize,
    pub(super) by: Declarer,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == var_allowed(declared@)))]
pub(super) fn admits_var(declared: &[Declared]) -> bool {
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == also_var(declared@, block)))]
pub(super) fn function_is_var(declared: &[Declared], block: usize) -> bool {
    false
}
