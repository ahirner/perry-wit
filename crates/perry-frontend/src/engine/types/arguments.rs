use super::{Ty, TypeTable};

/// The inputs of `width` parameters, then those of a rest parameter. The inputs from `spread` on
/// stand for any number of arguments. A parameter without an argument is undefined.
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires _spread matches Some(at) ==> at <= inputs@.len(), ensures binds(inputs@, _spread, width as nat, out@)))]
pub(in crate::engine) fn parameters(
    _types: &mut TypeTable,
    mut inputs: Vec<Ty>,
    _spread: Option<usize>,
    width: usize,
) -> Vec<Ty> {
    if inputs.len() < width {
        inputs.resize(width, Ty::VOID);
    }
    inputs
}
