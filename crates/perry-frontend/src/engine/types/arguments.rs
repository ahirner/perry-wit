use super::{Ty, TypeTable};

/// The type of an argument that any one of `inputs` describes.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures keeps(inputs@, seq![out])))]
pub(in crate::engine) fn element(types: &mut TypeTable, inputs: &[Ty]) -> Ty {
    let mut joined = Ty::BOTTOM;
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant keeps(inputs@.take(it.index@), seq![joined])))]
    for &ty in inputs {
        joined = types.join(joined, ty);
    }
    joined
}

/// The inputs of `width` parameters, then those of a rest parameter. The inputs from `spread` on
/// stand for any number of arguments. A parameter without an argument is undefined.
#[cfg_attr(verus_keep_ghost, verus_spec(out => requires spread matches Some(at) ==> at <= inputs@.len(), ensures binds(inputs@, spread.unwrap_or(inputs.len()) as int, width as int, out@)))]
pub(in crate::engine) fn parameters(
    types: &mut TypeTable,
    mut inputs: Vec<Ty>,
    spread: Option<usize>,
    width: usize,
) -> Vec<Ty> {
    let at = spread.unwrap_or(inputs.len());
    if at < width {
        let mut repeated = inputs.split_off(at);
        let element = element(types, &repeated);
        inputs.resize(width, types.join(element, Ty::VOID));
        inputs.append(&mut repeated);
    }
    inputs
}
