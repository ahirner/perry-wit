use super::{Ty, TypeTable};

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures keeps(inputs@, seq![out])))]
    pub(in crate::engine) fn join_all(&mut self, inputs: &[Ty]) -> Ty {
        let mut joined = Ty::BOTTOM;
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant keeps(inputs@.take(it.index@), seq![joined])))]
        for &ty in inputs {
            joined = self.join(joined, ty);
        }
        joined
    }
}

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
        let element = types.join_all(&repeated);
        inputs.resize(width, types.join(element, Ty::VOID));
        inputs.append(&mut repeated);
    }
    inputs
}
