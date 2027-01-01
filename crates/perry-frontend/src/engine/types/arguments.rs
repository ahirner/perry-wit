use super::{Ty, TypeTable};

impl TypeTable {
    pub(in crate::engine) fn join_all(&mut self, inputs: &[Ty]) -> Ty {
        let mut joined = Ty::BOTTOM;
        for &ty in inputs {
            joined = self.join(joined, ty);
        }
        joined
    }
}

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
