//! The machine records of functions and their captures.
use super::*;
use crate::engine::types::{Idx, func_tag};

impl Shapes<'_> {
    pub(in crate::lower) fn callable_type(&self, ty: Ty) -> Result<Option<TypeHandle>> {
        self.callables
            .contains(ty.index())
            .then(|| self.resolved_binding(ty).map(|binding| binding.carrier))
            .transpose()
    }
}

impl Shapes<'_, Preparing<'_>> {
    pub(super) fn callable_type(&mut self, ctx: &Context, ty: Ty) -> Result<Option<TypeHandle>> {
        let Some((cases, absent)) = self.types.source.functions::<_, Vec<_>>(ty, Some) else {
            return Ok(None);
        };
        let union = cases.len() > 1;
        let fields = cases
            .into_iter()
            .map(|identity| {
                let ty = if self
                    .specialization
                    .instances
                    .environments
                    .contains_key(&identity)
                {
                    self.capture_record(ctx, identity)?.into()
                } else {
                    IntegerType::get(ctx, 1, Signedness::Signless).into()
                };
                Ok((
                    func_tag(identity),
                    if union {
                        OptionalType::get(ctx, ty).into()
                    } else {
                        ty
                    },
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let present = self
            .records
            .structural(ctx, RecordKind::Callable, fields)
            .to_diag(ctx)?
            .into();
        self.callables.insert(ty.index());
        Ok(Some(absent.map_or(present, |state| {
            perry_mir::OptionalType::get_with(ctx, present, state).into()
        })))
    }
}
