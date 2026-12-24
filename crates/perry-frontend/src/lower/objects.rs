use super::{Context, FunctionBuilder, Result, TypeHandle, Value};
#[cfg(verus_keep_ghost)]
use crate::adapters::lowering::object;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FunctionBuilder<'_, '_> {
    /// The object at the type of the slot that stores it, or nothing if the slot cannot hold it.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Ok(Some(stored)) ==> object(stored) == object(value)))]
    pub(super) fn stored_object(
        &mut self,
        ctx: &mut Context,
        value: Value,
        target: TypeHandle,
    ) -> Result<Option<Value>> {
        if let Some(view) = self.view(ctx, value, target) {
            return Ok(Some(view));
        }
        self.projected(ctx, value, target)
    }
}
