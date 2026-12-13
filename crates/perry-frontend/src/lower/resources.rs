//! Canonical handles retain guest class instances until their destructor runs.
use super::*;
use crate::engine::types::ClassInstId;
use crate::hir_compat::Target;
use perry_mir::{ResourceAction, ResourceOp};

impl<'s> FunctionBuilder<'s, '_> {
    fn resource_carrier(&self, id: ClassInstId) -> Result<TypeHandle> {
        Ok(self
            .shapes
            .resolved_binding(self.shapes.specialization.bodies.classes[id].ty)?
            .carrier)
    }

    fn resource_conversion(
        &mut self,
        ctx: &mut Context,
        action: ResourceAction,
        value: Value,
        result: TypeHandle,
    ) -> Value {
        let op = ResourceOp::new(ctx, action, value, Some(result));
        let op = self.emit(op, ctx);
        op.get_operation().deref(ctx).get_result(0)
    }

    pub(super) fn export_adapter(
        &mut self,
        ctx: &mut Context,
        target: Target<crate::engine::types::InstanceId>,
        mut args: Vec<Value>,
    ) -> Result<()> {
        let resources = &self.shapes.specialization.resources;
        let registry = |ctx: &Context, ty| {
            resources.get_key_value(
                &perry_mir::typed::<perry_mir::ResourceType>(ctx, ty)?
                    .deref(ctx)
                    .key(),
            )
        };
        let class = |owner| {
            resources
                .get(&owner)
                .copied()
                .ok_or_else(|| internal!("missing resource class"))
        };
        for arg in &mut args {
            if let Some((&owner, &id)) = registry(ctx, arg.get_type(ctx)) {
                *arg = self.resource_conversion(
                    ctx,
                    ResourceAction::Lookup(owner.key()),
                    *arg,
                    self.resource_carrier(id)?,
                );
            }
        }
        let result = match target.try_map(|id| self.signatures.solved.instance(id))? {
            // An async adapter returns the value its target's promise settles with.
            Target::Function(id) | Target::Static(_, id) | Target::Method(_, id) => self
                .call_values(ctx, id, args.into_iter())?
                .map(|value| self.adopt(ctx, value))
                .transpose()?,
            Target::Constructor(owner) => {
                let id = class(owner)?;
                self.call_values(
                    ctx,
                    self.signature(self.shapes.specialization.bodies.classes[id].factory()?)?,
                    args.into_iter(),
                )?
            }
            Target::Destructor(owner, id) => {
                let &[rep] = args.as_slice() else {
                    bail_internal!("missing destructor representation")
                };
                let receiver = self.resource_conversion(
                    ctx,
                    ResourceAction::Release(owner.key()),
                    rep,
                    self.resource_carrier(class(owner)?)?,
                );
                if let Some(id) = id {
                    self.call_values(ctx, id, std::iter::once(receiver))?;
                }
                None
            }
        };
        let value = match (self.result, result) {
            (None, _) => None,
            (Some(binding), Some(value)) => Some(
                if let Some((&owner, &id)) = registry(ctx, binding.carrier) {
                    let carrier = self.resource_carrier(id)?;
                    let value = self.fit(ctx, value, carrier)?;
                    self.resource_conversion(
                        ctx,
                        ResourceAction::Retain(owner.key()),
                        value,
                        binding.carrier,
                    )
                } else {
                    self.boundary_fit(ctx, value, binding.carrier)?
                },
            ),
            _ => bail_diag!(
                codes::CONTRACT_MISMATCH,
                "resource export must return a value"
            ),
        };
        self.emit(ReturnOp::new(ctx, value.into_iter().collect()), ctx);
        Ok(())
    }
}
