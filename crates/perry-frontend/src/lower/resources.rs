//! Canonical handles retain guest class instances until their destructor runs.
use super::*;
use crate::engine::types::ClassInstId;
use crate::hir_compat::Target;
use perry_mir::{ResourceAction, ResourceOp};

impl<'s> FunctionBuilder<'s, '_> {
    fn resource_carrier(&self, id: ClassInstId) -> Result<TypeHandle> {
        let class = &self.definitions.plan.bodies.classes[id];
        let instance = (class.instance)
            .ok_or_else(|| internal!("missing instance of resource {}", class.name))?;
        Ok(self.shapes.resolved_binding(instance)?.carrier)
    }

    fn resource_conversion(
        &mut self,
        ctx: &mut Context,
        action: ResourceAction,
        value: Value,
        result: TypeHandle,
    ) -> Value {
        let op = ResourceOp::new(ctx, action, value, Some(result));
        let op = self.mir.emit(op, ctx);
        op.get_operation().deref(ctx).get_result(0)
    }

    /// An unannotated export may return either the success payload or an explicit result.
    fn dynamic_result(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let nullish = self.absence_match(ctx, value, Absence::Both)?;
        let boolean = nullish.get_type(ctx);
        let explicit = self.choose(
            ctx,
            boolean,
            nullish,
            |b, ctx| Ok(b.mir.boolean(ctx, false)),
            |b, ctx| {
                let tag = b.mir.string(ctx, perry_mir::RESULT_TAG);
                let inherited = b.mir.boolean(ctx, false);
                Ok(b.intrinsic(ctx, Intrinsic::JsonHasProperty, vec![value, tag, inherited]))
            },
        )?;
        self.choose(
            ctx,
            value.get_type(ctx),
            explicit,
            |_, _| Ok(value),
            |b, ctx| {
                let result = b.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
                let ok = b.mir.boolean(ctx, true);
                b.json_put(ctx, result, perry_mir::RESULT_TAG, ok);
                b.json_put(ctx, result, perry_mir::RESULT_PAYLOADS[0], value);
                Ok(result)
            },
        )
    }

    pub(super) fn export_adapter(
        &mut self,
        ctx: &mut Context,
        target: Target<crate::engine::types::InstanceId>,
        wit_result: bool,
        mut args: Vec<Value>,
    ) -> Result<()> {
        let resources = &self.definitions.plan.resources;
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
        let target = target.try_map(|id| self.definitions.solved.instance(id))?;
        if let Target::Function(signature) = target {
            for (arg, param) in args.iter_mut().zip(&signature.params) {
                *arg = self.boundary_fit(ctx, *arg, param.binding.carrier, Side::Guest)?;
            }
        }
        let result = match target {
            // An async adapter returns the value its target's promise settles with.
            Target::Function(id) | Target::Static(_, id) | Target::Method(_, id) => self
                .call_values(ctx, id, args.into_iter())?
                .map(|value| self.adopt(ctx, value))
                .transpose()?,
            Target::Constructor(owner) => {
                let id = class(owner)?;
                self.call_values(
                    ctx,
                    self.signature(self.definitions.plan.bodies.classes[id].factory()?)?,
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
                    let value = if wit_result && value.get_type(ctx).deref(ctx).is::<JsonType>() {
                        self.dynamic_result(ctx, value)?
                    } else {
                        value
                    };
                    self.boundary_fit(ctx, value, binding.carrier, Side::Host)?
                },
            ),
            _ => bail_diag!(
                codes::CONTRACT_MISMATCH,
                "resource export must return a value"
            ),
        };
        self.mir
            .emit(ReturnOp::new(ctx, value.into_iter().collect()), ctx);
        Ok(())
    }
}
