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
        action: ResourceAction,
        value: Value,
        result: TypeHandle,
    ) -> Value {
        let op = ResourceOp::new(self.ctx, action, value, Some(result));
        let op = self.mir.emit(op, self.ctx);
        op.get_operation().deref(self.ctx).get_result(0)
    }

    /// An unannotated export may return either the success payload or an explicit result.
    fn dynamic_result(&mut self, value: Value) -> Result<Value> {
        let nullish = self.absence_match(value, Absence::Both)?;
        let boolean = nullish.get_type(self.ctx);
        let explicit = self.choose(
            boolean,
            nullish,
            |b| Ok(b.mir.boolean(b.ctx, false)),
            |b| {
                let tag = b.mir.string(b.ctx, perry_mir::RESULT_TAG);
                let inherited = b.mir.boolean(b.ctx, false);
                Ok(b.intrinsic(Intrinsic::JsonHasProperty, vec![value, tag, inherited]))
            },
        )?;
        self.choose(
            value.get_type(self.ctx),
            explicit,
            |_| Ok(value),
            |b| {
                let result = b.intrinsic(Intrinsic::JsonObject, vec![]);
                let ok = b.mir.boolean(b.ctx, true);
                b.json_put(result, perry_mir::RESULT_TAG, ok);
                b.json_put(result, perry_mir::RESULT_PAYLOADS[0], value);
                Ok(result)
            },
        )
    }

    pub(super) fn export_adapter(
        &mut self,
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
            if let Some((&owner, &id)) = registry(self.ctx, arg.get_type(self.ctx)) {
                *arg = self.resource_conversion(
                    ResourceAction::Lookup(owner.key()),
                    *arg,
                    self.resource_carrier(id)?,
                );
            }
        }
        let target = target.try_map(|id| self.definitions.solved.instance(id))?;
        if let Target::Function(signature) = target {
            for (arg, param) in args.iter_mut().zip(&signature.params) {
                *arg = self.boundary_fit(*arg, param.binding.carrier, Side::Guest)?;
            }
        }
        let result = match target {
            // An async adapter returns the value its target's promise settles with.
            Target::Function(id) | Target::Static(_, id) | Target::Method(_, id) => self
                .call_values(id, args.into_iter())?
                .map(|value| self.adopt(value))
                .transpose()?,
            Target::Constructor(owner) => {
                let id = class(owner)?;
                self.call_values(
                    self.signature(self.definitions.plan.bodies.classes[id].factory()?)?,
                    args.into_iter(),
                )?
            }
            Target::Destructor(owner, id) => {
                let &[rep] = args.as_slice() else {
                    bail_internal!("missing destructor representation")
                };
                let receiver = self.resource_conversion(
                    ResourceAction::Release(owner.key()),
                    rep,
                    self.resource_carrier(class(owner)?)?,
                );
                if let Some(id) = id {
                    self.call_values(id, std::iter::once(receiver))?;
                }
                None
            }
        };
        let value = match (self.result, result) {
            (None, _) => None,
            (Some(binding), Some(value)) => Some(
                if let Some((&owner, &id)) = registry(self.ctx, binding.carrier) {
                    let carrier = self.resource_carrier(id)?;
                    let value = self.fit(value, carrier)?;
                    self.resource_conversion(
                        ResourceAction::Retain(owner.key()),
                        value,
                        binding.carrier,
                    )
                } else {
                    let value = if wit_result
                        && value.get_type(self.ctx).deref(self.ctx).is::<JsonType>()
                    {
                        self.dynamic_result(value)?
                    } else {
                        value
                    };
                    self.boundary_fit(value, binding.carrier, Side::Host)?
                },
            ),
            _ => bail_diag!(
                codes::CONTRACT_MISMATCH,
                "resource export must return a value"
            ),
        };
        self.mir.emit(
            ReturnOp::new(self.ctx, value.into_iter().collect()),
            self.ctx,
        );
        Ok(())
    }
}
