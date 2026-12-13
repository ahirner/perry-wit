//! Signatures for promise handles and specialized runtime helpers.
use super::InstancePlanner;
use crate::engine::boundary::TemplateKind;
use crate::engine::solve::{HelperId, Instance, ReactionKind};
use crate::engine::types::Ty;
use crate::engine::{NativeBody, NativeFunction, NativeParam};
use perry_wit_diagnostics::Result;

impl<'h> InstancePlanner<'h, '_, '_> {
    pub(super) fn promise_handle_function(
        &mut self,
        inst: &Instance,
        kind: TemplateKind,
    ) -> Result<()> {
        let identity = inst.identity();
        self.environment(identity)?;
        let mut params = vec![NativeParam::Environment(identity)];
        if let [ty] = self.types.tuple_slice(inst.args) {
            params.push(NativeParam::Value(*ty));
        }
        let settle = if matches!(kind, TemplateKind::PromiseResolve(_)) {
            perry_mir::SettleKind::Fulfill
        } else {
            perry_mir::SettleKind::Reject
        };
        self.native.push((
            inst.emitted_func_id,
            NativeFunction {
                name: inst.emitted_name.clone(),
                params,
                result: Ty::VOID,
                is_async: false,
                body: NativeBody::Settle {
                    kind: settle,
                    reject_payload: inst.reject_payload,
                },
            },
        ));
        Ok(())
    }

    pub(super) fn prepare_helper(&mut self, id: HelperId) -> Result<()> {
        if id == HelperId::Boxed {
            use perry_mir::Intrinsic::{JsonPropertyRead, JsonPropertyWrite};
            for (arity, access) in [(2, JsonPropertyRead), (3, JsonPropertyWrite)] {
                let id = crate::engine::fresh_func_id(&mut self.last_func_id)?;
                self.native.push((
                    id,
                    NativeFunction {
                        name: format!("__perry_{}", access.name()),
                        params: vec![NativeParam::Value(Ty::DYNAMIC); arity],
                        result: Ty::DYNAMIC,
                        is_async: false,
                        body: NativeBody::Property(access),
                    },
                ));
            }
        }
        let fid = crate::engine::fresh_func_id(&mut self.last_func_id)?;
        self.plans.targets.helpers.insert(id, fid);
        let helpers = &self.solved.helpers;
        let function = |label: &str, params, result, is_async, body| NativeFunction {
            name: format!("__{label}_{fid}"),
            params,
            result,
            is_async,
            body,
        };
        let native = match id {
            HelperId::Boxed => function(
                "dynamic_call",
                vec![
                    NativeParam::Value(Ty::DYNAMIC),
                    NativeParam::Value(Ty::DYNAMIC),
                    NativeParam::Value(Ty::NUMBER),
                    NativeParam::Value(Ty::DYNAMIC_ARRAY),
                    NativeParam::Value(Ty::NUMBER),
                ],
                Ty::DYNAMIC,
                false,
                NativeBody::BoxedDispatcher,
            ),
            HelperId::Dispatcher(id) => {
                let dispatch = helpers.dispatchers[id];
                let args = self
                    .types
                    .runtime_arguments(dispatch.arg_tys, &self.solved.escaping_env_templates);
                let params = std::iter::once(dispatch.callee_ty)
                    .chain(dispatch.recv_ty)
                    .map(NativeParam::Value)
                    .chain(args.map(|(index, ty)| {
                        let position = 1 + usize::from(dispatch.recv_ty.is_some()) + index;
                        if dispatch.spread == Some(index) {
                            NativeParam::Rest { position, ty }
                        } else {
                            NativeParam::Argument { position, ty }
                        }
                    }))
                    .collect();
                let result = dispatch.result;
                let erased =
                    matches!(result, Ty::BOTTOM | Ty::NEVER) || self.is_zero_sized_func(result);
                let is_async = self.solved.dispatch_arms[dispatch.arms]
                    .iter()
                    .all(|arm| self.index.view(arm.identity.template).is_async);
                if let Some(&offset) = helpers.offsets.get(&id) {
                    self.locations.record_instantiation(
                        format!("__dispatch_{fid}"),
                        "dispatch".into(),
                        offset,
                        None,
                    );
                }
                function(
                    "dispatch",
                    params,
                    if erased { Ty::VOID } else { result },
                    is_async,
                    NativeBody::Dispatcher(dispatch),
                )
            }
            HelperId::Reaction(id) => {
                let reaction = helpers.reactions[id];
                let mut params = vec![NativeParam::Value(reaction.promise_ty)];
                for (index, callback) in reaction.arguments().into_iter().enumerate() {
                    if let Some((_, ty)) = callback.filter(|(call, _)| call.needs_value()) {
                        params.push(NativeParam::Argument {
                            position: index + 1,
                            ty,
                        });
                    }
                }
                let label = match reaction.kind {
                    ReactionKind::Then => "then",
                    ReactionKind::Catch => "catch",
                    ReactionKind::Finally => "finally",
                };
                function(
                    label,
                    params,
                    reaction.result(),
                    true,
                    NativeBody::Reaction(reaction),
                )
            }
            HelperId::Timer(id) => {
                let timer = helpers.timers[id];
                let mut params = vec![NativeParam::Value(Ty::TIMER)];
                params.extend(
                    self.types
                        .tuple_slice(timer.inputs)
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| *index != 0 || timer.cb_call.needs_value())
                        .map(|(index, &ty)| NativeParam::Argument {
                            position: index + 1,
                            ty,
                        }),
                );
                function(
                    "timer",
                    params,
                    Ty::VOID,
                    true,
                    NativeBody::Timer(timer.schedule, timer.cb_call),
                )
            }
        };
        self.native.push((fid, native));
        Ok(())
    }
}
