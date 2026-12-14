//! Instance facts attached to their original expression sites.
use super::*;
use crate::engine::solve::{FunctionTarget, PromisePlan, SiteResolution};
use crate::engine::types::{CaptureConversionSpan, FuncIdentity, Pool};
use crate::engine::{ClosureValue, EnvironmentField, solve::ValueCoercion};
use crate::source::CallerKind;

impl<'h> InstancePlanner<'h, '_, '_> {
    pub(super) fn finalize_bodies(&mut self) -> Result<()> {
        let mut rows = Vec::new();
        let mut locals = Vec::new();
        let mut conversions = Pool::default();
        for instance in self.solved.instances.ids() {
            if !self.solved.live_instances.contains(instance.index()) {
                continue;
            }
            let template = self.solved.instances[instance].template;
            for &(local, binding) in self.index.bindings(template) {
                if let Some(storage) = self.binding_storage(instance, local, binding)? {
                    locals.push((local, storage));
                }
            }
            for &(index, site) in &self.solved.inst_sites[instance].0 {
                let mut site = site;
                match site.resolution {
                    Some(SiteResolution::Call(target) | SiteResolution::Forward { target, .. }) => {
                        if let Some(
                            FunctionTarget::Direct(callee) | FunctionTarget::Closure(callee),
                        ) = target.callee()
                            && let Some(&offset) = self.index.call_offsets.get(index)
                        {
                            let caller = &self.solved.instances[instance];
                            let callee = &self.solved.instances[callee];
                            let (kind, name) = match self.index.view(template).kind {
                                TemplateKind::ModuleInit => (CallerKind::Initializer, None),
                                TemplateKind::Function | TemplateKind::Closure(_) => {
                                    let kind = if caller.is_witness {
                                        CallerKind::Export
                                    } else {
                                        CallerKind::Function
                                    };
                                    (kind, Some(caller.emitted_name.as_str()))
                                }
                                _ => (CallerKind::Class, None),
                            };
                            self.locations.record_cross_file_call(
                                (&callee.emitted_name, &self.index.view(callee.template).name),
                                offset,
                                name,
                                kind,
                            );
                        }
                    }
                    Some(SiteResolution::Closure(ident)) => {
                        let elided = site.conversion.is_some_and(|c| !c.reads_operand());
                        site.resolution = if self.is_env_template(ident.template) && !elided {
                            Some(SiteResolution::Environment(self.closure_value(
                                instance,
                                ident,
                                &mut conversions,
                            )?))
                        } else {
                            None
                        };
                    }
                    Some(SiteResolution::Boxed { arm, .. }) => {
                        let identity = self.solved.boxed[arm].identity;
                        if matches!(
                            self.index.view(identity.template).kind,
                            TemplateKind::Builtin(_)
                        ) {
                            self.plans.builtin_value_reads.insert(arm.index());
                        }
                        let env = if self.is_env_template(identity.template) {
                            Some(self.closure_value(instance, identity, &mut conversions)?)
                        } else {
                            None
                        };
                        site.resolution = Some(SiteResolution::Boxed { arm, env });
                    }
                    Some(SiteResolution::Cell(_)) => site.resolution = None,
                    Some(SiteResolution::Promise { plan, .. }) => match plan {
                        PromisePlan::PendingExecutor => {
                            return Err(Diagnostic::internal("unresolved promise executor"));
                        }
                        PromisePlan::Invoke(executor) => {
                            for handle in executor.handles.into_iter().flatten() {
                                self.environment(handle)?;
                            }
                        }
                        PromisePlan::DynamicAwait(_) => {}
                        PromisePlan::AwaitValue => site.resolution = None,
                    },
                    _ => {}
                }
                if site.narrowed.is_some()
                    || site.erased
                    || site.conversion.is_some()
                    || site.resolution.is_some()
                    || site.throw_payload.is_some()
                {
                    rows.push((index, site));
                }
            }
            self.plans.decisions.record_body(
                self.solved.body_owner(instance),
                rows.drain(..),
                locals.drain(..),
                instance,
            );
        }
        self.plans.capture_conversions = conversions;
        Ok(())
    }

    fn closure_value(
        &mut self,
        instance: InstanceId,
        ident: FuncIdentity,
        pool: &mut Pool<CaptureConversionSpan, (LocalId, ValueCoercion)>,
    ) -> Result<ClosureValue> {
        let layout = self.environment(ident)?;
        let conversions = if matches!(ident.capture_owner, CaptureOwner::Template(..)) {
            pool.extend(
                self.plans.environment_fields[layout.fields]
                    .iter()
                    .filter_map(|field| {
                        let &EnvironmentField::Capture {
                            local,
                            ty,
                            cell: None,
                        } = field
                        else {
                            return None;
                        };
                        let loc = self.local_location(
                            CaptureOwner::Instance(instance),
                            self.index.local_idx(local)?,
                        )?;
                        let conversion = ValueCoercion::into_union(
                            self.types,
                            self.solved.locations[loc],
                            ty,
                            &self.index.capture_free_templates,
                            &self.solved.escaping_env_templates,
                        )?;
                        Some((local, conversion))
                    }),
            )
        } else {
            Default::default()
        };
        Ok(ClosureValue {
            identity: ident,
            conversions,
        })
    }
}
