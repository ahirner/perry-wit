//! Instance facts attached to their original expression sites.
use super::*;
use crate::engine::solve::{CallTarget, FunctionTarget, FunctionValue, SiteResolution};
use crate::source::CallerKind;

impl<'h> InstancePlanner<'h, '_, '_> {
    pub(super) fn finalize_bodies(&mut self) -> Result<()> {
        let mut rows = Vec::new();
        let mut locals = Vec::new();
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
            for (index, &site) in self.solved.inst_sites[instance].iter() {
                let mut site = site;
                match site.resolution {
                    Some(SiteResolution::Call(target) | SiteResolution::Forward { target, .. }) => {
                        if let CallTarget::Builtin { original, .. } = target {
                            self.plans.builtin_value_reads.insert(original.index());
                        }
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
                        site.resolution = if self.is_env_template(ident.template) {
                            self.environment(ident)?;
                            Some(SiteResolution::Environment(ident))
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
                            self.environment(identity)?;
                            Some(identity)
                        } else {
                            None
                        };
                        site.resolution = Some(SiteResolution::Boxed { arm, env });
                    }
                    Some(SiteResolution::Promise { executor, .. }) => {
                        for handle in executor.handles.into_iter().flatten() {
                            if let FunctionValue::Typed(identity) = handle {
                                self.environment(identity)?;
                            }
                        }
                    }
                    _ => {}
                }
                if site.narrowed.is_some()
                    || site.function.is_some()
                    || site.protocol
                    || site.resolution.is_some()
                    || site.throw_payload.is_some()
                    || site.object.is_some()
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
        Ok(())
    }
}
