//! Closure environments, callback bindings, and finite function dispatch.
use super::InstancePlanner;
use crate::engine::EnvironmentField;
use crate::engine::boundary::TemplateKind;
use crate::engine::types::{CaptureOwner, FuncIdentity, Idx, LocalIdx, TemplateId, Ty};
use perry_wit_diagnostics::{Result, codes, diag};

impl<'h, 'a> InstancePlanner<'h, 'a, '_> {
    pub(super) fn local_value(
        &self,
        owner: CaptureOwner,
        local: LocalIdx,
    ) -> Option<(super::LocId, Ty)> {
        let binding = self.index.locals.rows[local];
        let loc = owner.location(
            &self.solved.instances,
            binding,
            self.solved.collapsed_locals[local],
        )?;
        // A throw can prevent every assignment after a hoisted declaration.
        let ty = match self.solved.locations[loc] {
            Ty::BOTTOM if binding.starts_undefined() => Ty::VOID,
            Ty::BOTTOM | Ty::NEVER if self.index.locals.is_checked(binding.id) => Ty::VOID,
            ty => ty,
        };
        Some((loc, ty))
    }

    fn capture_fields(&self, ident: FuncIdentity) -> Result<Vec<EnvironmentField>> {
        let caps = self.index.template_captures(ident.template);
        let mut fields = Vec::with_capacity(caps.len());
        for &local in caps {
            let cap_id = self.index.locals.rows[local].id;
            let cap_ty = match self.local_value(ident.capture_owner, local) {
                Some((_, ty)) if !matches!(ty, Ty::BOTTOM | Ty::OPEN) => ty,
                _ => {
                    let err = self.annotate_local(
                        diag!(
                            codes::MISSING_TYPE_ANNOTATION,
                            "the value type cannot be inferred"
                        ),
                        cap_id,
                    );
                    return Err(match ident.capture_owner.instance() {
                        Some(owner) => self.attach_inst_chain(err, owner),
                        None => err,
                    });
                }
            };
            let ty = if self.index.locals.is_checked(cap_id)
                && self
                    .types
                    .erased_function(cap_ty, &self.solved.escaping_env_templates)
                    .is_some()
            {
                // A direct call still observes whether the binding has been initialized.
                Ty::VOID
            } else if self.is_zero_sized_func(cap_ty) {
                continue;
            } else {
                cap_ty
            };
            fields.push(EnvironmentField::Capture {
                local: cap_id,
                ty,
                cell: self.cells.contains(local.index()),
            });
        }
        if self.index.view(ident.template).captures_this
            && let Some(receiver) = ident.capture_owner.receiver(&self.solved.instances)
        {
            let ty = match receiver {
                super::Receiver::Class(id) => self.solved.class_insts[id].ty,
                super::Receiver::Object(ty) => ty,
            };
            fields.push(EnvironmentField::Receiver(ty));
        }
        if let Some(id) = self.index.captured_class(ident.template) {
            fields.push(EnvironmentField::ClassEnvironment(id));
        }
        if let Some(kind) = self.index.view(ident.template).generator_environment() {
            fields.push(EnvironmentField::GeneratorProperties(kind));
        }
        if fields.is_empty() {
            fields.push(EnvironmentField::Unit);
        }
        Ok(fields)
    }

    pub(super) fn environment(
        &mut self,
        ident: FuncIdentity,
    ) -> Result<crate::engine::Environment> {
        use perry_mir::PlironResultExt;
        if let Some(layout) = self.plans.environments.get(&ident) {
            return Ok(*layout);
        }
        let fields = match self.index.view(ident.template).kind {
            TemplateKind::Settler { site, .. } => {
                let loc =
                    super::SiteEntry::promise(&self.solved.inst_sites, ident.capture_owner, site)?;
                let elem = self.solved.locations[loc];

                vec![EnvironmentField::Settler(elem)]
            }
            _ => self.capture_fields(ident)?,
        };
        let (ctx, records) = &mut self.layouts;
        let record = records
            .fresh(ctx, perry_mir::RecordKind::Object, None)
            .to_diag(ctx)?;
        let layout = crate::engine::Environment {
            record,
            fields: self.plans.environment_fields.extend(fields),
        };
        self.plans.environments.insert(ident, layout);
        Ok(layout)
    }

    pub(super) fn is_zero_sized_func(&self, ty: Ty) -> bool {
        self.types
            .is_zero_sized_func(ty, &self.index.capture_free_templates)
    }

    pub(super) fn is_env_template(&self, tid: TemplateId) -> bool {
        self.solved.escaping_env_templates.contains(tid.index())
    }
}
