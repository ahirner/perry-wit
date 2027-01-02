//! Closure environments, callback bindings, and finite function dispatch.
use super::InstancePlanner;
use crate::engine::boundary::TemplateKind;
use crate::engine::iteration::Binding;
use crate::engine::types::{CaptureOwner, FuncIdentity, Idx, LocalIdx, TemplateId, Ty};
use crate::engine::{CapturedFunctions, EnvironmentField};
use perry_wit_diagnostics::{Result, codes, diag, unsupported};

impl<'h, 'a> InstancePlanner<'h, 'a, '_> {
    pub(super) fn local_value(
        &self,
        owner: CaptureOwner,
        local: LocalIdx,
    ) -> Option<(super::LocId, Ty)> {
        let binding = self.index.local(local);
        let loc = super::super::solve::location(
            owner,
            &self.solved.instances,
            binding.address,
            self.solved.collapsed_locals[local],
        )?;
        // A throw can prevent every assignment after a hoisted declaration.
        let ty = match self.solved.locations[loc] {
            Ty::BOTTOM if binding.starts_undefined() => Ty::VOID,
            ty => ty,
        };
        Some((loc, ty))
    }

    fn capture_fields(
        &self,
        ident: FuncIdentity,
    ) -> Result<(Vec<EnvironmentField>, CapturedFunctions)> {
        let caps = self.index.template_captures(ident.template);
        let mut fields = Vec::with_capacity(caps.len());
        let mut functions = Vec::new();
        for &local in caps {
            let binding = self.index.local(local);
            let cap_id = binding.id;
            let suspended_pattern = matches!(binding.role, Some(Binding::Guard));
            let cap_ty = match self.local_value(ident.capture_owner, local) {
                Some((_, ty)) if !suspended_pattern && !matches!(ty, Ty::BOTTOM | Ty::OPEN) => ty,
                _ => {
                    let reason = if suspended_pattern {
                        unsupported!(
                            "yield inside an array pattern of a declaration or an object pattern"
                        )
                    } else {
                        diag!(
                            codes::MISSING_TYPE_ANNOTATION,
                            "the value type cannot be inferred"
                        )
                    };
                    let err = self.annotate_local(reason, cap_id);
                    return Err(match ident.capture_owner.instance() {
                        Some(owner) => self.attach_inst_chain(err, owner),
                        None => err,
                    });
                }
            };
            let ty = if binding.sharing.guard().is_some()
                && self
                    .types
                    .erased_function(cap_ty, &self.solved.escaping_env_templates)
                    .is_some()
            {
                // A direct call still observes whether the binding has been initialized.
                Ty::VOID
            } else if let Some(function) = self.zero_sized_func(cap_ty) {
                functions.push((cap_id, function));
                continue;
            } else {
                cap_ty
            };
            fields.push(EnvironmentField::Capture {
                local: cap_id,
                ty,
                cell: binding.cell(),
            });
        }
        if self.index.view(ident.template).captures_this
            && let Some(receiver) =
                super::super::solve::captured_receiver(ident.capture_owner, &self.solved.instances)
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
        Ok((fields, functions))
    }

    pub(super) fn plan_environment(&mut self, ident: FuncIdentity) -> Result<()> {
        use perry_mir::PlironResultExt;
        if self.environments.contains_key(&ident) {
            return Ok(());
        }
        let (fields, functions) = match self.index.view(ident.template).kind {
            TemplateKind::Settler { site, .. } => {
                let promise =
                    super::SiteEntry::promise(&self.solved.inst_sites, ident.capture_owner, site)?;
                (vec![EnvironmentField::Settler(promise)], Vec::new())
            }
            _ => self.capture_fields(ident)?,
        };
        let (ctx, records) = &mut self.layouts;
        let record = records
            .fresh(ctx, perry_mir::RecordKind::Object, None)
            .to_diag(ctx)?;
        let layout = crate::engine::Environment {
            record,
            fields: self.environment_fields.extend(fields),
            functions,
        };
        self.environments.insert(ident, layout);
        Ok(())
    }

    pub(super) fn is_zero_sized_func(&self, ty: Ty) -> bool {
        self.zero_sized_func(ty).is_some()
    }

    pub(super) fn zero_sized_func(&self, ty: Ty) -> Option<FuncIdentity> {
        let function = self.types.kind(ty).function()?;
        function
            .zero_sized(&self.index.capture_free_templates)
            .then_some(function)
    }

    pub(super) fn is_env_template(&self, tid: TemplateId) -> bool {
        self.solved.escaping_env_templates.contains(tid.index())
    }
}
