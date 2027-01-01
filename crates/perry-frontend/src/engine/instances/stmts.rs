//! Local storage and statement contexts for each solved instance.
use super::*;
use crate::engine::{Storage, boundary::Binding, types::LocalIdx};

impl Storage {
    pub(in crate::engine) fn local(ty: Ty, cell: Option<LocalId>) -> Self {
        match cell {
            Some(local) => Self::Boxed { ty, local },
            None => Self::Value(ty),
        }
    }
}

impl<'h> InstancePlanner<'h, '_, '_> {
    fn value_storage(&self, ty: Ty, cell: Option<LocalId>, flags: LocalFlags) -> Option<Storage> {
        if let Some(ident) = self
            .types
            .erased_function(ty, &self.solved.escaping_env_templates)
        {
            let passed = flags.contains(LocalFlags::PARAM);
            return Some(Storage::ErasedFunction {
                identity: ident,
                passed: passed.then(|| self.index.view(ident.template).func_id),
            });
        }
        if !self.is_resolved(ty) {
            return None;
        }
        Some(Storage::local(ty, cell))
    }

    pub(super) fn record_capture(&mut self, body: InstanceId, index: LocalIdx) {
        let local = self.index.locals.rows[index];
        let cell = local.cell().then_some(local.id);
        if let Some((location, ty)) = self.local_value(CaptureOwner::Instance(body), index)
            && !self.plans.variables.storage.contains_key(&location)
            && let Some(storage) = self.value_storage(ty, cell, local.flags)
        {
            self.plans.variables.storage.insert(location, storage);
        }
    }

    pub(super) fn record_binding(
        &mut self,
        body: InstanceId,
        index: LocalIdx,
        binding: Binding<'_>,
    ) -> Result<()> {
        let Some((location, ty)) = self.local_value(CaptureOwner::Instance(body), index) else {
            perry_wit_diagnostics::bail_internal!(
                "local {} has no location",
                self.index.locals.rows[index].id
            );
        };
        let storage = self.binding_storage(body, index, binding, (location, ty))?;
        self.plans.variables.storage.insert(location, storage);
        Ok(())
    }

    fn binding_storage(
        &self,
        inst_id: InstanceId,
        index: LocalIdx,
        binding: Binding<'_>,
        (location, resolved): (LocId, Ty),
    ) -> Result<Storage> {
        let local = self.index.locals.rows[index];
        let id = local.id;
        let inst = &self.solved.instances[inst_id];
        if let Binding::Parameter(param) = binding
            && !inst.is_witness
            && self.index.parameter_use(inst.template, param)
                == crate::engine::boundary::ParameterUse::Unused
        {
            return Ok(Storage::UnusedArgument);
        }
        let cell = local.cell().then_some(id);
        if let Some(storage) = self.value_storage(resolved, cell, local.flags) {
            return Ok(storage);
        }
        let declared = self.solved.declared.get(&location);
        let declared = Storage::local(declared.copied().unwrap_or(Ty::OPEN), cell);
        let name = match binding {
            Binding::Parameter(param) => {
                if !inst.is_witness && local.implicit_parameter() {
                    let view = self.index.view(inst.template);
                    let err=diag!(codes::MISSING_TYPE_ANNOTATION, "cannot infer the type of parameter '{}' of '{}'", param.name, view.display_name(self.locations))
                    .with_help("Add a concrete type annotation to this binding, parameter, or function return.");
                    return Err(self.attach_inst_chain(self.annotate_local(err, id), inst_id));
                }
                return Ok(declared);
            }
            Binding::Local(name) => name,
        };
        match self.types.layout(resolved) {
            Some(Layout::Array(_)) => {
                let err = diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "an empty array literal needs a declared element type"
                )
                .with_help(format!(
                    "Add a concrete element type annotation to '{name}'."
                ));
                let err = self.annotate_local(err, id);
                Err(self.attach_inst_chain(err, inst_id))
            }
            _ => Ok(declared),
        }
    }
}
