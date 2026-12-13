//! Local storage and statement contexts for each solved instance.
use super::*;
use crate::engine::{Storage, boundary::Binding, types::LocalIdx};

impl Storage {
    fn local(ty: Ty, init: Option<crate::engine::CellInit>) -> Self {
        match init {
            Some(init) => Self::Boxed { ty, init },
            None => Self::Value(ty),
        }
    }
}

impl<'h> InstancePlanner<'h, '_, '_> {
    pub(super) fn value_storage(
        &self,
        ty: Ty,
        init: Option<crate::engine::CellInit>,
        flags: LocalFlags,
    ) -> Option<Storage> {
        if let Some(ident) = self
            .types
            .erased_function(ty, &self.solved.escaping_env_templates)
        {
            return Some(Storage::ErasedFunction(
                flags
                    .contains(LocalFlags::PARAM)
                    .then(|| self.index.view(ident.template).func_id),
            ));
        }
        if !self.is_resolved(ty)
            && !matches!(
                self.types.kind(ty),
                TyKind::Cell {
                    kind: CellKind::Dict,
                    ..
                }
            )
        {
            return None;
        }
        Some(Storage::local(ty, init))
    }

    pub(super) fn binding_storage(
        &self,
        inst_id: InstanceId,
        index: LocalIdx,
        binding: Binding<'_>,
    ) -> Result<Option<Storage>> {
        let local = self.index.locals.rows[index];
        let id = local.id;
        let inst = &self.solved.instances[inst_id];
        if let Binding::Parameter(param) = binding
            && !inst.is_witness
            && self.index.parameter_use(inst.template, param)
                == crate::engine::boundary::ParameterUse::Unused
        {
            return Ok(Some(Storage::UnusedArgument));
        }
        let loc = self.local_location(CaptureOwner::Instance(inst_id), index);
        let resolved = loc.map(|loc| self.solved.locations[loc]);
        let init = self.cell_init(index);
        if let Some(storage) = resolved.and_then(|ty| self.value_storage(ty, init, local.flags)) {
            return Ok(Some(storage));
        }
        let name = match binding {
            Binding::Parameter(param) => {
                if !inst.is_witness && local.flags.implicit_parameter(param) {
                    let view = self.index.view(inst.template);
                    let err=diag!(codes::MISSING_TYPE_ANNOTATION, "cannot infer the type of parameter '{}' of '{}'", param.name, view.display_name(self.locations))
                    .with_help("Add a concrete type annotation to this binding, parameter, or function return.");
                    return Err(self.attach_inst_chain(self.annotate_local(err, id), inst_id));
                }
                return Ok(Some(Storage::local(local.declared, init)));
            }
            Binding::Local(name) => name,
        };
        match resolved {
            Some(t)
                if let TyKind::Cell { loc, kind } = self.types.kind(t)
                    && kind.is_array() =>
            {
                let mut err = diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "an empty array literal needs a declared element type"
                )
                .with_help(format!(
                    "Add a concrete element type annotation to '{name}'."
                ));
                if self.solved.self_nested_locs.contains(loc.index()) {
                    err = err.with_note("its inferred element type nests itself");
                }
                let err = self.annotate_local(err, id);
                Err(self.attach_inst_chain(err, inst_id))
            }
            Some(Ty::OPEN)
                if !local.flags.is_explicit()
                    && loc
                        .is_some_and(|loc| self.solved.self_nested_locs.contains(loc.index())) =>
            {
                let err = diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "cannot infer type of '{name}': inferred type nests itself"
                )
                .with_help("Add a concrete type annotation to this binding.");
                let err = self.annotate_local(err, id);
                Err(self.attach_inst_chain(err, inst_id))
            }
            _ => Ok(init.map(|init| Storage::Boxed {
                ty: local.declared,
                init,
            })),
        }
    }
}
