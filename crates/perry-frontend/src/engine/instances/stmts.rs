//! Local storage and statement contexts for each solved instance.
use super::*;
use crate::engine::{Storage, types::LocalIdx};

impl<'h> InstancePlanner<'h, '_, '_> {
    pub(super) fn prepare_bindings(
        &mut self,
        owner: InstanceId,
        mut rows: Vec<(LocalIdx, Storage)>,
    ) -> Result<()> {
        for binding in self
            .index
            .bindings(self.solved.state.instances[owner].template)
        {
            if let Some(storage) = self.local_storage(owner, binding)? {
                rows.push((binding.local, storage));
            }
        }
        rows.reverse();
        rows.sort_by_key(|row| row.0);
        rows.dedup_by_key(|row| row.0);
        self.plans.frames[owner] = self.plans.locals.extend(rows);
        Ok(())
    }

    fn local_storage(
        &self,
        inst_id: InstanceId,
        binding: &crate::engine::boundary::SourceLocal<'_>,
    ) -> Result<Option<Storage>> {
        let local = self.index.locals.rows[binding.local];
        let id = local.id;
        let name = binding.name;
        let loc = self.solved.local_location(
            &self.index.locals,
            CaptureOwner::Instance(inst_id),
            binding.local,
        );
        let resolved = loc.map(|loc| self.solved.state.facts[loc]);
        let is_inferred = !local.flags.is_explicit();
        let solved = match resolved {
            // A function declaration boxed at its creation holds a dynamic value.
            Some(Ty::DYNAMIC) => Some(Ty::DYNAMIC),
            Some(t)
                if let TyKind::Func(identity) = self.types.kind(t)
                    && !self.is_env_template(identity.template) =>
            {
                return Ok(Some(Storage::ErasedFunction(None)));
            }
            Some(t)
                if self.is_resolved(t)
                    && (is_inferred
                        || matches!(local.declared, Ty::OPEN | Ty::DYNAMIC)
                        || self.types.has_type_parameter(local.declared)
                        || matches!(
                            self.types.kind(local.declared),
                            TyKind::Array(Ty::OPEN | Ty::DYNAMIC)
                        )
                        || matches!(self.types.kind(t), TyKind::ClassInst(_))) =>
            {
                Some(t)
            }
            Some(t)
                if matches!(
                    self.types.kind(t),
                    TyKind::Cell {
                        kind: CellKind::Dict,
                        ..
                    }
                ) =>
            {
                Some(t)
            }
            Some(t)
                if let TyKind::Cell { loc, kind } = self.types.kind(t)
                    && kind.is_array()
                    && !self.is_resolved(t) =>
            {
                let mut err = diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "an empty array literal needs a declared element type"
                )
                .with_help(format!(
                    "Add a concrete element type annotation to '{name}'."
                ));
                if self.solved.state.facts.self_nested.contains(loc.index()) {
                    err = err.with_note("its inferred element type nests itself");
                }
                let err = self.annotate_local(err, id);
                return Err(self.attach_inst_chain(err, inst_id));
            }
            Some(Ty::OPEN)
                if is_inferred
                    && loc.is_some_and(|loc| {
                        self.solved.state.facts.self_nested.contains(loc.index())
                    }) =>
            {
                let err = diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "cannot infer type of '{name}': inferred type nests itself"
                )
                .with_help("Add a concrete type annotation to this binding.");
                let err = self.annotate_local(err, id);
                return Err(self.attach_inst_chain(err, inst_id));
            }
            _ => None,
        };
        Ok(match self.cell_init(binding.local) {
            Some(init) => Some(Storage::Boxed {
                ty: solved.unwrap_or(local.declared),
                init,
            }),
            None => solved.map(Storage::Value),
        })
    }
}
