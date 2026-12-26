//! The types that the source writes, under the type arguments of each instance.
use super::*;
use perry_hir::types::TypeParam;

/// The type arguments of a body by the names of their parameters, the innermost first.
pub(super) type Arguments<'h> = Vec<(&'h str, Ty)>;

impl<'h> Solver<'h, '_> {
    pub(super) fn written_in(&mut self, arguments: &[(&'h str, Ty)], ty: &HirType) -> Ty {
        let names = shapes::Names::new(self.ctx, self.decls, arguments);
        self.types.written(names, ty)
    }

    pub(super) fn written(&mut self, body: impl Into<Option<InstanceId>>, ty: &HirType) -> Ty {
        let arguments: &[_] = body.into().map_or(&[], |id| &self.type_bindings[id]);
        let names = shapes::Names::new(self.ctx, self.decls, arguments);
        self.types.written(names, ty)
    }

    pub(super) fn declared_in(&mut self, arguments: &[(&'h str, Ty)], local: LocalIdx) -> Ty {
        let names = shapes::Names::new(self.ctx, self.decls, arguments);
        self.index.locals.rows[local].declared(self.types, names)
    }

    pub(super) fn declared_local(
        &mut self,
        body: impl Into<Option<InstanceId>>,
        local: LocalIdx,
    ) -> Ty {
        let arguments: &[_] = body.into().map_or(&[], |id| &self.type_bindings[id]);
        let names = shapes::Names::new(self.ctx, self.decls, arguments);
        self.index.locals.rows[local].declared(self.types, names)
    }

    pub(super) fn type_arguments(
        &self,
        parameters: &'h [TypeParam],
        arguments: Ty,
    ) -> impl Iterator<Item = (&'h str, Ty)> {
        let arguments = self.types.tuple_slice(arguments);
        (parameters.iter().enumerate()).map(|(position, parameter)| {
            let argument = arguments.get(position).copied().unwrap_or(Ty::OPEN);
            (parameter.name.as_str(), argument)
        })
    }

    pub(super) fn class_arguments(&self, class: ClassInstId) -> Arguments<'h> {
        let ClassInst { class, args, .. } = self.class_insts[class];
        let parameters = &self.index.class(class).declaration.type_params;
        self.type_arguments(parameters, args).collect()
    }

    /// Records a receiver whose declared type has no `null`, though other code can store one.
    pub(super) fn note_receiver(&mut self, body: InstanceId, expr: &Expr, ty: Ty) {
        let Some(site) = self.index.expressions.index(expr) else {
            return;
        };
        let (_, absence) = self.types.strip_nullish(ty);
        if self.index.receivers.contains(site.index())
            && absence.is_some_and(|states| states.admits(perry_mir::Absent::Null))
            && !self.present_receivers.contains(site.index())
            && let Some(declared) = self.annotated_type(body, expr)
            && (declared == Ty::DYNAMIC || !self.types.may_be_absent(declared, Absence::Null))
        {
            self.present_receivers.insert(site.index());
        }
    }

    fn annotated_type(&mut self, body: InstanceId, expr: &Expr) -> Option<Ty> {
        if let Expr::LocalGet(id) = expr {
            let local = self.index.local_idx(*id)?;
            let row = self.index.locals.rows[local];
            if row.declared_dynamic() {
                return Some(Ty::DYNAMIC);
            }
            if let Some(source) = row.source {
                return self.annotated_type(body, source);
            }
            let declared = self.written(body, row.written);
            return (declared != Ty::OPEN).then_some(declared);
        }
        if let Expr::Call { callee, .. } = expr {
            if let Expr::FuncRef(id) = callee.as_ref() {
                let view = self.index.view(self.index.template_of_func(*id)?);
                return (view.explicit_return).then(|| self.written(None, view.result));
            }
            let callee = self.annotated_type(body, callee)?;
            return match self.types.kind(callee) {
                TyKind::Signature { result, .. } => Some(result),
                _ => None,
            };
        }
        let (object, key) = hir_compat::member(expr)?;
        let object = self.annotated_type(body, object)?;
        let member = match key {
            hir_compat::MemberKey::Named(name, _) => {
                builtins::property_type(self.ctx, self.decls, self.types, object, name)
            }
            hir_compat::MemberKey::Computed(index, _) => {
                let position = hir_compat::tuple_position(index);
                builtins::index_type(self.ctx, self.decls, self.types, object, position)
            }
        }?;
        Some(if member == Ty::OPEN {
            Ty::DYNAMIC
        } else {
            member
        })
    }

    /// The declared types of the bindings that no value reached.
    pub(super) fn unreached_bindings(&mut self, live: &BitSet) -> HashMap<LocId, Ty> {
        let mut declared = HashMap::default();
        for body in self.instances.ids().filter(|id| live.contains(id.index())) {
            for &(local, _) in self.index.bindings(self.instances[body].template) {
                if let Some(slot) = self.local_location(body, local)
                    && self.types.is_unsettled(self.held(slot))
                {
                    let written = self.index.locals.rows[local].written;
                    declared.insert(slot, self.written(body, written));
                }
            }
        }
        declared
    }
}
