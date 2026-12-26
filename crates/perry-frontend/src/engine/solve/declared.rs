//! The types that the source writes, under the type arguments of each instance.
use super::*;
use perry_hir::types::TypeParam;

/// The type arguments of a body by the names of their parameters, the innermost first.
pub(super) type Arguments<'h> = std::rc::Rc<[(&'h str, Ty)]>;

impl<'h> Solver<'h, '_> {
    pub(super) fn written_in(&mut self, arguments: &Arguments<'h>, ty: &'h HirType) -> Ty {
        self.interpret(arguments, Ty::DYNAMIC, ty)
    }

    pub(super) fn written(&mut self, body: impl Into<Option<InstanceId>>, ty: &'h HirType) -> Ty {
        let arguments = self.arguments_in(body.into());
        self.written_in(&arguments, ty)
    }

    fn arguments_in(&self, body: Option<InstanceId>) -> Arguments<'h> {
        body.map_or_else(Default::default, |id| self.type_bindings[id].clone())
    }

    /// The type that the declaration of `local` gives to it. Values decide a type that HIR
    /// infers as unknown.
    pub(super) fn declared_in(&mut self, arguments: &Arguments<'h>, local: LocalIdx) -> Ty {
        let row = self.index.locals.rows[local];
        if !row.annotated() {
            return self.interpret(arguments, Ty::OPEN, row.written);
        }
        let ty = self.written_in(arguments, row.written);
        if row.flags.is_explicit() && !row.flags.contains(LocalFlags::PARAM) {
            self.types.local_annotation(ty)
        } else {
            ty
        }
    }

    pub(super) fn declared_local(
        &mut self,
        body: impl Into<Option<InstanceId>>,
        local: LocalIdx,
    ) -> Ty {
        let arguments = self.arguments_in(body.into());
        self.declared_in(&arguments, local)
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

    pub(super) fn class_arguments(&self, class: ClassInstId) -> Vec<(&'h str, Ty)> {
        let ClassInst { class, args, .. } = self.class_insts[class];
        let parameters = &self.index.class(class).declaration.type_params;
        self.type_arguments(parameters, args).collect()
    }

    /// Records a receiver that can be `null` though no declaration says so.
    pub(super) fn note_receiver(&mut self, body: InstanceId, expr: &Expr, ty: Ty) {
        let Some(site) = self.index.expressions.index(expr) else {
            return;
        };
        let (_, absence) = self.types.strip_nullish(ty);
        if self.index.receivers.contains(site.index())
            && absence.is_some_and(|states| states.admits(perry_mir::Absent::Null))
            && !self.present_receivers.contains(site.index())
            && !self.library_result(body, site, expr)
            && !self.annotated_type(body, expr).is_some_and(|declared| {
                !matches!(declared, Ty::DYNAMIC | Ty::OPEN)
                    && self.types.may_be_absent(declared, Absence::Null)
            })
        {
            self.present_receivers.insert(site.index());
        }
    }

    /// Whether `expr` calls a built-in method of a value without slots. Such a method returns
    /// no value of the program, so that the library declares its result.
    fn library_result(
        &mut self,
        body: InstanceId,
        site: crate::engine::types::ExprIdx,
        expr: &Expr,
    ) -> bool {
        let resolution = (self.inst_sites[body].get(site)).and_then(|entry| entry.resolution);
        let library = match resolution {
            Some(SiteResolution::ResolvedIntrinsic(_)) => true,
            Some(SiteResolution::Call(target)) => matches!(target.callee(),
                Some(FunctionTarget::Direct(id)) if self.index.in_runtime(self.instances[id].template)),
            _ => false,
        };
        library
            && matches!(expr, Expr::Call { callee, .. }
            if hir_compat::member(callee).is_some_and(|(object, _)| {
                let object = self.operand(object).ty;
                object != Ty::DYNAMIC && self.types.layout(object).is_none()
            }))
    }

    /// The type that a declaration gives to the value of `expr`.
    fn annotated_type(&mut self, body: InstanceId, expr: &Expr) -> Option<Ty> {
        if let Expr::LocalGet(id) = expr {
            let row = self.index.locals.rows[self.index.local_idx(*id)?];
            return match row.source {
                Some(source) => self.annotated_type(body, source),
                None if self.names_no_layout(row.written, 0) => None,
                None => Some(self.written(body, row.written)),
            };
        }
        if let Expr::Call { callee, .. } = expr {
            if let Expr::FuncRef(id) = callee.as_ref() {
                let view = self.index.view(self.index.template_of_func(*id)?);
                return (view.explicit_return).then(|| self.written(None, view.result));
            }
            let callee = self.annotated_type(body, callee)?;
            return match self.types.layout(callee) {
                Some(Layout::Function(Callee::Declared { result, .. })) => Some(result),
                _ => None,
            };
        }
        let (object, key) = hir_compat::member(expr)?;
        let object = self.annotated_type(body, object)?;
        let object = self.declared_type(object);
        match key {
            hir_compat::MemberKey::Named(name, _) => {
                builtins::property_type(self.types, object, name)
            }
            hir_compat::MemberKey::Computed(index, _) => {
                let position = hir_compat::tuple_position(index);
                builtins::index_type(self.types, object, position)
            }
        }
    }

    /// The declared types of the bindings that no value reached.
    pub(super) fn unreached_slots(&mut self, live: &BitSet) -> HashMap<LocId, Ty> {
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
