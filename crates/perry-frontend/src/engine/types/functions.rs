//! Function identities, erased dispatch members, and callback type contracts.
use super::*;

impl FuncIdentity {
    pub(in crate::engine) fn zero_sized(self, capture_free: &BitSet) -> bool {
        self.capture_owner.is_none() && capture_free.contains(self.template.index())
    }
}

impl TypeTable {
    pub(crate) fn is_zero_sized_func(&self, ty: Ty, capture_free: &BitSet) -> bool {
        self.kind(ty)
            .function()
            .is_some_and(|id| id.zero_sized(capture_free))
    }

    pub(crate) fn runtime_arguments<'a>(
        &'a self,
        tuple: Ty,
        escaping: &'a BitSet,
    ) -> impl Iterator<Item = (usize, Ty)> + Clone + 'a {
        self.tuple_slice(tuple)
            .iter()
            .copied()
            .enumerate()
            .filter(|&(_, ty)| self.erased_function(ty, escaping).is_none())
    }

    pub(in crate::engine) fn erased_function(
        &self,
        ty: Ty,
        escaping_env: &BitSet,
    ) -> Option<FuncIdentity> {
        match self.kind(ty) {
            TyKind::Func(id) if !escaping_env.contains(id.template.index()) => Some(id),
            _ => None,
        }
    }

    /// Every present arm must be callable. Absence alone supplies no callee.
    pub(crate) fn functions<T, R: FromIterator<T>>(
        &self,
        ty: Ty,
        project: impl Fn(FuncIdentity) -> Option<T>,
    ) -> Option<(R, Option<Absence>)> {
        let mut absent = None;
        let mut present = self
            .alternatives(&ty)
            .iter()
            .copied()
            .filter(Ty::excluding(Absence::Both, &mut absent))
            .peekable();
        present.peek()?;
        let choices = present
            .map(|member| project(self.kind(member).function()?))
            .collect::<Option<_>>()?;
        Some((choices, absent))
    }

    pub(crate) fn is_tagged_func_union(
        &self,
        ty: Ty,
        capture_free: &BitSet,
        escaping_env: &BitSet,
    ) -> bool {
        matches!(self.kind(ty), TyKind::Union(_))
            && self
                .functions::<_, ()>(ty, |id| {
                    (id.zero_sized(capture_free) || escaping_env.contains(id.template.index()))
                        .then_some(())
                })
                .is_some()
    }

    pub(in crate::engine) fn function_choices(&self, ty: Ty) -> Option<Vec<FuncIdentity>> {
        self.functions(ty, Some).map(|(choices, _)| choices)
    }

    pub(in crate::engine) fn common<T: Copy + Eq>(
        &self,
        ty: Ty,
        project: impl Fn(TyKind) -> Option<T>,
    ) -> Option<T> {
        known(
            &mut self
                .alternatives(&ty)
                .iter()
                .map(|&t| project(self.kind(t))),
        )
    }

    pub(crate) fn func_members<'t>(
        &'t self,
        ty: &'t Ty,
    ) -> impl Iterator<Item = FuncIdentity> + Clone + 't {
        self.alternatives(ty)
            .iter()
            .filter_map(|&member| self.kind(member).function())
    }

    pub(crate) fn has_func(&self, ty: Ty) -> bool {
        self.func_members(&ty).next().is_some()
    }

    pub(in crate::engine) fn may_call(&self, ty: Ty) -> bool {
        self.alternatives(&ty).iter().any(|&item| {
            matches!(
                self.kind(item),
                TyKind::Func(_) | TyKind::Signature { .. } | TyKind::Dynamic | TyKind::Open
            )
        })
    }

    /// Whether `ty` contains a function identity anywhere in its structure.
    pub(crate) fn contains_func(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Func(_))
            || self.any_child(ty, &mut |child| self.contains_func(child))
    }

    /// Whether the annotation `ty` admits a function anywhere in it: it has no layout of its
    /// own, as the functions a binding holds decide that.
    pub(crate) fn annotates_function(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Signature { .. })
            || self.any_child(ty, &mut |child| self.annotates_function(child))
    }

    /// Whether `ty` is a set of function identities, possibly absent.
    pub(crate) fn is_function_set(&self, ty: Ty) -> bool {
        self.functions::<_, ()>(ty, |_| Some(())).is_some()
    }

    pub(crate) fn contains_func_template(
        &self,
        ty: Ty,
        target: TemplateId,
        exclude_owner: Option<CaptureOwner>,
    ) -> bool {
        self.any_descendant(ty, &mut BitSet::default(), &|ty| {
            matches!(self.kind(ty), TyKind::Func(id) if id.template == target && exclude_owner != Some(id.capture_owner))
        })
    }
}
