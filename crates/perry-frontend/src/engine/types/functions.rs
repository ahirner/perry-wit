//! Function identities, erased dispatch members, and callback type contracts.
use super::*;

/// The members of a value that a declaration has to accept. TypeScript also narrows a value by
/// casts and guards that the solver does not follow.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::engine) enum Fitting {
    Every,
    Any,
}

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
        match self.layout(ty) {
            Some(Layout::Function(Callee::Body(id)))
                if !escaping_env.contains(id.template.index()) =>
            {
                Some(id)
            }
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
            .alternatives(ty)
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

    pub(in crate::engine) fn function_choices(&self, ty: Ty) -> Option<Vec<FuncIdentity>> {
        self.functions(ty, Some).map(|(choices, _)| choices)
    }

    pub(in crate::engine) fn common<T: Copy + Eq>(
        &self,
        ty: Ty,
        project: impl Fn(TyKind) -> Option<T>,
    ) -> Option<T> {
        known(&mut self.alternatives(ty).iter().map(|&t| project(self.kind(t))))
    }

    pub(crate) fn func_members<'t>(
        &'t self,
        ty: Ty,
    ) -> impl Iterator<Item = FuncIdentity> + Clone + 't {
        self.alternatives(ty)
            .iter()
            .filter_map(|&member| self.kind(member).function())
    }

    pub(crate) fn has_func(&self, ty: Ty) -> bool {
        self.func_members(ty).next().is_some()
    }

    pub(in crate::engine) fn may_call(&self, ty: Ty) -> bool {
        self.alternatives(ty).iter().any(|&item| {
            matches!(
                self.kind(item),
                TyKind::Layout(Layout::Function(Callee::Body(_) | Callee::Declared { .. }))
                    | TyKind::Dynamic
                    | TyKind::Open
                    | TyKind::BoxedReason
                    | TyKind::Caught(_)
            )
        })
    }

    /// Whether the annotation `ty` admits a function anywhere in it: it has no layout of its
    /// own, as the functions a binding holds decide that.
    pub(crate) fn annotates_function(&self, ty: Ty) -> bool {
        let form = self.form(ty);
        matches!(
            form,
            TyKind::Layout(Layout::Function(Callee::Declared { .. }))
        ) || Self::stores_children(form)
            && (self.children(form)).any(|child| self.annotates_function(child))
    }

    /// Whether `ty` is a set of function identities, possibly absent.
    pub(crate) fn is_function_set(&self, ty: Ty) -> bool {
        self.functions::<_, ()>(ty, |_| Some(())).is_some()
    }

    pub(in crate::engine) fn accepts(
        &mut self,
        expected: Ty,
        actual: Ty,
        fitting: Fitting,
    ) -> bool {
        self.accepts_in(expected, actual, fitting, &mut Vec::new())
    }

    fn declaration(&self, ty: Ty) -> Ty {
        match self.annotation(ty) {
            Ty::OPEN => self.integer_domain(ty).map_or(ty, Ty::integer_value),
            declared => declared,
        }
    }

    fn accepts_in(
        &mut self,
        mut expected: Ty,
        actual: Ty,
        fitting: Fitting,
        visiting: &mut Vec<(Ty, Ty)>,
    ) -> bool {
        if matches!(expected, Ty::OPEN | Ty::DYNAMIC)
            || matches!(actual, Ty::NEVER | Ty::DYNAMIC)
            || self.declared(expected) == Some(self.canonical(actual))
        {
            return true;
        }
        let pair = (self.canonical(expected), self.canonical(actual));
        if visiting.contains(&pair) {
            return true;
        }
        visiting.push(pair);
        expected = self.declaration(expected);
        let value = self
            .integer_domain(actual)
            .map_or(actual, Ty::integer_value);
        if value != actual {
            return self.accepts_in(expected, value, fitting, visiting);
        }
        let mut accepts =
            |types: &mut Self, wanted, value| types.accepts_in(wanted, value, fitting, visiting);
        match (self.kind(expected), self.kind(actual)) {
            (wanted, kind) if wanted == kind => true,
            (_, TyKind::Union(items)) if fitting == Fitting::Any => self
                .items(items)
                .any(|item| accepts(self, expected, self[item])),
            (_, TyKind::Union(items)) => self
                .items(items)
                .all(|item| accepts(self, expected, self[item])),
            (TyKind::Union(items), _) => self
                .items(items)
                .any(|item| accepts(self, self[item], actual)),
            (wanted, kind) if wanted.scalar().is_some() && wanted.scalar() == kind.scalar() => {
                self.join(expected, actual) == self.canonical(expected)
            }
            (TyKind::Layout(Layout::Record(required)), TyKind::Layout(Layout::Record(props))) => {
                let mut fields = ChildPairs::fields(required, props);
                while let Some((field, value)) = fields.next_left(self) {
                    let fits = match value {
                        Some(value) if field.optional => {
                            let wanted =
                                self.with_absences(field.ty, perry_mir::Absence::Undefined);
                            accepts(self, wanted, value.ty)
                        }
                        Some(value) => !value.optional && accepts(self, field.ty, value.ty),
                        None => field.optional,
                    };
                    if !fits {
                        return false;
                    }
                }
                true
            }
            (TyKind::Layout(Layout::Record(required)), TyKind::Layout(Layout::Dictionary(_))) => {
                self.object_slice(required)
                    .iter()
                    .all(|field| field.optional)
            }
            (TyKind::Layout(Layout::Dictionary(wanted)), TyKind::Layout(Layout::Record(props))) => {
                let values: Vec<_> = (self.object_slice(props).iter())
                    .map(|field| field.ty)
                    .collect();
                (values.into_iter()).all(|value| accepts(self, wanted, value))
            }
            (
                TyKind::Layout(Layout::Dictionary(wanted)),
                TyKind::Layout(Layout::Dictionary(item)),
            ) => accepts(self, wanted, item),
            (
                wanted @ TyKind::Layout(Layout::Collection { class, .. }),
                kind @ TyKind::Layout(Layout::Collection { class: other, .. }),
            ) if class == other => self.accepts_slots(wanted, kind, accepts),
            (
                wanted @ TyKind::Layout(Layout::Array(_)),
                kind @ TyKind::Layout(Layout::Array(_)),
            )
            | (
                wanted @ TyKind::Layout(Layout::Tuple(_)),
                kind @ TyKind::Layout(Layout::Tuple(_)),
            ) => self.accepts_slots(wanted, kind, accepts),
            (
                TyKind::Layout(Layout::Promise(wanted, _)),
                TyKind::Layout(Layout::Promise(Ty::BOTTOM, _)),
            ) => accepts(self, wanted, Ty::VOID),
            (
                TyKind::Layout(Layout::Promise(wanted, _)),
                TyKind::Layout(Layout::Promise(value, _)),
            ) => accepts(self, wanted, value),
            _ => false,
        }
    }

    fn accepts_slots(
        &mut self,
        wanted: TyKind,
        kind: TyKind,
        mut accepts: impl FnMut(&mut Self, Ty, Ty) -> bool,
    ) -> bool {
        let [wanted, given] = [wanted, kind].map(|kind| self.children(kind).collect::<Vec<_>>());
        wanted.len() == given.len()
            && (wanted.into_iter().zip(given)).all(|(wanted, slot)| accepts(self, wanted, slot))
    }

    pub(crate) fn contains_func_template(
        &self,
        ty: Ty,
        target: TemplateId,
        exclude_owner: Option<CaptureOwner>,
    ) -> bool {
        self.holds(ty, &mut |types, ty| {
            matches!(types.callee(ty), Some(Callee::Body(id)) if id.template == target && exclude_owner != Some(id.capture_owner))
        })
    }
}
