//! Function identities, erased dispatch members, and callback type contracts.
use super::*;

impl TypeTable {
    pub(crate) fn is_zero_sized_func(&self, ty: Ty, capture_free: &BitSet) -> bool {
        matches!(
            self.kind(ty),
            TyKind::Func(id) if id.capture_owner.is_none() && capture_free.contains(id.template.index())
        )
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

    pub(crate) fn is_tagged_func_union(
        &self,
        ty: Ty,
        capture_free: &BitSet,
        escaping_env: &BitSet,
    ) -> bool {
        let TyKind::Union(span) = self.kind(ty) else {
            return false;
        };
        let members = self.ty_slice(span);
        let mut func_count = 0usize;
        for &m in members {
            if matches!(m, Ty::NULL | Ty::VOID) {
                continue;
            }
            if self.is_zero_sized_func(m, capture_free)
                || matches!(self.kind(m), TyKind::Func(id) if escaping_env.contains(id.template.index()))
            {
                func_count += 1;
            } else {
                return false;
            }
        }
        func_count >= 1
    }

    pub(crate) fn func_dispatch_members(
        &self,
        ty: Ty,
        allow_nullish_single: bool,
    ) -> Option<Vec<FuncIdentity>> {
        let TyKind::Union(span) = self.kind(ty) else {
            return None;
        };
        let members = self.ty_slice(span);
        let mut out = Vec::with_capacity(members.len());
        let mut has_nullish = false;
        for &m in members {
            if matches!(m, Ty::NULL | Ty::VOID) {
                has_nullish = true;
            } else if let TyKind::Func(id) = self.kind(m) {
                out.push(id);
            } else {
                return None;
            }
        }
        (out.len() >= 2 || (allow_nullish_single && has_nullish && out.len() == 1)).then_some(out)
    }

    pub(in crate::engine) fn alternatives<'t>(&'t self, ty: &'t Ty) -> &'t [Ty] {
        match self.kind(*ty) {
            TyKind::Union(span) => self.ty_slice(span),
            _ => std::slice::from_ref(ty),
        }
    }

    pub(crate) fn func_members<'t>(
        &'t self,
        ty: &'t Ty,
    ) -> impl Iterator<Item = FuncIdentity> + Clone + 't {
        self.alternatives(ty)
            .iter()
            .filter_map(|&member| match self.kind(member) {
                TyKind::Func(identity) => Some(identity),
                _ => None,
            })
    }

    pub(crate) fn has_func(&self, ty: Ty) -> bool {
        self.func_members(&ty).next().is_some()
    }

    /// Whether the annotation `ty` admits a function anywhere in it: it has no layout of its
    /// own, as the functions a binding holds decide that.
    pub(crate) fn annotates_function(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Signature { .. })
            || self.any_child(ty, &mut |child| self.annotates_function(child))
    }

    /// Whether `ty` is a set of function identities, possibly absent.
    pub(crate) fn is_function_set(&self, ty: Ty) -> bool {
        self.has_func(ty)
            && self.alternatives(&ty).iter().all(|&member| {
                matches!(
                    self.kind(member),
                    TyKind::Func(_) | TyKind::Null | TyKind::Void
                )
            })
    }

    pub(in crate::engine) fn accepts(&self, expected: Ty, actual: Ty) -> bool {
        self.accepts_with_storage(expected, actual, |_| None)
    }

    /// Compare a callback contract with its inferred result, following solved array and promise cells.
    pub(in crate::engine) fn accepts_with_storage(
        &self,
        expected: Ty,
        actual: Ty,
        read: impl Fn(LocId) -> Option<Ty> + Copy,
    ) -> bool {
        if expected == actual || actual == Ty::NEVER || expected == Ty::DYNAMIC {
            return true;
        }
        if let TyKind::Union(s) = self.kind(actual) {
            return self
                .ty_slice(s)
                .iter()
                .all(|&m| self.accepts_with_storage(expected, m, read));
        }
        if let TyKind::Union(s) = self.kind(expected) {
            return self
                .ty_slice(s)
                .iter()
                .any(|&m| self.accepts_with_storage(m, actual, read));
        }
        match (self.kind(expected), self.kind(actual)) {
            (TyKind::Array(wanted), TyKind::Array(element))
            | (TyKind::Promise(wanted, _), TyKind::Promise(element, _)) => {
                self.accepts_with_storage(wanted, element, read)
            }
            (TyKind::Array(wanted), TyKind::Cell { loc, kind }) if kind.is_array() => {
                read(loc).is_some_and(|element| self.accepts_with_storage(wanted, element, read))
            }
            (
                TyKind::Promise(wanted, _),
                TyKind::Cell {
                    loc,
                    kind: CellKind::Promise,
                },
            ) => read(loc).is_some_and(|element| {
                self.accepts_with_storage(
                    wanted,
                    if element == Ty::BOTTOM {
                        Ty::VOID
                    } else {
                        element
                    },
                    read,
                )
            }),
            (TyKind::Number, TyKind::Int32) | (TyKind::String, TyKind::Literal(_)) => true,
            _ => false,
        }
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
