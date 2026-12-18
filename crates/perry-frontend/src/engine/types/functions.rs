//! Function identities, erased dispatch members, and callback type contracts.
use super::*;

enum Use<'a> {
    Result(&'a dyn Fn(LocId) -> Option<Ty>),
    Storage,
}

struct Structure<'a, 'h> {
    ctx: &'a Context,
    decls: &'a shapes::Declarations<'h>,
    usage: Use<'a>,
}

impl Structure<'_, '_> {
    fn storage(&self, loc: LocId) -> Option<Ty> {
        match self.usage {
            Use::Result(read) => read(loc),
            Use::Storage => None,
        }
    }

    fn resolve(&self, types: &mut TypeTable, ty: Ty) -> Ty {
        shapes::generics::Resolver::new(self.ctx, self.decls, types)
            .plain(ty)
            .unwrap_or(ty)
    }
}

impl FuncIdentity {
    fn zero_sized(self, capture_free: &BitSet) -> bool {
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

    pub(crate) fn alternatives<'t>(&'t self, ty: &'t Ty) -> &'t [Ty] {
        match self.kind(*ty) {
            TyKind::Union(span) => self.ty_slice(span),
            _ => std::slice::from_ref(ty),
        }
    }

    pub(crate) fn covers_alternatives(&self, wide: Ty, narrow: Ty) -> bool {
        algebra::covers(self, wide, narrow)
    }

    pub(in crate::engine) fn common<T: PartialEq>(
        &self,
        ty: Ty,
        mut project: impl FnMut(TyKind) -> Option<T>,
    ) -> Option<T> {
        let (&first, rest) = self.alternatives(&ty).split_first()?;
        let answer = project(self.kind(first))?;
        rest.iter()
            .all(|&item| project(self.kind(item)).as_ref() == Some(&answer))
            .then_some(answer)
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

    /// Whether the annotation `ty` fixes the layout of what it binds. Values decide the layout
    /// under an open annotation, such as `any`, `object` or `{}`, and one that admits a function.
    pub(in crate::engine) fn fixes_layout(&self, ty: Ty) -> bool {
        !self.is_open(ty) && !self.annotates_function(ty)
    }

    /// Whether `ty` is a set of function identities, possibly absent.
    pub(crate) fn is_function_set(&self, ty: Ty) -> bool {
        self.functions::<_, ()>(ty, |_| Some(())).is_some()
    }

    pub(in crate::engine) fn accepts(&mut self, expected: Ty, actual: Ty) -> bool {
        self.accepts_in(expected, actual, None, &mut Vec::new())
    }

    pub(in crate::engine) fn accepts_result(
        &mut self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
        expected: Ty,
        actual: Ty,
        storage: impl Fn(LocId) -> Option<Ty>,
    ) -> bool {
        let context = Structure {
            ctx,
            decls,
            usage: Use::Result(&storage),
        };
        self.accepts_in(expected, actual, Some(&context), &mut Vec::new())
    }

    /// Two views of a stored record must keep the same slots. A result can
    /// instead project away fields or supply omitted optional fields.
    pub(in crate::engine) fn shared_record(
        &mut self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
        stored: Ty,
        next: Ty,
    ) -> Option<Ty> {
        if stored == next
            || [stored, next]
                .into_iter()
                .any(|ty| self.kind(ty).nominal().is_none() && self.closed_record(ty).is_none())
        {
            return None;
        }
        let left = shapes::generics::Resolver::new(ctx, decls, self).plain_record(stored)?;
        let right = shapes::generics::Resolver::new(ctx, decls, self).plain_record(next)?;
        let context = Structure {
            ctx,
            decls,
            usage: Use::Storage,
        };
        let mut visiting = Vec::new();
        if self.accepts_in(left, right, Some(&context), &mut visiting) {
            Some(stored)
        } else {
            self.accepts_in(right, left, Some(&context), &mut visiting)
                .then_some(next)
        }
    }

    fn accepts_in(
        &mut self,
        expected: Ty,
        actual: Ty,
        context: Option<&Structure<'_, '_>>,
        visiting: &mut Vec<(Ty, Ty)>,
    ) -> bool {
        let usage = match context {
            Some(Structure {
                usage: Use::Result(_),
                ..
            }) => algebra::Context::Result,
            Some(Structure {
                usage: Use::Storage,
                ..
            }) => algebra::Context::Storage,
            None => algebra::Context::Inferred,
        };
        if let Some(accepted) = algebra::accepts(self, expected, actual, usage) {
            return accepted;
        }
        let shared = usage == algebra::Context::Storage;
        if shared && (self.has_layout(expected) || self.has_layout(actual)) {
            return false;
        }
        if let Some(context) = context {
            let pair = (
                context.resolve(self, expected),
                context.resolve(self, actual),
            );
            if pair != (expected, actual) {
                if visiting.contains(&pair) || visiting.len() >= usize::from(MAX_TYPE_DEPTH) {
                    return false;
                }
                visiting.push(pair);
                let fits = self.accepts_in(pair.0, pair.1, Some(context), visiting);
                visiting.pop();
                return fits;
            }
        }
        if actual == Ty::DYNAMIC
            && !shared
            && let Some(context) = context
        {
            // Generator objects and heterogeneous JS unions keep their original boxed value.
            if crate::engine::builtins::generator(context.ctx, context.decls, self, expected)
                .is_some()
            {
                return true;
            }
            if let TyKind::Union(arms) = self.kind(expected) {
                let members = self.ty_slice(arms).to_vec();
                let mut resolver =
                    shapes::generics::Resolver::new(context.ctx, context.decls, self);
                let members = resolver.flatten(&members, 0);
                if resolver.union_family(&members, |_| false)
                    == shapes::generics::UnionFamily::Boxed
                {
                    return true;
                }
            }
        }
        let mut accepts =
            |types: &mut Self, wanted, value| types.accepts_in(wanted, value, context, visiting);
        match (self.kind(expected), self.kind(actual)) {
            (_, TyKind::Union(items)) => self
                .items(items)
                .all(|item| accepts(self, expected, self[item])),
            (TyKind::Union(items), _) => self
                .items(items)
                .any(|item| accepts(self, self[item], actual)),
            (
                TyKind::Object {
                    props: required,
                    index: None,
                },
                TyKind::Object { props, index },
            ) if context.is_some() => {
                if shared
                    && (index.is_some()
                        || self.object_slice(required).len() != self.object_slice(props).len())
                {
                    return false;
                }
                let mut fields = ChildPairs::fields(required, props);
                while let Some((field, value)) = fields.next_left(self) {
                    let fits = match value {
                        Some(value) if shared => {
                            field.optional == value.optional
                                && field.readonly == value.readonly
                                && accepts(self, field.ty, value.ty)
                        }
                        Some(value) => {
                            (field.optional || !value.optional) && accepts(self, field.ty, value.ty)
                        }
                        None => !shared && field.optional,
                    };
                    if !fits {
                        return false;
                    }
                }
                true
            }
            (TyKind::Array(wanted), TyKind::Array(element)) => {
                let actual = self
                    .tracked_array(actual)
                    .and_then(|loc| context.and_then(|c| c.storage(loc)))
                    .unwrap_or(element);
                accepts(self, wanted, actual)
            }
            (TyKind::Promise(wanted, _), TyKind::Promise(element, _)) if !shared => {
                accepts(self, wanted, element)
            }
            (TyKind::Array(wanted), TyKind::Cell { loc, kind }) if kind.is_array() => context
                .and_then(|c| c.storage(loc))
                .is_some_and(|value| accepts(self, wanted, value)),
            (
                TyKind::Promise(wanted, _),
                TyKind::Cell {
                    loc,
                    kind: CellKind::Promise,
                },
            ) => context.and_then(|c| c.storage(loc)).is_some_and(|element| {
                accepts(
                    self,
                    wanted,
                    if element == Ty::BOTTOM {
                        Ty::VOID
                    } else {
                        element
                    },
                )
            }),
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
