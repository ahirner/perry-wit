//! Function identities, erased dispatch members, and callback type contracts.
use super::*;

struct ResultContext<'a, 'h> {
    ctx: &'a Context,
    decls: &'a shapes::Declarations<'h>,
    storage: &'a dyn Fn(LocId) -> Option<Ty>,
}

impl ResultContext<'_, '_> {
    /// Expand one alias or interface at a time so an alias to a class keeps its identity.
    fn structure(&self, types: &mut TypeTable, ty: Ty) -> Option<Ty> {
        let (name, args) = types.kind(ty).nominal()?;
        if args.is_none() && self.decls.foreign_type(self.ctx, name).is_some() {
            return shapes::generics::Resolver::new(self.ctx, self.decls, types).structure(ty);
        }
        let declaration = self.decls.declaration(name)?;
        if matches!(declaration, shapes::generics::Declaration::Class(_)) {
            return None;
        }
        let args = args.unwrap_or_else(|| types.type_list(&[]));
        let application = shapes::generics::Resolver::new(self.ctx, self.decls, types)
            .application(declaration, (name, args), 0)
            .ok()?;
        (!application.reads_class_fields).then_some(application.ty)
    }
}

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

    pub(crate) fn alternatives<'t>(&'t self, ty: &'t Ty) -> &'t [Ty] {
        match self.kind(*ty) {
            TyKind::Union(span) => self.ty_slice(span),
            _ => std::slice::from_ref(ty),
        }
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
            .filter_map(|&member| match self.kind(member) {
                TyKind::Func(identity) => Some(identity),
                _ => None,
            })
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
        self.has_func(ty)
            && self.alternatives(&ty).iter().all(|&member| {
                matches!(
                    self.kind(member),
                    TyKind::Func(_) | TyKind::Null | TyKind::Void
                )
            })
    }

    pub(in crate::engine) fn accepts(&mut self, expected: Ty, actual: Ty) -> bool {
        self.accepts_in(expected, actual, None, &mut Vec::new())
    }

    /// A named array element may widen fields of an inferred record,
    /// but must not add or discard fields from its storage.
    pub(in crate::engine) fn wider_record(
        &mut self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
        left: Ty,
        right: Ty,
    ) -> Option<Ty> {
        let context = ResultContext {
            ctx,
            decls,
            storage: &|_| None,
        };
        let a = context.structure(self, left).unwrap_or(left);
        let b = context.structure(self, right).unwrap_or(right);
        if a == left && b == right {
            return None;
        }
        self.paired_records(a, b, true)?;
        if self.accepts_in(a, b, Some(&context), &mut Vec::new()) {
            Some(left)
        } else {
            self.accepts_in(b, a, Some(&context), &mut Vec::new())
                .then_some(right)
        }
    }

    pub(in crate::engine) fn accepts_result(
        &mut self,
        ctx: &Context,
        decls: &shapes::Declarations<'_>,
        expected: Ty,
        actual: Ty,
        storage: impl Fn(LocId) -> Option<Ty>,
    ) -> bool {
        let context = ResultContext {
            ctx,
            decls,
            storage: &storage,
        };
        self.accepts_in(expected, actual, Some(&context), &mut Vec::new())
    }

    fn accepts_in(
        &mut self,
        expected: Ty,
        actual: Ty,
        context: Option<&ResultContext<'_, '_>>,
        visiting: &mut Vec<(Ty, Ty)>,
    ) -> bool {
        if expected == actual || actual == Ty::NEVER || expected == Ty::DYNAMIC {
            return true;
        }
        if let Some(context) = context {
            let pair = (
                context.structure(self, expected).unwrap_or(expected),
                context.structure(self, actual).unwrap_or(actual),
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
                TyKind::Object { props, .. },
            ) if context.is_some() => {
                let mut fields = ChildPairs::fields(required, props);
                while let Some((field, value)) = fields.next_left(self) {
                    let fits = match value {
                        Some(value) => {
                            (field.optional || !value.optional) && accepts(self, field.ty, value.ty)
                        }
                        None => field.optional,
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
                    .and_then(|loc| context.and_then(|c| (c.storage)(loc)))
                    .unwrap_or(element);
                accepts(self, wanted, actual)
            }
            (TyKind::Promise(wanted, _), TyKind::Promise(element, _)) => {
                accepts(self, wanted, element)
            }
            (TyKind::Array(wanted), TyKind::Cell { loc, kind }) if kind.is_array() => context
                .and_then(|c| (c.storage)(loc))
                .is_some_and(|value| accepts(self, wanted, value)),
            (
                TyKind::Promise(wanted, _),
                TyKind::Cell {
                    loc,
                    kind: CellKind::Promise,
                },
            ) => context
                .and_then(|c| (c.storage)(loc))
                .is_some_and(|element| {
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
            (TyKind::Number, TyKind::Int32) | (TyKind::String, TyKind::Literal(_)) => true,
            (TyKind::Number, TyKind::NumberLiteral(_))
            | (TyKind::Boolean, TyKind::BooleanLiteral(_)) => context.is_some(),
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
