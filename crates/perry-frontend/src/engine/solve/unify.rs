//! Match declaration patterns against arguments. Only a container pattern projects storage.
//! A free parameter binds the argument itself, including any nested origins.
use super::*;
use std::collections::VecDeque;

impl Solver<'_, '_> {
    pub(super) fn unify_params(
        &mut self,
        params: &[perry_hir::ir::Param],
        args: &[Ty],
        owner: GenericOwner,
        bindings: &mut [Ty],
        reader: Option<InstanceId>,
    ) -> Result<()> {
        let mut pending = VecDeque::new();
        for skip_open in [true, false] {
            for (index, param) in params.iter().enumerate() {
                if !bindings.contains(&Ty::OPEN) {
                    return Ok(());
                }
                // A rest parameter holds the array of the arguments from its position on.
                let arg_ty = match args.get(index..) {
                    Some(rest @ [_, ..]) if param.is_rest => {
                        let element = rest.iter().fold(Ty::NEVER, |element, &ty| {
                            let ty = self.types.widened(ty);
                            self.types.join(element, ty)
                        });
                        self.types.array(element)
                    }
                    Some([arg_ty, ..]) => *arg_ty,
                    _ => continue,
                };
                let mut read = |loc| self.subscriptions.read_storage(&self.facts, reader, loc);
                // An array that holds nothing is TypeScript's `never[]`, which any other
                // argument outranks.
                let holds_nothing = match self.types.kind(arg_ty) {
                    TyKind::Cell { loc, kind } => kind.is_array() && read(loc).1 == Ty::NEVER,
                    _ => false,
                };
                if skip_open
                    && (holds_nothing
                        || self.types.is_open_with(arg_ty, &mut read, &self.dict_reads))
                {
                    continue;
                }
                let pattern = self.index.locals.rows[self.index.param_local(param)?].declared;
                pending.push_back((pattern, arg_ty));
                self.bind_patterns(&mut pending, owner, bindings, reader)?;
            }
        }
        Ok(())
    }

    fn bind_patterns(
        &mut self,
        pending: &mut VecDeque<(Ty, Ty)>,
        owner: GenericOwner,
        bindings: &mut [Ty],
        reader: Option<InstanceId>,
    ) -> Result<()> {
        let mut read = |loc| self.subscriptions.read_storage(&self.facts, reader, loc).1;
        let mut remaining = shapes::generics::ARGUMENT_LIMIT;
        while let Some((pattern, actual)) = pending.pop_front() {
            if actual == Ty::OPEN {
                continue;
            }
            if remaining == 0 {
                return Err(Diagnostic::unsupported(
                    "generic type arguments expand indefinitely",
                ));
            }
            remaining -= 1;
            let pair = (self.types.kind(pattern), self.types.kind(actual));
            match pair {
                (TyKind::TypeVar(name) | TyKind::Named(name), _)
                    if let Some(&slot) = self.index.type_slots.get(&(owner, name)) =>
                {
                    if let Some(bound) = bindings.get_mut(slot)
                        && *bound == Ty::OPEN
                    {
                        *bound = actual;
                    }
                }
                (TyKind::Array(element), _)
                    if let Some(loc) = self.types.array_storage_loc(actual) =>
                {
                    pending.push_back((element, read(loc)));
                }
                (
                    TyKind::Promise(value, _),
                    TyKind::Cell {
                        loc,
                        kind: CellKind::Promise,
                    },
                ) => {
                    let inner = read(loc);
                    pending.push_back((value, if inner == Ty::BOTTOM { Ty::VOID } else { inner }));
                }
                (pattern, TyKind::Dynamic) => {
                    pending.extend(
                        self.types
                            .children(pattern)
                            .map(|child| (child, Ty::DYNAMIC)),
                    );
                }
                (TyKind::Union(members), _) => {
                    // TypeScript infers the one type parameter of a union pattern from the
                    // alternatives its other members leave, as `T` from `number` in `T | undefined`.
                    let members = self.types.ty_slice(members);
                    let mut params = members.iter().copied().filter(|&member| {
                        matches!(self.types.kind(member), TyKind::TypeVar(name) | TyKind::Named(name)
                            if self.index.type_slots.contains_key(&(owner, name)))
                    });
                    let (Some(param), None) = (params.next(), params.next()) else {
                        continue;
                    };
                    let alternatives = self.types.alternatives(&actual);
                    let covered = |alternative: &Ty| members.contains(alternative);
                    let mut rest = alternatives.iter().copied().filter(|a| !covered(a));
                    match (rest.next(), rest.next()) {
                        (Some(single), None) => pending.push_back((param, single)),
                        (Some(_), Some(_)) if !alternatives.iter().any(covered) => {
                            pending.push_back((param, actual));
                        }
                        _ => {}
                    }
                }

                (TyKind::Generic { base: left, .. }, TyKind::Generic { base: right, .. })
                    if left != right => {}
                (TyKind::Array(_), TyKind::Array(_))
                | (TyKind::Signature { .. }, TyKind::Signature { .. })
                | (TyKind::Promise(..), TyKind::Promise(..))
                | (TyKind::Tuple(_), TyKind::Tuple(_))
                | (TyKind::Generic { .. }, TyKind::Generic { .. }) => {
                    pending.extend(self.types.children(pair.0).zip(self.types.children(pair.1)));
                }
                (TyKind::Signature { params, result, .. }, TyKind::Func(identity)) => {
                    let view = self.index.view(identity.template);
                    for (input, param) in self.types.object_slice(params).iter().zip(view.params) {
                        let ty = self.index.locals.rows[self.index.param_local(param)?].declared;
                        pending.push_back((input.ty, ty));
                    }
                    if view.explicit_return {
                        pending.push_back((result, view.result));
                    }
                }
                (TyKind::Generic { .. }, _) => {
                    // Keep the callee's free parameters symbolic while expanding the
                    // declaration under its own bindings.
                    let symbolic =
                        self.types
                            .rewrite(pattern, &mut |types, ty| match types.kind(ty) {
                                TyKind::TypeVar(name) => {
                                    Some(types.named(self.ctx, name.get(self.ctx)))
                                }
                                _ => None,
                            });
                    if let Some(shape) =
                        shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                            .structure(symbolic)
                        && shape != symbolic
                    {
                        pending.push_back((shape, actual));
                    }
                }
                (
                    TyKind::Object { props, index },
                    TyKind::Object {
                        props: fields,
                        index: actual_index,
                    },
                ) => {
                    for (i, prop) in self.types.object_slice(props).iter().enumerate() {
                        if let Some(field) = self
                            .types
                            .matching_field(fields, i, |name| name == prop.name)
                        {
                            pending.push_back((prop.ty, field.ty));
                        }
                    }
                    if let (Some(pt), Some(at)) = (index, actual_index) {
                        pending.push_back((pt, at));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
