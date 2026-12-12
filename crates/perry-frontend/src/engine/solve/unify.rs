//! Match declaration patterns against arguments. Only a container pattern projects storage.
//! A free parameter binds the argument itself, including any nested origins.
use super::*;
use crate::engine::types::ChildPairs;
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

                (TyKind::Signature { params, result, .. }, TyKind::Func(identity)) => {
                    let view = self.index.view(identity.template);
                    let inputs = self.types.object_slice(params);
                    for (input, param) in inputs.iter().zip(view.source_params()) {
                        let ty = self.index.locals.rows[self.index.param_local(param)?].declared;
                        pending.push_back((input.ty, ty));
                    }
                    if view.explicit_return {
                        pending.push_back((result, view.result));
                    }
                }
                (left, right) => {
                    if let Some(mut pairs) = ChildPairs::new(left, right) {
                        pending.extend(std::iter::from_fn(|| pairs.next_match(self.types)));
                    } else if left.nominal().is_some() {
                        if let Some(expanded) =
                            shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                                .pattern(pattern)
                                .filter(|&expanded| expanded != pattern)
                        {
                            pending.push_back((expanded, actual));
                        }
                    } else if right.nominal().is_some()
                        && let Some(expanded) =
                            shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                                .structure(actual)
                                .filter(|&expanded| expanded != actual)
                    {
                        pending.push_back((pattern, expanded));
                    }
                }
            }
        }
        Ok(())
    }
}
