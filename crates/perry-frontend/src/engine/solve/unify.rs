//! Infer type arguments by matching the written parameter types against the arguments.
//! A free parameter binds the argument itself, including any nested origins.
use super::*;
use crate::shapes::generics::Declaration;
use perry_hir::types::TypeParam;
use std::collections::VecDeque;

/// A written type, whose names mean what its scope binds them to.
#[derive(Clone, Copy)]
struct Pattern<'h> {
    ty: &'h HirType,
    scope: usize,
}

impl PartialEq for Pattern<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.ty, other.ty) && self.scope == other.scope
    }
}

/// The body of a generic declaration under the arguments of one application.
struct Scope<'h> {
    parameters: &'h [TypeParam],
    arguments: Vec<Pattern<'h>>,
}

/// The parameters to infer, and what they and the names around them stand for so far.
struct Matcher<'h, 'b> {
    parameters: &'h [TypeParam],
    bindings: &'b mut [Ty],
    outer: &'b [(&'h str, Ty)],
    /// The first scope is that of the parameters to infer.
    scopes: Vec<Scope<'h>>,
    pending: VecDeque<(Pattern<'h>, Ty)>,
    seen: Vec<(Pattern<'h>, Ty)>,
}

impl<'h> Matcher<'h, '_> {
    /// The written type that a name stands for, outside the declarations that rename it.
    fn target(&self, mut pattern: Pattern<'h>) -> Pattern<'h> {
        while let HirType::TypeVar(name) | HirType::Named(name) = pattern.ty
            && let Scope {
                parameters,
                arguments,
            } = &self.scopes[pattern.scope]
            && let Some(position) = parameters.iter().position(|p| p.name == *name)
            && let Some(&argument) = arguments.get(position)
        {
            pattern = argument;
        }
        pattern
    }

    fn slot(&self, pattern: Pattern<'h>) -> Option<usize> {
        let pattern = self.target(pattern);
        let (HirType::TypeVar(name) | HirType::Named(name)) = pattern.ty else {
            return None;
        };
        let position = self.parameters.iter().position(|p| p.name == *name)?;
        (pattern.scope == 0).then_some(position)
    }

    /// The scope of the body of a declaration that `scope` applies to `written`.
    fn apply(
        &mut self,
        parameters: &'h [TypeParam],
        written: &'h [HirType],
        scope: usize,
    ) -> usize {
        let next = self.scopes.len();
        let arguments: Vec<_> = (parameters.iter().enumerate())
            .map_while(|(position, parameter)| match written.get(position) {
                Some(ty) => Some(self.target(Pattern { ty, scope })),
                None => Some(Pattern {
                    ty: parameter.default.as_deref()?,
                    scope: next,
                }),
            })
            .collect();
        let known = |scope: &Scope<'h>| {
            std::ptr::eq(scope.parameters, parameters) && scope.arguments == arguments
        };
        if let Some(scope) = self.scopes.iter().position(known) {
            return scope;
        }
        self.scopes.push(Scope {
            parameters,
            arguments,
        });
        next
    }

    fn push(&mut self, ty: &'h HirType, scope: usize, actual: Ty) {
        self.pending.push_back((Pattern { ty, scope }, actual));
    }
}

impl<'h> Solver<'h, '_> {
    pub(super) fn unify_params(
        &mut self,
        view: &crate::engine::boundary::TemplateView<'h>,
        args: &[Ty],
        (parameters, outer): (&'h [TypeParam], &[(&'h str, Ty)]),
        bindings: &mut [Ty],
    ) {
        let mut matcher = Matcher {
            parameters,
            bindings,
            outer,
            scopes: vec![Scope {
                parameters: &[],
                arguments: Vec::new(),
            }],
            pending: VecDeque::new(),
            seen: Vec::new(),
        };
        for skip_open in [true, false] {
            for (index, param) in view.source_params().enumerate() {
                if !matcher.bindings.contains(&Ty::OPEN) {
                    return;
                }
                // A rest parameter holds the array of the arguments from its position on.
                let actual = match args.get(index..) {
                    Some(rest @ [_, ..]) if param.is_rest => {
                        let element = rest.iter().fold(Ty::NEVER, |element, &ty| {
                            let ty = self.types.widened(ty);
                            self.types.join(element, ty)
                        });
                        self.types.array(element)
                    }
                    Some([actual, ..]) => *actual,
                    _ => continue,
                };
                // An array that holds nothing is TypeScript's `never[]`, which any other
                // argument outranks.
                let undecided = matches!(self.types.kind(actual), TyKind::Array(Ty::NEVER))
                    || (self.types).holds(actual, &mut |_, ty| matches!(ty, Ty::BOTTOM | Ty::OPEN));
                if skip_open && undecided {
                    continue;
                }
                matcher.push(&param.ty, 0, actual);
                self.match_pending(&mut matcher);
            }
        }
    }

    fn match_pending(&mut self, matcher: &mut Matcher<'h, '_>) {
        while let Some((pattern, actual)) = matcher.pending.pop_front() {
            let pattern = matcher.target(pattern);
            let actual = self.types.canonical(actual);
            if actual == Ty::OPEN {
                continue;
            }
            if let Some(slot) = matcher.slot(pattern) {
                if matcher.bindings[slot] == Ty::OPEN {
                    matcher.bindings[slot] = actual;
                }
                continue;
            }
            // Arguments that grow in each step would otherwise add scopes without end.
            let limit = shapes::generics::ARGUMENT_LIMIT;
            if matcher.seen.contains(&(pattern, actual)) || matcher.seen.len() == limit {
                continue;
            }
            matcher.seen.push((pattern, actual));
            self.match_pattern(matcher, pattern, actual);
        }
    }

    fn match_pattern(
        &mut self,
        matcher: &mut Matcher<'h, '_>,
        Pattern { ty, scope }: Pattern<'h>,
        actual: Ty,
    ) {
        let dynamic = actual == Ty::DYNAMIC;
        match ty {
            HirType::Array(item) => {
                if let Some(element) = self.matched_element(actual) {
                    matcher.push(item, scope, element);
                }
            }
            HirType::Promise(value) => match self.types.kind(actual) {
                TyKind::Promise(Ty::BOTTOM, _) => matcher.push(value, scope, Ty::VOID),
                TyKind::Promise(actual, _) => matcher.push(value, scope, actual),
                _ if dynamic => matcher.push(value, scope, actual),
                _ => {}
            },
            HirType::Tuple(items) => {
                let slots = self.types.tuple_slice(actual).to_vec();
                for (position, item) in items.iter().enumerate() {
                    if let Some(&slot) = slots.get(position).or(dynamic.then_some(&actual)) {
                        matcher.push(item, scope, slot);
                    }
                }
            }
            HirType::Object(object) => {
                let index = object.index_signature.as_deref();
                let fields = hir_compat::properties(object).map(|(name, field)| (name, &field.ty));
                self.match_fields(matcher, scope, fields, index, actual);
            }
            HirType::Function(signature) => {
                self.match_function(matcher, signature, scope, actual);
            }
            HirType::Union(arms) if dynamic => {
                for arm in arms {
                    matcher.push(arm, scope, actual);
                }
            }
            HirType::Union(arms) => self.match_union(matcher, arms, scope, actual),
            HirType::Named(name) => self.match_name(matcher, name, (&[], scope), actual),
            HirType::Generic { base, type_args } => {
                self.match_name(matcher, base, (type_args, scope), actual);
            }
            _ => {}
        }
    }

    fn matched_element(&mut self, actual: Ty) -> Option<Ty> {
        if actual == Ty::DYNAMIC {
            return Some(actual);
        }
        let layout = self.shape_of(actual);
        self.types.listed(layout)
    }

    /// An index signature takes the values of every field that no other pattern names.
    fn match_fields(
        &mut self,
        matcher: &mut Matcher<'h, '_>,
        scope: usize,
        fields: impl Iterator<Item = (&'h str, &'h HirType)>,
        index: Option<&'h HirType>,
        actual: Ty,
    ) {
        let layout = self.shape_of(actual);
        let TyKind::Object { props, index: held } = self.types.kind(layout) else {
            if actual == Ty::DYNAMIC {
                for ty in fields.map(|(_, ty)| ty).chain(index) {
                    matcher.push(ty, scope, actual);
                }
            }
            return;
        };
        let mut named = Vec::new();
        for (name, ty) in fields {
            if let Some((position, field)) = self.types.named_field(props, 0, name) {
                named.push(position);
                matcher.push(ty, scope, field.ty);
            }
        }
        let Some(index) = index else { return };
        let mut entry = held.unwrap_or(Ty::NEVER);
        for position in 0..self.types.object_slice(props).len() {
            if !named.contains(&position) {
                let value = self.types.object_slice(props)[position].ty;
                let value = self.types.widened(value);
                entry = self.types.join(entry, value);
            }
        }
        if entry != Ty::NEVER {
            matcher.push(index, scope, entry);
        }
    }

    fn match_function(
        &mut self,
        matcher: &mut Matcher<'h, '_>,
        signature: &'h perry_hir::types::FunctionType,
        scope: usize,
        actual: Ty,
    ) {
        let inputs = signature.params.iter().map(|(_, ty, _)| ty);
        let TyKind::Func(identity) = self.types.kind(actual) else {
            if actual == Ty::DYNAMIC {
                for ty in inputs.chain([signature.return_type.as_ref()]) {
                    matcher.push(ty, scope, actual);
                }
            }
            return;
        };
        let view = self.index.view(identity.template);
        let owner = identity.capture_owner.instance();
        for (input, param) in inputs.zip(view.source_params()) {
            if let Some(local) = self.index.local_idx(param.id) {
                let ty = self.declared_local(owner, local);
                matcher.push(input, scope, ty);
            }
        }
        if view.explicit_return {
            let result = self.written(owner, view.result);
            matcher.push(&signature.return_type, scope, result);
        }
    }

    /// TypeScript infers the one type parameter of a union pattern from the alternatives that
    /// its other members leave, as `T` from `number` in `T | undefined`.
    fn match_union(
        &mut self,
        matcher: &mut Matcher<'h, '_>,
        arms: &'h [HirType],
        scope: usize,
        actual: Ty,
    ) {
        let (parameters, others): (Vec<_>, Vec<_>) = (arms.iter())
            .map(|ty| Pattern { ty, scope })
            .partition(|&arm| matcher.slot(arm).is_some());
        let alternatives = self.types.alternatives(actual).to_vec();
        let mut covered = vec![false; alternatives.len()];
        for arm in others {
            let ty = self.expected(matcher, arm);
            let shape = self.shape_of(ty);
            for (&alternative, covered) in alternatives.iter().zip(&mut covered) {
                let layout = self.shape_of(alternative);
                let same = self.types.alternatives(ty).contains(&alternative);
                if same || self.types.may_reference(layout) && self.types.pairs(shape, layout) {
                    *covered = true;
                    matcher.push(arm.ty, arm.scope, alternative);
                }
            }
        }
        let [parameter] = parameters[..] else { return };
        let rest: Vec<_> = (alternatives.iter().zip(&covered))
            .filter_map(|(&alternative, &covered)| (!covered).then_some(alternative))
            .collect();
        match rest[..] {
            [single] => matcher.pending.push_front((parameter, single)),
            [_, _, ..] if !covered.contains(&true) => {
                matcher.pending.push_front((parameter, actual));
            }
            _ => {}
        }
    }

    /// The type of a pattern whose own parameters are open.
    fn expected(&mut self, matcher: &Matcher<'h, '_>, pattern: Pattern<'h>) -> Ty {
        let Scope {
            parameters,
            arguments,
        } = &matcher.scopes[pattern.scope];
        let mut names: Vec<(&'h str, Ty)> = Vec::new();
        if pattern.scope == 0 {
            names.extend(
                matcher
                    .parameters
                    .iter()
                    .map(|p| (p.name.as_str(), Ty::OPEN)),
            );
            names.extend(matcher.outer);
        }
        for (parameter, &argument) in parameters.iter().zip(arguments) {
            let argument = if argument.scope == pattern.scope {
                Ty::OPEN
            } else {
                self.expected(matcher, argument)
            };
            names.push((&parameter.name, argument));
        }
        self.written_in(&names, pattern.ty)
    }

    fn match_name(
        &mut self,
        matcher: &mut Matcher<'h, '_>,
        base: &'h str,
        (written, scope): (&'h [HirType], usize),
        actual: Ty,
    ) {
        let name = shapes::TypeName::new(self.ctx, base.to_owned());
        let declaration = self.decls.declaration(name);
        if actual == Ty::DYNAMIC {
            for ty in written {
                matcher.push(ty, scope, actual);
            }
        } else if let Some(declaration) = declaration {
            if let Some(arguments) = self.applied(declaration, name, actual) {
                for (ty, argument) in written.iter().zip(arguments) {
                    matcher.push(ty, scope, argument);
                }
                return;
            }
            let scope = matcher.apply(declaration.parameters(), written, scope);
            match declaration {
                Declaration::Alias(alias) => matcher.push(&alias.ty, scope, actual),
                Declaration::Interface(interface) => {
                    let fields = (interface.properties.iter()).map(|f| (f.name.as_str(), &f.ty));
                    self.match_fields(matcher, scope, fields, None, actual);
                    for parent in &interface.extends {
                        matcher.push(parent, scope, actual);
                    }
                }
                Declaration::Class(_) => {}
            }
        } else {
            match (base, written) {
                ("Array" | "ReadonlyArray", [item]) => {
                    if let Some(element) = self.matched_element(actual) {
                        matcher.push(item, scope, element);
                    }
                }
                ("Readonly" | "Partial" | "Required" | "NonNullable", [ty]) => {
                    matcher.push(ty, scope, actual);
                }
                ("Record", [key, value]) => {
                    matcher.push(key, scope, Ty::STRING);
                    self.match_fields(matcher, scope, std::iter::empty(), Some(value), actual);
                }
                _ => {
                    if let TyKind::Generic { base, args } = self.types.kind(actual)
                        && base == name
                    {
                        for (ty, &argument) in written.iter().zip(self.types.ty_slice(args)) {
                            matcher.push(ty, scope, argument);
                        }
                    }
                }
            }
        }
    }

    /// The type arguments of a value that has the type `name` itself.
    fn applied(
        &mut self,
        declaration: Declaration<'_>,
        name: shapes::TypeName,
        actual: Ty,
    ) -> Option<Vec<Ty>> {
        if let (Declaration::Class(class), TyKind::ClassInst(id)) =
            (declaration, self.types.kind(actual))
        {
            let instance = &self.class_insts[id];
            return (class.class_id() == Some(instance.class))
                .then(|| self.types.tuple_slice(instance.args).to_vec());
        }
        let declared = self.declared_type(actual);
        match self.types.kind(declared) {
            TyKind::Generic { base, args } if base == name => {
                Some(self.types.ty_slice(args).to_vec())
            }
            _ => None,
        }
    }
}
