//! Source declarations and executable bodies have separate lifetimes during specialization.
use crate::engine::{BodyOwner, Storage, solve::SiteResolution, types::LocalFlags};
use perry_hir::{
    ir::{Class, Expr, Function, Import, Interface, Module, Param, Stmt, TypeAlias},
    types::{FuncId, LocalId},
};
use perry_wit_diagnostics::Result;

#[derive(Clone, Copy)]
pub(crate) enum Arguments<'s> {
    Plain(&'s [Expr]),
    Pair(&'s Expr, &'s Expr),
    Triple(&'s Expr, &'s Expr, &'s Expr),
    Spread(&'s [perry_hir::CallArg]),
    OneSpread(&'s Expr),
}

impl<'s> Arguments<'s> {
    pub(crate) fn plain(self) -> Option<&'s [Expr]> {
        match self {
            Self::Plain(args) => Some(args),
            _ => None,
        }
    }

    /// The receiver and arguments that `f.call(receiver, ...args)`, or with `apply`
    /// `f.apply(receiver, args)`, passes to `f`: `None` for a spread receiver, or an `apply`
    /// list that is neither absent nor one expression.
    pub(crate) fn forwarded(self, apply: bool) -> Option<(Option<&'s Expr>, Self)> {
        let (receiver, rest) = match self {
            Self::Plain([receiver, rest @ ..]) => (Some(receiver), Self::Plain(rest)),
            Self::Spread([perry_hir::CallArg::Expr(receiver), rest @ ..]) => {
                (Some(receiver), Self::Spread(rest))
            }
            Self::Plain([]) | Self::Spread([]) => (None, Self::Plain(&[])),
            Self::Pair(..) | Self::Triple(..) | Self::Spread(_) | Self::OneSpread(_) => {
                return None;
            }
        };
        Some((
            receiver,
            match rest {
                _ if !apply => rest,
                Self::Plain([] | [Expr::Undefined | Expr::Null]) => Self::Plain(&[]),
                Self::Plain([list]) => Self::OneSpread(list),
                _ => return None,
            },
        ))
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Callee<'s> {
    Value(&'s Expr),
    Static {
        class: &'s str,
        method: &'s str,
    },
    /// A function of `builtins.ts`: a static of a built-in constructor that the global binding
    /// names, or a built-in that perry-hir represents as its own expression.
    Builtin(&'static str),
}

impl<'s> Callee<'s> {
    fn of(expr: &'s Expr) -> Self {
        use crate::hir_compat::MemberKey::Named;
        match crate::hir_compat::member(expr) {
            Some((Expr::ClassRef(class), Named(method, _))) => Self::Static { class, method },
            Some((object, Named(method, _)))
                if let Some(function) = crate::hir_compat::global_name(object)
                    .and_then(|class| crate::engine::boundary::static_function(class, method)) =>
            {
                Self::Builtin(function)
            }
            // A static of a constructor that a global namespace holds, as `Temporal.PlainDate`.
            Some((object, Named(method, _)))
                if let Some((namespace, Named(class, _))) = crate::hir_compat::member(object)
                    && let Some(namespace) = crate::hir_compat::global_name(namespace)
                    && let Some(function) = crate::engine::boundary::static_function(
                        &format!("{namespace}.{class}"),
                        method,
                    ) =>
            {
                Self::Builtin(function)
            }
            _ => Self::Value(expr),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct SourceCall<'s> {
    pub(crate) site: &'s Expr,
    pub(crate) callee: Callee<'s>,
    pub(crate) args: Arguments<'s>,
    pub(crate) type_args: &'s [perry_hir::types::Type],
    pub(crate) offset: u32,
}

impl<'s> SourceCall<'s> {
    pub(crate) fn of(site: &'s Expr) -> Option<Self> {
        let (callee, args, type_args, offset) = match site {
            Expr::Call {
                callee,
                args,
                type_args,
                byte_offset,
                ..
            } => (
                Callee::of(callee),
                Arguments::Plain(args),
                type_args.as_slice(),
                *byte_offset,
            ),
            Expr::CallSpread {
                callee,
                args,
                type_args,
                byte_offset,
                ..
            } => (
                Callee::of(callee),
                Arguments::Spread(args),
                type_args.as_slice(),
                *byte_offset,
            ),
            Expr::StaticMethodCall {
                class_name,
                method_name,
                args,
                byte_offset,
            } => (
                Callee::Static {
                    class: class_name,
                    method: method_name,
                },
                Arguments::Plain(args),
                &[][..],
                *byte_offset,
            ),
            Expr::Uint8ArrayNew(source) => (
                Callee::Builtin("uint8ArrayNew"),
                Arguments::Plain(source.as_deref().map_or(&[][..], std::slice::from_ref)),
                &[][..],
                0,
            ),
            Expr::New {
                class_name,
                args,
                byte_offset,
                ..
            } if class_name == "Uint8Array" => (
                Callee::Builtin("uint8ArrayNew"),
                Arguments::Plain(args),
                &[][..],
                *byte_offset,
            ),
            Expr::ArrayFrom(items, _) => (
                Callee::Builtin("arrayFromItems"),
                Arguments::Plain(std::slice::from_ref(items)),
                &[][..],
                0,
            ),
            Expr::ArrayFromMapped {
                iterable,
                map_fn,
                this_arg,
            } => (
                Callee::Builtin("arrayFromItems"),
                match this_arg.as_deref() {
                    Some(receiver) => Arguments::Triple(iterable, map_fn, receiver),
                    None => Arguments::Pair(iterable, map_fn),
                },
                &[][..],
                0,
            ),
            Expr::ObjectKeys(object) if !matches!(&**object, Expr::ProcessEnv) => (
                Callee::Builtin("keys"),
                Arguments::Plain(std::slice::from_ref(object)),
                &[][..],
                0,
            ),
            Expr::ObjectValues(object)
            | Expr::ObjectEntries(object)
            | Expr::ObjectFromEntries(object) => (
                Callee::Builtin(match site {
                    Expr::ObjectValues(_) => "values",
                    Expr::ObjectEntries(_) => "entries",
                    _ => "fromEntries",
                }),
                Arguments::Plain(std::slice::from_ref(object)),
                &[][..],
                0,
            ),
            Expr::ObjectGroupBy { items, key_fn } => (
                Callee::Builtin("groupBy"),
                Arguments::Pair(items, key_fn),
                &[][..],
                0,
            ),
            Expr::DateNew(args) => (
                Callee::Builtin("dateNew"),
                Arguments::Plain(args),
                &[][..],
                0,
            ),
            Expr::DateUtc(args) => (
                Callee::Builtin("dateUTC"),
                Arguments::Plain(args),
                &[][..],
                0,
            ),
            _ => return None,
        };
        Some(Self {
            site,
            callee,
            args,
            type_args,
            offset,
        })
    }
}

impl<'s> Iterator for Arguments<'s> {
    type Item = (&'s Expr, bool);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Plain(args) => Some((args.split_off_first()?, false)),
            Self::Spread(args) => Some(match args.split_off_first()? {
                perry_hir::CallArg::Expr(expr) => (expr, false),
                perry_hir::CallArg::Spread(expr) => (expr, true),
            }),
            Self::Triple(first, second, third) => {
                let item = *first;
                *self = Self::Pair(second, third);
                Some((item, false))
            }
            Self::Pair(first, second) => {
                let item = *first;
                *self = Self::Plain(std::slice::from_ref(*second));
                Some((item, false))
            }
            Self::OneSpread(expr) => {
                let arg = (*expr, true);
                *self = Self::Plain(&[]);
                Some(arg)
            }
        }
    }
}

pub(crate) struct ModuleDeclarations {
    pub(crate) using_sites: std::collections::HashSet<u32>,
    pub(crate) name: String,
    pub(crate) imports: Vec<Import>,
    pub(crate) interfaces: Vec<Interface>,
    pub(crate) type_aliases: Vec<TypeAlias>,
    pub(crate) arrow_results: std::collections::HashMap<u32, perry_hir::types::Type>,
    /// Indexed by `LocalId`. Perry records source spans for authored declarations only.
    pub(crate) locals: Vec<Option<LocalDeclaration>>,
    /// Indexed by `FuncId`. Anonymous closures have no name, and neither does one that no
    /// binding, property or default names, whose display name Perry takes from an enclosing
    /// binding.
    closure_names: Vec<Option<String>>,
    /// Indexed by `FuncId`: the methods of object literals that Perry makes module functions.
    closure_methods: Vec<Option<()>>,
    /// The start offsets of the methods, getters and setters of object literals, where Perry's
    /// closures of them start.
    method_offsets: std::collections::HashSet<u32>,
    /// Indexed by `ClassId`. Anonymous class expressions have an empty name, as one that no
    /// binding, property or default names does.
    class_names: Vec<Option<String>>,
    pub(crate) has_top_level_await: bool,
}

impl ModuleDeclarations {
    pub(crate) fn local(&self, id: LocalId) -> Option<&LocalDeclaration> {
        self.locals.get(id as usize)?.as_ref()
    }

    pub(crate) fn closure_name(&self, id: FuncId) -> Option<&str> {
        self.closure_names.get(id as usize)?.as_deref()
    }

    /// Whether the module function `id` is a method of an object literal, which is no
    /// constructor.
    pub(crate) fn is_method(&self, id: FuncId) -> bool {
        self.closure_methods
            .get(id as usize)
            .is_some_and(Option::is_some)
    }

    /// Whether the closure at `offset` is a method, getter or setter of an object literal.
    pub(crate) fn is_method_at(&self, offset: u32) -> bool {
        self.method_offsets.contains(&offset)
    }

    pub(crate) fn class_name(&self, id: u32) -> Option<&str> {
        self.class_names.get(id as usize)?.as_deref()
    }
}

/// Column of `T` indexed by a dense Perry HIR id.
fn dense<T>(entries: impl IntoIterator<Item = (u32, T)>) -> Vec<Option<T>> {
    let mut entries: Vec<_> = entries.into_iter().collect();
    entries.sort_unstable_by_key(|&(id, _)| id);
    let mut column = Vec::new();
    for (id, value) in entries {
        column.resize_with(id as usize, || None);
        column.push(Some(value));
    }
    column
}

pub(crate) struct LocalDeclaration {
    pub(crate) span: swc_common::Span,
    pub(crate) flags: LocalFlags,
}

pub(crate) struct SourceModule<'s> {
    pub(crate) member_prefix: String,
    pub(crate) locations: crate::hir_compat::Locations<'s>,
    pub(crate) resources: crate::hir_compat::ResourceClasses<super::ClassId>,
    pub(crate) sparse_arrays: bool,
    pub(crate) declarations: ModuleDeclarations,
    pub(crate) bodies: Bodies,
}

impl<'s> SourceModule<'s> {
    pub(crate) fn bind(
        mut module: Module,
        mut analysis: super::Analysis,
        locations: crate::hir_compat::Locations<'s>,
        resources: crate::hir_compat::ResourceClasses<super::ClassId>,
    ) -> Self {
        let dispose_aliases = crate::hir_compat::take_dispose_aliases(&mut module);
        let locals = dense(module.local_source_spans.into_iter().map(|(id, span)| {
            let span = swc_common::Span::new(
                swc_common::BytePos(span.start),
                swc_common::BytePos(span.end),
            );
            let binding = analysis.bindings.get(&span.lo.0);
            let mut flags = binding.map_or(LocalFlags::default(), |binding| binding.flags);
            if binding.is_some_and(|binding| binding.inferred_end == Some(span.hi.0)) {
                flags.insert(LocalFlags::INFERRED);
            }
            (id, LocalDeclaration { span, flags })
        }));
        // A function takes its `name` from where it stands (NamedEvaluation), not from the
        // enclosing binding Perry displays: the one at `lo` has none for `Some(None)`, and keeps
        // Perry's for `None`.
        let named = |lo: Option<u32>| match lo.and_then(|lo| analysis.function_name(lo))? {
            super::FunctionName::Named(name) => Some(Some(name.clone())),
            super::FunctionName::Unnamed => Some(None),
            super::FunctionName::Computed => None,
        };
        let mut closure_names = std::mem::take(&mut module.closure_display_names);
        for (&id, text) in &module.closure_source_text {
            match named(text.source_span.map(|(lo, _)| lo)) {
                Some(Some(name)) => closure_names.insert(id, name),
                Some(None) => closure_names.remove(&id),
                None => None,
            };
        }
        let closure_methods = dense((module.closure_source_text.iter()).filter_map(
            |(&id, text)| {
                let (lo, _) = text.source_span?;
                analysis.methods.contains(&lo).then_some((id, ()))
            },
        ));
        let mut class_names = std::mem::take(&mut module.class_display_names);
        for (&id, text) in &module.class_source_text {
            let start = u32::try_from(text.source_range().start).ok();
            if let Some(name) = named(start.map(|start| start + 1)) {
                class_names.insert(id, name.unwrap_or_default());
            }
        }
        let mut arrow_results = std::collections::HashMap::new();
        module.type_aliases.retain_mut(|alias| {
            if let Some(offset) = alias
                .name
                .strip_prefix(crate::hir_compat::ARROW_RESULT)
                .and_then(|offset| offset.parse().ok())
            {
                arrow_results.insert(
                    offset,
                    std::mem::replace(&mut alias.ty, perry_hir::types::Type::Any),
                );
                false
            } else {
                true
            }
        });
        for function in &mut module.functions {
            if let Some(ty) = module
                .closure_source_text
                .get(&function.id)
                .and_then(|source| source.source_span)
                .and_then(|(lo, _)| arrow_results.get(&lo))
            {
                function.return_type = ty.clone();
            }
        }
        Self {
            locations,
            resources,
            member_prefix: analysis.names.prefix("member"),
            sparse_arrays: analysis.sparse_arrays,
            declarations: ModuleDeclarations {
                using_sites: analysis.using_sites,
                name: module.name,
                imports: module.imports,
                interfaces: module.interfaces,
                type_aliases: module.type_aliases,
                arrow_results,
                locals,
                closure_names: dense(closure_names),
                closure_methods,
                method_offsets: analysis.methods,
                class_names: dense(class_names),
                has_top_level_await: module.has_top_level_await,
            },
            bodies: Bodies {
                dispose_aliases,
                init: module.init,
                functions: module.functions,
                classes: module.classes,
            },
        }
    }
}

pub(crate) struct Bodies {
    pub(crate) dispose_aliases: Vec<LocalId>,
    pub(crate) init: Vec<Stmt>,
    pub(crate) functions: Vec<Function>,
    pub(crate) classes: Vec<Class>,
}

/// Perry also emits default parameter assignments as a prefix of the function body.
/// Parameter binding owns their evaluation. Match at most one generated assignment per default.
pub(crate) fn authored_body<'a>(params: &[Param], mut body: &'a [Stmt]) -> &'a [Stmt] {
    for param in params.iter().filter(|p| !p.is_rest && p.default.is_some()) {
        let Some((
            Stmt::If {
                condition:
                    Expr::Compare {
                        op: perry_hir::ir::CompareOp::Eq,
                        left,
                        right,
                        ..
                    },
                then_branch,
                else_branch: None,
            },
            rest,
        )) = body.split_first()
        else {
            break;
        };
        if !matches!(left.as_ref(), Expr::LocalGet(id) if *id == param.id)
            || !matches!(right.as_ref(), Expr::Undefined)
            || !matches!(then_branch.as_slice(), [Stmt::Expr(Expr::LocalSet(id, _))] if *id == param.id)
        {
            break;
        }
        body = rest;
    }
    body
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum CallerKind {
    Initializer,
    Export,
    Function,
    Class,
}

pub(crate) struct InstanceFunction<'s> {
    pub(crate) arguments: crate::engine::types::Ty,
    pub(crate) template: crate::engine::types::TemplateId,
    pub(crate) id: FuncId,
    pub(crate) name: std::borrow::Cow<'s, str>,
    pub(crate) inline: bool,
    pub(crate) environment: Option<crate::engine::types::FuncIdentity>,
    pub(crate) receiver: Option<crate::engine::types::Ty>,
    pub(crate) result: crate::engine::InstanceResult,
    pub(crate) is_exported: bool,
    /// Whether the function is one of `runtime.ts` or a closure inside one.
    pub(crate) in_runtime: bool,
    /// Whether the function is a built-in boxed for dynamic dispatch, which passes it any
    /// argument shape ([perry_mir::IntrinsicOp] of a dispatched call).
    pub(crate) dispatched: bool,
}

pub(crate) struct InstanceClass<'s> {
    pub(crate) ty: crate::engine::types::Ty,
    pub(crate) declaration: &'s Class,
    pub(crate) name: String,
    pub(crate) fields: Vec<(
        &'s perry_hir::ir::ClassField,
        Option<crate::engine::types::Ty>,
    )>,
    pub(crate) reflective: bool,
    pub(crate) boxed: Option<crate::engine::types::BoxedId>,
    pub(crate) members: Vec<(&'s str, super::MemberKind, crate::engine::types::BoxedId)>,
    pub(crate) statics: Vec<(&'s str, crate::engine::types::BoxedId)>,
    /// The prototype methods and static methods that code observes only as installed, which
    /// the class installs without their values.
    pub(crate) present_methods: Vec<&'s str>,
    pub(crate) present_statics: Vec<&'s str>,
    pub(crate) initializer: Option<FuncId>,
    pub(crate) parent: Option<crate::engine::types::ClassInstId>,
    pub(crate) constructor: Option<InstanceFunction<'s>>,
    pub(crate) direct_constructor: bool,
}

impl InstanceClass<'_> {
    pub(crate) fn runtime_parent(&self) -> bool {
        super::has_parent(self.declaration)
    }
    pub(crate) fn factory(&self) -> Result<FuncId> {
        self.constructor.as_ref().map(|f| f.id).ok_or_else(|| {
            perry_wit_diagnostics::internal!("missing constructor for {}", self.name)
        })
    }
}

pub(crate) struct InstanceBodies<'s> {
    pub(crate) static_fields: Vec<(LocalId, Option<crate::engine::Storage>)>,
    pub(crate) native: Vec<(FuncId, crate::engine::NativeFunction)>,
    pub(crate) init: &'s [Stmt],
    pub(crate) functions: indexmap::IndexMap<FuncId, InstanceFunction<'s>>,
    pub(crate) classes:
        crate::engine::types::IdxVec<crate::engine::types::ClassInstId, InstanceClass<'s>>,
}

impl crate::engine::InstancePlans<'_> {
    pub(crate) fn reference(&self, owner: BodyOwner, expr: &Expr) -> Option<FuncId> {
        match *expr {
            Expr::LocalGet(id) => match self.storage(owner, id) {
                Some(Storage::ErasedFunction(source)) => source,
                _ => None,
            },
            Expr::FuncRef(id) => Some(id),
            _ => None,
        }
    }

    pub(crate) fn call_target(
        &self,
        owner: BodyOwner,
        call: SourceCall<'_>,
    ) -> Result<Option<FuncId>> {
        match (self.site(owner, call.site)?.resolution, call.callee) {
            (Some(SiteResolution::Call(target) | SiteResolution::Forward { target, .. }), _) => {
                target.callee().map(|f| self.targets.callee(f)).transpose()
            }
            (_, Callee::Value(expr)) => Ok(self.reference(owner, expr)),
            _ => Ok(None),
        }
    }
}
