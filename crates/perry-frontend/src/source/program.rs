//! Source declarations and executable bodies have separate lifetimes during specialization.
use crate::engine::{BodyOwner, Storage, types::LocalFlags};
use crate::hir_compat::FieldKey;
use perry_hir::{
    ir::{Class, Expr, Function, Import, Interface, Module, Stmt, TypeAlias},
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
    /// Read by index. Boxed calls receive the result of CreateListFromArrayLike.
    Packed(&'s Expr),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ArgumentMode {
    Single,
    Spread,
    Indexed,
}

impl<'s> Arguments<'s> {
    pub(crate) fn inputs(self) -> impl Iterator<Item = (&'s Expr, ArgumentMode)> {
        let expanded = match self {
            Self::Packed(_) => ArgumentMode::Indexed,
            _ => ArgumentMode::Spread,
        };
        Self::expand(self).map(move |(arg, spread)| {
            (
                arg,
                if spread {
                    expanded
                } else {
                    ArgumentMode::Single
                },
            )
        })
    }

    fn list(args: &'s Expr) -> Self {
        match args {
            Expr::Array(items, _) => Self::Plain(items),
            _ => Self::Packed(args),
        }
    }

    /// A literal spread contributes individual arguments, including on an abrupt path.
    pub(crate) fn expand(
        args: impl IntoIterator<Item = (&'s Expr, bool)>,
    ) -> impl Iterator<Item = (&'s Expr, bool)> {
        args.into_iter()
            .flat_map(|(expr, spread)| match (expr, spread) {
                (Expr::Array(items, _), true) => Self::Plain(items),
                (_, true) => Self::OneSpread(expr),
                (_, false) => Self::Plain(std::slice::from_ref(expr)),
            })
    }

    pub(crate) fn plain(self) -> Option<&'s [Expr]> {
        match self {
            Self::Plain(args) => Some(args),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Callee<'s> {
    Value(&'s Expr),
    Apply {
        function: &'s Expr,
        receiver: Option<&'s Expr>,
    },
    New {
        constructor: &'s Expr,
        new_target: Option<&'s Expr>,
    },
    Static {
        class: &'s str,
        method: &'s str,
    },
    /// A function of `builtins.ts`: a static of a built-in constructor that the global binding
    /// names, or a built-in that perry-hir represents as its own expression.
    Builtin(&'static str),
    Numeric,
    Constructor(&'static str),
}

impl<'s> Callee<'s> {
    fn of(expr: &'s Expr, types: &[perry_hir::types::Type]) -> Self {
        use crate::hir_compat::MemberKey::Named;
        if super::constructors::by_value(types) {
            if let Some(name) = crate::hir_compat::global_name(expr)
                && (matches!(name, "URL" | "DataView" | "WeakRef")
                    || perry_hir::ir::typed_array_kind_for_name(name).is_some())
                && let Some(function) = crate::engine::boundary::script_member(
                    &[crate::engine::boundary::Home::Global],
                    crate::engine::boundary::BuiltinKey::Name(name),
                )
            {
                return Self::Constructor(function);
            }
            return Self::New {
                constructor: expr,
                new_target: None,
            };
        }
        if let Some(function) =
            crate::hir_compat::global_name(expr).and_then(crate::engine::boundary::host_function)
        {
            return Self::Builtin(function);
        }
        if let Expr::ExternFuncRef { name, .. } = expr {
            return match name.as_str() {
                "js_iterator_delegate_kind" => Self::Builtin("delegateKind"),
                "js_iterator_delegate_step" => Self::Builtin("delegateStep"),
                "js_iterator_delegate_return" => Self::Builtin("delegateReturn"),
                "js_iterator_delegate_throw" => Self::Builtin("delegateThrow"),
                _ => Self::Value(expr),
            };
        }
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
    pub(crate) fn forwarded(self, apply: bool) -> Option<Self> {
        let Callee::Value(member) = self.callee else {
            return None;
        };
        let (function, _) = crate::hir_compat::member(member)?;
        let mut args = self.args;
        let receiver = match args.next() {
            Some((value, false)) => Some(value),
            Some((_, true)) => return None,
            None => None,
        };
        if apply {
            args = match (args.next(), args.next()) {
                (None | Some((Expr::Undefined | Expr::Null, false)), None) => Arguments::Plain(&[]),
                (Some((list, false)), None) => Arguments::list(list),
                _ => return None,
            };
        }
        Some(Self {
            callee: Callee::Apply { function, receiver },
            args,
            ..self
        })
    }

    pub(crate) fn of(site: &'s Expr) -> Option<Self> {
        let (callee, args, type_args, offset) = match site {
            Expr::Call {
                callee,
                args,
                type_args,
                byte_offset,
                ..
            } => (
                Callee::of(callee, type_args),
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
                Callee::of(callee, type_args),
                Arguments::Spread(args),
                type_args.as_slice(),
                *byte_offset,
            ),
            Expr::StaticMethodCall {
                class_name,
                method_name,
                args,
                byte_offset,
                ..
            } => (
                Callee::Static {
                    class: class_name,
                    method: method_name,
                },
                Arguments::Plain(args),
                &[][..],
                *byte_offset,
            ),
            Expr::ReflectApply {
                func,
                this_arg,
                args,
            } => (
                Callee::Apply {
                    function: func,
                    receiver: Some(this_arg),
                },
                Arguments::list(args),
                &[][..],
                0,
            ),
            Expr::ReflectConstruct {
                target,
                args,
                new_target,
            } => (
                Callee::New {
                    constructor: target,
                    new_target: Some(new_target),
                },
                Arguments::list(args),
                &[][..],
                0,
            ),
            Expr::NewDynamicSpread {
                callee,
                args,
                byte_offset,
                ..
            } => (
                Callee::New {
                    constructor: callee,
                    new_target: None,
                },
                Arguments::Spread(args),
                &[][..],
                *byte_offset,
            ),
            Expr::NewDynamic {
                callee,
                args,
                byte_offset,
                ..
            } => (
                Callee::New {
                    constructor: callee,
                    new_target: None,
                },
                Arguments::Plain(args),
                &[][..],
                *byte_offset,
            ),
            Expr::Uint8ArrayNew(source) => (
                Callee::Constructor("uint8ArrayNew"),
                Arguments::Plain(source.as_deref().map_or(&[][..], std::slice::from_ref)),
                &[][..],
                0,
            ),
            Expr::TypedArrayNew { kind, arg } => {
                let function = crate::engine::boundary::typed_array_constructor(*kind)?;
                (
                    Callee::Constructor(function),
                    Arguments::Plain(arg.as_deref().map_or(&[][..], std::slice::from_ref)),
                    &[][..],
                    0,
                )
            }
            Expr::ArrayFrom(items, _) | Expr::IteratorToArray(items) => (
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
            Expr::GetIterator(source) => (
                Callee::Builtin("getIterator"),
                Arguments::Plain(std::slice::from_ref(source)),
                &[][..],
                0,
            ),
            Expr::IteratorFrom(source) => (
                Callee::Builtin("iteratorFrom"),
                Arguments::Plain(std::slice::from_ref(source)),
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
            expr if let Some((_, args)) = crate::engine::boundary::numeric_call(expr) => {
                (Callee::Numeric, args, &[][..], 0)
            }
            Expr::UrlNew { url, base } => (
                Callee::Constructor("urlNew"),
                match base.as_deref() {
                    Some(base) => Arguments::Pair(url, base),
                    None => Arguments::Plain(std::slice::from_ref(url)),
                },
                &[][..],
                0,
            ),
            Expr::New {
                class_name,
                args,
                byte_offset,
                ..
            } if let Some(function) = crate::hir_compat::web_constructor(class_name, args) => (
                Callee::Constructor(function),
                Arguments::Plain(args),
                &[][..],
                *byte_offset,
            ),
            Expr::NativeMethodCall { args, .. } if crate::hir_compat::is_response_json(site) => (
                Callee::Builtin("responseStatic"),
                Arguments::Plain(args),
                &[][..],
                0,
            ),
            Expr::DateNew(args) => (
                Callee::Constructor("dateNew"),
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
            Self::OneSpread(expr) | Self::Packed(expr) => {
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
    /// Indexed by `LocalId`. Perry records source spans for authored declarations only.
    pub(crate) locals: Vec<Option<LocalDeclaration>>,
    /// Indexed by `FuncId`. Anonymous closures have no name, and neither does one that no
    /// binding, property or default names, whose display name Perry takes from an enclosing
    /// binding.
    closure_names: Vec<Option<String>>,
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

    pub(crate) fn closure_name(&self, id: FuncId) -> &str {
        self.closure_names
            .get(id as usize)
            .and_then(Option::as_deref)
            .unwrap_or_default()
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
    pub(crate) initial: super::InitialValue,
    pub(crate) iteration: Option<crate::hir_compat::Binding>,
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
        for class in &mut module.classes {
            // Only an annotation fixes the field's storage. The solver already evaluates initializers.
            for field in class.fields.iter_mut().chain(&mut class.static_fields) {
                if analysis
                    .bindings
                    .get(&field.byte_offset)
                    .is_some_and(|b| b.inferred_end.is_some())
                {
                    field.ty = perry_hir::types::Type::Any;
                }
            }
            for field in &mut class.fields {
                if let FieldKey::Private(name) = FieldKey::of(field) {
                    field.name = perry_hir::private_names::private_value_key(class.id, name);
                }
            }
        }
        let locals = dense(module.local_source_spans.into_iter().map(|(id, span)| {
            let span = swc_common::Span::new(
                swc_common::BytePos(span.start),
                swc_common::BytePos(span.end),
            );
            let mut binding = analysis
                .bindings
                .get(&span.lo.0)
                .copied()
                .unwrap_or_default();
            if binding.inferred_end == Some(span.hi.0) {
                binding.flags.insert(LocalFlags::INFERRED);
            }
            (
                id,
                LocalDeclaration {
                    span,
                    flags: binding.flags,
                    initial: binding.initial,
                    iteration: binding.iteration,
                },
            )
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
        for function in &module.functions {
            if let Some(Some(name)) = named(Some(function.byte_offset)) {
                closure_names.insert(function.id, name);
            }
        }
        let mut class_names = std::mem::take(&mut module.class_display_names);
        for (&id, text) in &module.class_source_text {
            let start = u32::try_from(text.source_range().start).ok();
            if let Some(name) = named(start.map(|start| start + 1)) {
                class_names.insert(id, name.unwrap_or_default());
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
                locals,
                closure_names: dense(closure_names),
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

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum CallerKind {
    Initializer,
    Export,
    Function,
    Class,
}

pub(crate) struct InstanceFunction<'s> {
    pub(crate) template: crate::engine::types::TemplateId,
    pub(crate) id: FuncId,
    pub(crate) name: std::borrow::Cow<'s, str>,
    pub(crate) inline: bool,
    pub(crate) environment: Option<crate::engine::types::FuncIdentity>,
    pub(crate) receiver: Option<crate::engine::types::Ty>,
    pub(crate) result: crate::engine::InstanceResult,
    pub(crate) builtin_arm: Option<crate::engine::types::InstanceId>,
}

pub(crate) struct InstanceClass<'s> {
    pub(crate) instance: Option<crate::engine::types::Ty>,
    pub(crate) declaration: &'s Class,
    pub(crate) name: String,
    pub(crate) fields: Vec<(&'s perry_hir::ir::ClassField, crate::engine::types::Ty)>,
    pub(crate) mode: crate::engine::solve::ClassMode,
    pub(crate) per_evaluation: bool,
    /// A presence-only read installs the member without constructing its function.
    pub(crate) members: Vec<(
        super::NamedMember<'s>,
        Option<crate::engine::types::BoxedId>,
    )>,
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
                Some(Storage::ErasedFunction { passed, .. }) => passed,
                _ => None,
            },
            Expr::FuncRef(id) => Some(id),
            _ => None,
        }
    }
}
