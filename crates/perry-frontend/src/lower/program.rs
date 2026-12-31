//! Module-level lowering: imported built-ins, function signatures and the main function.
use super::*;
use crate::engine::{NativeParam, types::Ty};
use pliron::builtin::op_interfaces::SymbolOpInterface;

#[derive(Clone, Copy)]
pub(super) enum Parameter<'s> {
    Source(&'s perry_hir::ir::Param),
    Arguments(&'s perry_hir::ir::Param, ArgumentsUse),
    Capture(&'s perry_hir::ir::Param, u32),
    ClassEnvironment(crate::source::ClassId),
    Receiver,
    Environment(crate::engine::types::FuncIdentity),
    Native,
    NativeRest,
}

pub(super) struct ParamSig<'s> {
    /// Position before erasing function-valued arguments, including the implicit prefix.
    pub(super) position: usize,
    pub(super) origin: Parameter<'s>,
    pub(super) binding: BindingType,
}

impl<'s> ParamSig<'s> {
    pub(super) fn is_rest(&self) -> bool {
        matches!(self.origin, Parameter::Source(p) | Parameter::Capture(p, _) if p.is_rest)
            || matches!(self.origin, Parameter::NativeRest)
    }

    pub(super) fn class_capture(&self) -> bool {
        matches!(
            self.origin,
            Parameter::ClassEnvironment(_) | Parameter::Capture(..)
        )
    }

    fn native(
        shapes: &Shapes<'_>,
        param: NativeParam,
        origin: Parameter<'s>,
        position: usize,
    ) -> Result<Self> {
        let value = |ty, origin, position| {
            let binding = shapes.resolved_binding(ty)?;
            Ok(Self {
                position,
                origin,
                binding,
            })
        };
        match param {
            NativeParam::Value(ty) => value(ty, origin, position),
            NativeParam::Argument { position, ty } => value(ty, origin, position),
            NativeParam::Rest { position, ty } => value(ty, Parameter::NativeRest, position),
            NativeParam::Environment(id) => {
                let local = shapes.environment(id)?.record.into();
                Ok(Self {
                    position,
                    origin,
                    binding: BindingType::plain(local),
                })
            }
        }
    }
}

pub(super) struct Functions<'s> {
    pub(super) named: &'s indexmap::IndexMap<FuncId, Signature<'s>>,
    pub(super) solved: crate::engine::CallTargets<&'s Signature<'s>>,
}

#[derive(Clone, Copy)]
pub(super) enum Body<'s> {
    Initializer(&'s [Stmt]),
    Command,
    Source(&'s Function<'s>),
    Inline(&'s Function<'s>),
    Constructor(
        &'s crate::engine::program::InstanceClass<'s>,
        &'s Function<'s>,
    ),
    Native(&'s crate::engine::NativeBody),
}

pub(super) struct Signature<'s> {
    pub(super) body: Body<'s>,
    pub(super) name: Identifier,
    /// `async`: callers start it with `perry.async_call` and get a promise of `result`.
    pub(super) is_async: bool,
    pub(super) await_initialization: bool,
    pub(super) params: Vec<ParamSig<'s>>,
    pub(super) result: Option<BindingType>,
}

pub(super) struct CallParameters<'a, 's> {
    pub(super) fixed: &'a [ParamSig<'s>],
    pub(super) rest: Option<&'a ParamSig<'s>>,
    pub(super) arguments: Option<ArgumentsUse>,
    pub(super) class_environment: Option<crate::source::ClassId>,
}

impl<'s> Signature<'s> {
    fn native(shapes: &Shapes<'_>, function: &'s crate::engine::NativeFunction) -> Result<Self> {
        Ok(Self {
            name: identifier(&function.name)?,
            body: Body::Native(&function.body),
            await_initialization: false,
            is_async: function.is_async,
            params: function
                .params
                .iter()
                .enumerate()
                .map(|(index, &p)| ParamSig::native(shapes, p, Parameter::Native, index))
                .collect::<Result<_>>()?,
            result: shapes.solved_result(function.result, function.is_async)?,
        })
    }

    pub(super) fn source(&self) -> Option<&'s Function<'s>> {
        match self.body {
            Body::Source(f) | Body::Inline(f) | Body::Constructor(_, f) => Some(f),
            _ => None,
        }
    }

    pub(super) fn parameters(&self) -> CallParameters<'_, 's> {
        let (mut params, class_environment) = match self.params.split_last() {
            Some((param, rest)) if let Parameter::ClassEnvironment(id) = param.origin => {
                (rest, Some(id))
            }
            _ => (self.params.as_slice(), None),
        };
        while let Some((param, rest)) = params.split_last()
            && matches!(param.origin, Parameter::Capture(..))
        {
            params = rest;
        }
        let (params, arguments) = match params.split_last() {
            Some((param, rest)) if let Parameter::Arguments(_, usage) = param.origin => {
                (rest, Some(usage))
            }
            _ => (params, None),
        };
        let (fixed, rest) = match params.split_last() {
            Some((last, fixed)) if last.is_rest() => (fixed, Some(last)),
            _ => (params, None),
        };
        CallParameters {
            fixed,
            rest,
            arguments,
            class_environment,
        }
    }

    pub(super) fn carrier_results(&self) -> Vec<TypeHandle> {
        self.result.iter().map(|r| r.carrier).collect()
    }

    pub(super) fn wit_constraints(&self) -> Option<(Vec<TypeHandle>, Vec<TypeHandle>)> {
        (self.params.iter().any(|p| p.binding.integer.is_some())
            || self.result.is_some_and(|r| r.integer.is_some()))
        .then(|| {
            (
                self.params.iter().map(|p| p.binding.wit_type()).collect(),
                self.result.iter().map(|r| r.wit_type()).collect(),
            )
        })
    }
}

fn direct_export(
    signatures: &indexmap::IndexMap<FuncId, Signature<'_>>,
    adapter: FuncId,
    specialization: &crate::engine::Specialization,
) -> Option<FuncId> {
    use crate::engine::NativeBody;
    let export = signatures.get(&adapter)?;
    let Body::Native(&NativeBody::Export {
        target: hir_compat::Target::Function(instance),
        ..
    }) = export.body
    else {
        return None;
    };
    let id = specialization.instances.targets.instance(instance).ok()?;
    let target = signatures.get(&id)?;
    let bindings = |signature: &Signature<'_>| {
        (signature.params.iter())
            .map(|param| param.binding)
            .chain(signature.result)
            .collect::<Vec<_>>()
    };
    (matches!(target.body, Body::Source(_))
        && target.is_async == export.is_async
        && target.params.len() == export.params.len()
        && bindings(target) == bindings(export))
    .then_some(id)
}

pub(crate) fn build_module<'r>(
    ctx: &mut Context,
    plan: crate::engine::Planned<'_, 'r>,
) -> Result<LoweredProgram<'r>> {
    let crate::engine::Planned {
        declarations,
        mut decls,
        locations,
        ref specialization,
        exports,
        mut types,
        records,
    } = plan;
    let bodies = &specialization.bodies;
    let mut functions = HashMap::new();
    let mut command = None;
    let module = ModuleOp::new(ctx, identifier(&module_name(&declarations.name))?);
    if specialization.flags.error_views() {
        perry_mir::mark_error_views(ctx, module.get_operation());
    }
    for (id, instance) in bodies.classes.iter_enumerated() {
        if instance.mode.reflective() {
            decls.bind_reflection(ctx, &instance.declaration.name, id);
            decls.bind_reflection(ctx, &instance.name, id);
        }
        if !hir_compat::is_object_literal(&instance.name) {
            decls.bind_class(ctx, &instance.name, instance.declaration, id);
        }
    }
    let shapes = Shapes::new(
        module,
        &decls,
        locations,
        specialization,
        (&mut types, records),
    );
    perry_mir::set_caller_frames(ctx, &module, locations.caller_frames());
    let mut shapes = shapes.prepare(ctx);
    shapes.define_environments(ctx)?;
    let mut signatures = indexmap::IndexMap::new();
    for (function, class) in bodies.functions.values().map(|f| (f, None)).chain(
        bodies
            .classes
            .iter()
            .filter_map(|class| Some((class.constructor.as_ref()?, Some(class)))),
    ) {
        let display_name = locations.display_function_name(&function.name);
        let declaration = &specialization.templates[function.template];
        if declaration.is_generator {
            return Err(locations.annotate_caller(
                unsupported!("generator function {display_name} is not supported yet")
                    .with_fallback_span(locations.function_span(&function.name)),
                &function.name,
            ));
        }

        let mut params = Vec::with_capacity(declaration.params.len());
        if let Some(env) = function.environment {
            params.push(ParamSig::native(
                &shapes,
                NativeParam::Environment(env),
                Parameter::Environment(env),
                params.len(),
            )?);
        }
        if let Some(receiver) = function.receiver {
            params.push(ParamSig::native(
                &shapes,
                NativeParam::Value(receiver),
                Parameter::Receiver,
                params.len(),
            )?);
        }
        let prefix = params.len();
        for (idx, param) in declaration.params.iter().enumerate() {
            use crate::engine::Storage;
            let ty = match specialization
                .instances
                .storage(BodyOwner::Function(function.id), param.id)
            {
                Some(Storage::UnusedArgument | Storage::ErasedFunction { .. }) => continue,
                Some(Storage::Value(ty) | Storage::Boxed { ty, .. }) => ty,
                _ => bail_internal!("missing parameter layout for {display_name}"),
            };
            if param.is_rest
                && param.arguments_object.is_none()
                && declaration
                    .source_params()
                    .next_back()
                    .is_some_and(|last| last.id != param.id)
            {
                return Err(locations.annotate_caller(
                    shapes.annotate_local(
                        diag!(
                            codes::PARSE_ERROR,
                            "rest parameter must be last in {display_name}"
                        ),
                        param.id,
                    ),
                    &function.name,
                ));
            }
            let base = shapes.resolved_binding(ty).map_err(|error| {
                let source = declarations
                    .local(param.id)
                    .and_then(|span| locations.source_at(span.span.lo.0));
                let label = if source.is_some_and(|source| source.starts_with(['{', '['])) {
                    format!("{}", idx + 1)
                } else {
                    format!("'{}'", param.name)
                };
                let error = shapes
                    .annotate_local(error, param.id)
                    .with_note(format!("in parameter {label} of '{display_name}'"));
                locations.annotate_caller(error, &function.name)
            })?;

            params.push(ParamSig {
                position: prefix + idx,
                origin: if let Some(usage) = declaration.arguments
                    && param.arguments_object.is_some()
                {
                    Parameter::Arguments(param, usage)
                } else if let Some(index) = declaration.class_capture(idx) {
                    Parameter::Capture(param, index)
                } else {
                    Parameter::Source(param)
                },
                binding: base,
            });
        }
        if let Some(id) = declaration.class_environment() {
            params.push(ParamSig::native(
                &shapes,
                NativeParam::Value(Ty::DYNAMIC),
                Parameter::ClassEnvironment(id),
                params.len(),
            )?);
        }
        let result = shapes.function_result(function).map_err(|error| {
            let origin = locations.function_span(&function.name);
            let declaration = locations.declaration_span(&function.name);
            let note = format!("in return type of '{display_name}'");
            let error = if let Some(span) = declaration.filter(|span| Some(span) != origin.as_ref())
            {
                error
                    .with_fallback_span(origin.or_else(|| Some(span.clone())))
                    .with_spanned_note(span, note)
            } else {
                error.with_fallback_span(origin).with_note(note)
            };
            locations.annotate_caller(error, &function.name)
        })?;
        let body = if let Some(class) = class {
            Body::Constructor(class, function)
        } else if function.inline {
            Body::Inline(function)
        } else {
            Body::Source(function)
        };
        signatures.entry(function.id).or_insert(Signature {
            body,
            is_async: declaration.is_async,
            await_initialization: false,
            name: identifier(&function.name)?,
            params,
            result,
        });
    }
    for &(id, ref function) in &bodies.native {
        let annotate = |err: Diagnostic| {
            locations.annotate_caller(
                err.with_fallback_span(locations.function_span(&function.name)),
                &function.name,
            )
        };
        signatures
            .entry(id)
            .or_insert(Signature::native(&shapes, function).map_err(annotate)?);
    }
    let exports = (exports.into_iter())
        .map(|witness| {
            witness.try_map(|_, id| {
                let implementation = direct_export(&signatures, id, specialization);
                if let Some(direct) = implementation {
                    signatures.shift_remove(&id);
                    return Ok(direct);
                }
                Ok(id)
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let mut exported_functions = std::collections::HashSet::new();
    for witness in &exports {
        if let hir_compat::Witness::Export(_, id) = witness
            && let Some(signature) = signatures.get_mut(id)
        {
            signature.await_initialization = signature.is_async && declarations.has_top_level_await;
            exported_functions.insert(*id);
        }
    }
    let targets = Functions {
        named: &signatures,
        solved: specialization
            .instances
            .targets
            .bind(|id| signatures.get(&id)),
    };
    // Module initialization of named built-in imports (`Writable` from `node:stream`) has
    // nothing to run (calls lower it to nothing); without other statements there is no main
    // function. Built-in function objects are installed for code that runs: top-level
    // statements or exported functions.
    let statements = bodies.init.iter().any(|statement| {
        !matches!(statement, Stmt::Expr(Expr::Call { callee, .. })
            if hir_compat::is_import_initializer(callee))
    });
    let exported = exports
        .iter()
        .any(|witness| matches!(witness, hir_compat::Witness::Export(..)));
    let has_init = (exported && specialization.initializes_builtins())
        || specialization.instances.static_fields().next().is_some()
        || statements;
    if has_init {
        // Without exported functions, the top-level statements (with top-level `await`) form
        // the body of a command's `wasi:cli/run`. With exported functions they initialize the
        // module once before the first entry point, and `run` only awaits that initialization.
        let async_init = declarations.has_top_level_await;
        let settled = BindingType::plain(void_type(ctx));
        let mut entries = vec![Signature {
            body: Body::Initializer(bodies.init),
            name: identifier(if exported {
                perry_mir::INITIALIZER
            } else {
                MAIN
            })?,
            is_async: !exported || async_init,
            await_initialization: false,
            params: vec![],
            result: (!exported || async_init).then_some(settled),
        }];
        if exported {
            entries.push(Signature {
                body: Body::Command,
                name: identifier(MAIN)?,
                is_async: true,
                await_initialization: async_init,
                params: vec![],
                result: Some(settled),
            });
        }
        for signature in &entries {
            let func = FunctionBuilder::lower_body(ctx, signature, &targets, &mut shapes)
                .map_err(|err| err.with_internal_context("lowering top-level statements"))?;
            if !exported || matches!(signature.body, Body::Command) {
                command = Some(func);
            }
            module.append_operation(ctx, func.get_operation(), 0);
        }
    }
    for (&id, signature) in &signatures {
        let name = signature.name.as_ref();
        if matches!(signature.body, Body::Inline(_)) {
            continue;
        }
        let func =
            FunctionBuilder::lower_body(ctx, signature, &targets, &mut shapes).map_err(|e| {
                locations.annotate_caller(
                    e.with_fallback_span(locations.function_span(name))
                        .with_internal_context(format!("lowering function {name}")),
                    name,
                )
            })?;
        let (span, caller) = locations.definition(name);
        if let Some(span) = span {
            perry_mir::set_source_span(ctx, &func, &span);
        }
        if let Some(caller) = caller {
            perry_mir::set_caller_origin(ctx, &func, caller);
        }
        if let Some((params, results)) = signature.wit_constraints() {
            perry_mir::constrain_signature(ctx, &func, params, results);
        }
        if exported_functions.contains(&id) {
            perry_mir::set_exported(ctx, &func);
            functions.insert(id, func);
        }
        module.append_operation(ctx, func.get_operation(), 0);
    }
    let exports = exports
        .into_iter()
        .map(|witness| {
            use hir_compat::{ExportDeclaration, Witness};
            let (declaration, id) = match witness {
                Witness::Export(declaration, id) => (declaration, id),
                Witness::Command(entry) => {
                    return command
                        .map(|f| ExportTarget::Command(f, entry))
                        .ok_or_else(|| {
                            diag!(
                                codes::MISSING_EXPORT,
                                "wasi:cli/run requires an implementation or top-level statements"
                            )
                        });
                }
            };
            let &f = functions
                .get(&id)
                .ok_or_else(|| internal!("witness function was not emitted"))?;
            let (entry, annotations) = match declaration {
                ExportDeclaration::Destructor(name) => {
                    return Ok(ExportTarget::Destructor(f, name));
                }
                ExportDeclaration::Function(entry, annotations) => (Some(entry), annotations),
                ExportDeclaration::Source(_) => (None, Vec::new()),
            };
            let symbol = f.get_symbol_name(ctx);
            let name = locations.display_function_name(symbol.as_ref());
            Ok(ExportTarget::Function(
                f,
                entry,
                annotations
                    .into_iter()
                    .map(|span| {
                        span.and_then(|s| locations.span(s))
                            .or_else(|| locations.declaration_span(symbol.as_ref()))
                    })
                    .collect(),
                (name != symbol.as_ref()).then(|| name.to_owned()),
            ))
        })
        .collect::<Result<_>>()?;
    Ok(LoweredProgram { module, exports })
}

fn module_name(name: &str) -> String {
    let name: String = name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    if name.is_empty() || name.starts_with(|c: char| c.is_ascii_digit()) {
        format!("m_{name}")
    } else {
        name
    }
}
