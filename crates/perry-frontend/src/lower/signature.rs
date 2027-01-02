//! Calling conventions after selection of the concrete instances.
use super::*;
use crate::engine::NativeParam;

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

    pub(super) fn native(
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

pub(super) struct Definitions<'s> {
    pub(super) plan: &'s crate::engine::Specialization<'s>,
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

/// The trailing singleton arguments and result have no run-time carrier.
#[derive(Default)]
pub(super) struct References {
    pub(super) parameters: Vec<(usize, FuncId)>,
    pub(super) result: Option<FuncId>,
}

pub(super) struct Signature<'s> {
    pub(super) references: References,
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
    pub(super) fn native(
        shapes: &Shapes<'_>,
        function: &'s crate::engine::NativeFunction,
    ) -> Result<Self> {
        Ok(Self {
            name: identifier(&function.name)?,
            references: References::default(),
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

    pub(super) fn instance(
        &self,
        plan: &crate::engine::Specialization<'_>,
    ) -> Option<perry_mir::Instance> {
        let Body::Source(function) = self.body else {
            return None;
        };
        let template = &plan.templates[function.template];
        Some(perry_mir::Instance {
            function: template.func_id,
            specialization: function.id,
        })
    }

    pub(super) fn arguments(&self) -> Option<perry_mir::Parameters> {
        use perry_mir::Argument;
        let environment = usize::from(matches!(
            self.params.first().map(|p| p.origin),
            Some(Parameter::Environment(_))
        ));
        let position = |p| u32::try_from(p).ok().map(Argument::Parameter);
        let args = self.params.iter().map(|p| match p.origin {
            Parameter::Environment(_) => Some(Argument::Environment),
            Parameter::Source(_) => position(p.position.checked_sub(environment)?),
            _ => None,
        });
        let references = self.references.parameters.iter().map(|&(i, _)| position(i));
        Some(perry_mir::Parameters(
            args.chain(references).collect::<Option<_>>()?,
        ))
    }

    pub(super) fn results(&self, ctx: &Context) -> Vec<TypeHandle> {
        self.result
            .iter()
            .map(|r| r.carrier)
            .chain(
                self.references
                    .result
                    .map(|id| perry_mir::FuncRefType::get(ctx, id).into()),
            )
            .collect()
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

pub(super) enum Invocation {
    Call(Option<Value>),
    Construct(Value),
    Super(Value),
}

pub(super) enum CallArguments<'s, 'v> {
    Expressions(Arguments<'s>),
    Values(&'v [Value]),
}

/// The result of an inlined call. The frontend types every inline callable's result, so
/// lowering never infers one from the returned values.
#[derive(Clone, Copy)]
pub(super) enum InlineResult {
    Void,
    Declared(TypeHandle),
}
