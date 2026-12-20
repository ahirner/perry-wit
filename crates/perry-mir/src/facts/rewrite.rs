//! Representation rewriting after ProgramFacts has converged.
use super::{
    ArgumentDomain, Constraint, Fact, Integer, MirInteger, ProgramFacts, SPECIALIZATION,
    Specializations, WIT_SIGNATURE, comparison_domain, literal,
};
use crate::{
    attrs::BinaryKind,
    calls::{AsyncCallOp, AwaitOp, CallOp},
    collections::{ArrayAtOp, ArrayGetOp},
    control::ReturnOp,
    heap::FieldGetOp,
    locals::LoadOp,
    optional::{OptionalCastOp, ToNumberOp, UnwrapOp, WrapOp},
    scalar::{BinaryOp, CompareOp, NumericCastOp},
    types::{ArrayType, OptionalType, PromiseType, RecordType},
};
use pliron::{
    builtin::{
        attributes::{IdentifierAttr, IntegerAttr, TypeAttr},
        op_interfaces::{OneResultInterface, SymbolOpInterface},
        ops::{ConstantOp, FuncOp},
        type_interfaces::FunctionTypeInterface,
        types::{FunctionType, IntegerType},
    },
    context::{Context, Ptr},
    identifier::{Identifier, Legaliser},
    irbuild::{
        cloning::{IrMapping, clone_operation},
        inserter::{Inserter, OpInsertionPoint},
        listener::DummyListener,
        rewriter::{IRRewriter, Rewriter},
    },
    op::Op,
    operation::Operation,
    pass::{AnalysisManager, PassResult},
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    utils::apint::{APInt, bw},
    value::Value,
};
use std::collections::{HashMap, HashSet};

mod operands;
mod plan;
mod sharing;
use plan::{BodyPlan, ContextPlan};

pub(crate) fn specialize(
    root: Ptr<Operation>,
    ctx: &mut Context,
    analyses: &mut AnalysisManager,
) -> Result<PassResult> {
    let plan = analyses.get_analysis::<Specializations>(root, ctx)?;
    let analysis = &plan.facts;
    let receivers = crate::receivers::prove_receivers(root, ctx, analysis)?;
    let changed = !receivers.is_empty();
    let specializations = rewrite(ctx, &plan, receivers)?;
    if !plan.roots.is_empty() {
        verify_lossless_module(root, ctx, &plan)?;
    }
    let previous = crate::pipeline::optimization_statistics(root, ctx);
    root.deref_mut(ctx).attributes.set(
        crate::pipeline::STATISTICS.clone(),
        crate::attrs::OptimizationStatistics {
            numeric_contexts: analysis.keys.len() as u64,
            constraint_visits: analysis.constraint_visits as u64,
            summarized_heap_sets: analysis.summarized_heap_sets as u64,
            summarized_contexts: analysis.summarized_contexts as u64,
            range_widenings: analysis.range_widenings as u64,
            specializations: specializations as u64,
            cleanup_rounds: 0,
            parse_stringify_rewrites: previous.parse_stringify_rewrites,
            parse_stringify_missed: previous.parse_stringify_missed,
        },
    );
    let mut result = PassResult::default();
    result.ir_changed = (changed || specializations != 0).into();
    Ok(result)
}

/// A function body shared by contexts with the same conversions and compatible parameters.
struct Implementation {
    function: FuncOp,
    mapping: IrMapping,
    arguments: Vec<TypeHandle>,
    results: Vec<TypeHandle>,
    primary_context: usize,
}

/// Unique implementations and the implementation chosen for each reachable context.
#[derive(Default)]
struct Implementations {
    unique: Vec<Implementation>,
    of: HashMap<usize, usize>,
}

impl Implementations {
    fn of(&self, id: usize) -> &Implementation {
        &self.unique[self.of[&id]]
    }
}

pub(super) enum Projection {
    Field(FieldGetOp),
    Element { optional: bool },
    Present,
    Wrap,
    Cast,
}

impl Projection {
    fn of(ctx: &Context, op: Ptr<Operation>) -> Option<Self> {
        if let Some(get) = Operation::get_op::<FieldGetOp>(op, ctx) {
            Some(Self::Field(get))
        } else if crate::is_any::<(ArrayAtOp, ArrayGetOp)>(ctx, op) {
            Some(Self::Element {
                optional: Operation::is_op::<ArrayGetOp>(op, ctx),
            })
        } else if crate::is_any::<(UnwrapOp, ToNumberOp)>(ctx, op) {
            Some(Self::Present)
        } else if Operation::is_op::<OptionalCastOp>(op, ctx) {
            Some(Self::Cast)
        } else if Operation::is_op::<WrapOp>(op, ctx) {
            Some(Self::Wrap)
        } else {
            None
        }
    }

    fn payload(&self, ctx: &Context, base: TypeHandle) -> Option<TypeHandle> {
        match self {
            Self::Field(get) => Some(
                base.deref(ctx)
                    .downcast_ref::<RecordType>()?
                    .field(&get.field(ctx))?
                    .1,
            ),
            Self::Element { .. } => Some(base.deref(ctx).downcast_ref::<ArrayType>()?.element()),
            Self::Present | Self::Cast => crate::optional::optional_value(ctx, base),
            Self::Wrap => Some(base),
        }
    }

    pub(super) fn project(
        &self,
        ctx: &Context,
        base: TypeHandle,
        ty: TypeHandle,
    ) -> Option<TypeHandle> {
        let payload = self.payload(ctx, base)?;
        let absence = match self {
            Self::Element { optional: true } => crate::Absence::Undefined,
            Self::Wrap | Self::Cast => crate::optional::absence(ctx, ty)?,
            _ => return Some(payload),
        };
        Some(OptionalType::get_with(ctx, payload, absence).into())
    }
}

pub(super) enum Retyping {
    Scalar,
    Numeric,
    Keep,
    Project(Value, Projection),
}

impl Retyping {
    pub(super) fn of(ctx: &Context, state: &super::State, value: Value) -> Self {
        use crate::intrinsics::Intrinsic;
        let mut rule = if value.get_type(ctx).deref(ctx).is::<OptionalType>() {
            Self::Numeric
        } else {
            Self::Scalar
        };
        let Some(op) = value.defining_op() else {
            return rule;
        };
        if let Some(read) = Projection::of(ctx, op) {
            return Self::Project(op.deref(ctx).get_operand(0), read);
        }
        if crate::is_any::<(LoadOp, AwaitOp, crate::ForwardOp)>(ctx, op) {
            return Self::Keep;
        }
        let Some(intrinsic) = crate::intrinsics::intrinsic_of(ctx, op) else {
            return rule;
        };
        if matches!(
            intrinsic,
            Intrinsic::BigIntNegate | Intrinsic::BytesAt | Intrinsic::ParseInt
        ) || intrinsic.int32_operands()
        {
            return rule;
        }
        if !intrinsic.preserves_integers() {
            return Self::Keep;
        }
        for input in op.deref(ctx).operands() {
            if state.representation(input).is_none() {
                if state.fact(input) == Fact::Numeric {
                    return Self::Numeric;
                }
                rule = Self::Keep;
            }
        }
        rule
    }
}

fn rewrite(
    ctx: &mut Context,
    info: &Specializations,
    receivers: crate::receivers::Receivers,
) -> Result<usize> {
    let Specializations {
        facts: analysis,
        roots,
    } = info;
    let mut rewriter = IRRewriter::<DummyListener>::default();
    // Contexts called, transitively, from the specialized roots.
    let reachable = crate::reachable(roots.keys().copied(), |id| {
        analysis.states[id]
            .calls
            .values()
            .filter_map(|link| link.child())
    });
    let plans = reachable
        .iter()
        .map(|&id| {
            ContextPlan::new(ctx, analysis, id, roots.contains_key(&id)).map(|plan| (id, plan))
        })
        .collect::<Result<HashMap<_, _>>>()?;
    let changed = changed_contexts(analysis, &plans);
    let mut implementations = Implementations::default();
    let mut groups: HashMap<&BodyPlan, Vec<sharing::Group>> = HashMap::new();
    for (id, key) in analysis
        .keys
        .iter()
        .enumerate()
        .filter(|(id, _)| reachable.contains(id))
    {
        let body = &analysis.bodies[&key.function];
        let plan = &plans[&id];
        let next = implementations.unique.len();
        if changed.contains(&id) && !roots.contains_key(&id) {
            let peers = groups.entry(&plan.body).or_default();
            let chosen = sharing::place(peers, &key.signature.args, next);
            if chosen != next {
                implementations.of.insert(id, chosen);
                continue;
            }
        }
        let implementation = Implementation {
            function: body.function,
            mapping: IrMapping::new(),
            arguments: if changed.contains(&id) {
                plan.arguments.clone()
            } else {
                body.signature.deref(ctx).arg_types()
            },
            results: if changed.contains(&id) {
                plan.body.results.clone()
            } else {
                body.signature.deref(ctx).res_types()
            },
            primary_context: id,
        };
        implementations.unique.push(implementation);
        implementations.of.insert(id, next);
    }
    for group in groups.into_values().flatten() {
        let implementation = &mut implementations.unique[group.implementation];
        for (ty, domain) in implementation.arguments.iter_mut().zip(group.signature) {
            if let ArgumentDomain::Integer(integer) = domain {
                *ty = integer.ty(ctx);
            }
        }
    }
    for implementation in &mut implementations.unique {
        if changed.contains(&implementation.primary_context) {
            clone_implementation(ctx, analysis, &mut rewriter, implementation);
        }
    }
    for implementation in &implementations.unique {
        if changed.contains(&implementation.primary_context) {
            operands::rewrite_implementation(
                ctx,
                analysis,
                &mut rewriter,
                &implementations,
                implementation,
                &plans[&implementation.primary_context],
            )?;
        }
    }
    for &id in &reachable {
        if analysis.keys[id].specialize {
            let implementation = implementations.of(id);
            verify_lossless_context(
                ctx,
                analysis,
                id,
                implementation.function,
                Some(&implementation.mapping),
                roots.contains_key(&id),
            )?;
        }
    }
    // The plan still refers to the original status reads. Replace them only after
    // rewriting the copies and before an entry function can be erased.
    for implementation in &implementations.unique {
        let id = implementation.primary_context;
        let original = analysis.bodies[&analysis.keys[id].function].function;
        if changed.contains(&id)
            && let Some(sites) = receivers.get(&original)
        {
            for op in sites {
                let copy = implementation
                    .mapping
                    .lookup_op(op.get_operation())
                    .expect("cloned receiver");
                crate::receivers::apply(ctx, Operation::get_op::<UnwrapOp>(copy, ctx).unwrap());
            }
        }
    }
    for op in receivers.values().flatten().copied() {
        crate::receivers::apply(ctx, op);
    }
    for (&id, &original) in roots {
        if !changed.contains(&id) {
            continue;
        }
        let implementation = implementations.of(id);
        if !original
            .get_operation()
            .deref(ctx)
            .attributes
            .0
            .contains_key(&WIT_SIGNATURE)
            && analysis.states[id].callers.is_empty()
            && analysis
                .generic
                .get(&original.get_operation())
                .is_none_or(|gid| !reachable.contains(gid))
        {
            let orig_name = original.get_symbol_name(ctx);
            Operation::erase(original.get_operation(), ctx);
            implementation.function.set_symbol_name(ctx, orig_name);
            continue;
        }
        crate::calls::set_specialized_entry(ctx, &implementation.function);
        let name = implementation.function.get_symbol_name(ctx);
        original
            .get_operation()
            .deref_mut(ctx)
            .attributes
            .set(SPECIALIZATION.clone(), IdentifierAttr::new(name));
    }
    Ok(changed.len())
}

/// Reachable specialized contexts whose types change, plus their specialized callers, which
/// must call the rewritten clone.
fn changed_contexts(
    analysis: &ProgramFacts,
    plans: &HashMap<usize, ContextPlan>,
) -> HashSet<usize> {
    let roots = plans
        .iter()
        .filter_map(|(&id, plan)| (analysis.keys[id].specialize && plan.changed).then_some(id));
    crate::reachable(roots, |id| {
        analysis.states[id]
            .callers
            .iter()
            .filter_map(|&(caller, _)| {
                (analysis.keys[caller].specialize && plans.contains_key(&caller)).then_some(caller)
            })
    })
}

/// Clones the context's function next to the original and gives it the specialized signature.
fn clone_implementation(
    ctx: &mut Context,
    analysis: &ProgramFacts,
    rewriter: &mut IRRewriter<DummyListener>,
    implementation: &mut Implementation,
) {
    let id = implementation.primary_context;
    let key = &analysis.keys[id];
    let body = &analysis.bodies[&key.function];
    let cloned = clone_operation(
        body.function.get_operation(),
        ctx,
        rewriter,
        &mut implementation.mapping,
    );
    let function = Operation::get_op::<FuncOp>(cloned, ctx).expect("cloned function");
    // Legalising a prefix of identifier characters plus an existing identifier is
    // the identity, so names stay as before without a fallible conversion.
    let mut name = Legaliser::default().legalise(&format!("__perry_integer_{id}_{}", key.function));
    while analysis.bodies.contains_key(&name) {
        name = Legaliser::default().legalise(&format!("_{name}"));
    }
    function.set_symbol_name(ctx, name);
    cloned.deref_mut(ctx).attributes.0.remove(&WIT_SIGNATURE);
    cloned.insert_after(ctx, body.function.get_operation());
    implementation.function = function;
    set_signature(ctx, implementation);
}

/// Writes the implementation's argument and result types onto its function and entry block.
fn set_signature(ctx: &mut Context, imp: &Implementation) {
    let signature = FunctionType::get(ctx, imp.arguments.clone(), imp.results.clone());
    imp.function
        .set_attr_builtin_func_type(ctx, TypeAttr::new(signature.into()));
    let entry = imp.function.get_entry_block(ctx);
    for (index, &ty) in imp.arguments.iter().enumerate() {
        let argument = entry.deref(ctx).get_argument(index);
        argument.set_type(ctx, ty);
    }
}

#[derive(Debug, thiserror::Error)]
#[error("lossless representation violated: {0}")]
pub(crate) struct LosslessRepresentationErr(pub String);

fn is_fp64_carrier(ctx: &Context, ty: TypeHandle) -> bool {
    let inner = crate::optional::present_type(ctx, ty);
    inner.deref(ctx).is::<pliron::builtin::types::FP64Type>()
}

/// Verifies that no specialized function in `root` backs a `Fact::Numeric` or 64-bit integer
/// value or aggregate slot with a lossy `builtin.fp64` carrier.
pub(crate) fn verify_lossless_module(
    root: Ptr<Operation>,
    ctx: &Context,
    info: &Specializations,
) -> Result<()> {
    let analysis = &info.facts;
    let funcs: HashMap<Identifier, FuncOp> = crate::aggregates::functions(root, ctx)
        .into_iter()
        .map(|f| (f.get_symbol_name(ctx), f))
        .collect();
    // A root or its specialization missing from the module would go unverified.
    let function = |name: &Identifier| {
        funcs.get(name).copied().map_or_else(
            || {
                pliron::verify_err!(
                    pliron::location::Location::Unknown,
                    LosslessRepresentationErr(format!("no function `{name}` to verify"))
                )
            },
            Ok,
        )
    };
    for &id in info.roots.keys() {
        let original = function(&analysis.keys[id].function)?;
        let func = function(&super::specialized_implementation(ctx, &original))?;
        verify_lossless_context(ctx, analysis, id, func, None, true)?;
    }
    Ok(())
}

/// Verifies that no active function in `root` contains an operation whose lossless
/// (`perry.numeric` or 64-bit integer) result or field/element projection was degraded
/// to a `builtin.fp64` carrier after all MIR passes complete.
pub(crate) fn verify_lossless_operations(root: Ptr<Operation>, ctx: &Context) -> Result<()> {
    let active = crate::reachable_functions(ctx, root, |func| {
        (super::wit_signature(ctx, func).is_some() || super::is_entry(ctx, func))
            .then(|| super::specialized_implementation(ctx, func))
    });
    active
        .into_iter()
        .try_for_each(|func| verify_lossless_function_ops(ctx, func))
}

fn is_lossless_type(ctx: &Context, ty: TypeHandle) -> bool {
    let inner = crate::optional::present_type(ctx, ty);
    inner.deref(ctx).is::<crate::types::NumericType>()
        || Integer::from_type(ctx, inner).is_some_and(|d| Fact::Integer(d).needs_lossless_64())
}

fn verify_lossless_function_ops(ctx: &Context, function: FuncOp) -> Result<()> {
    for op in crate::aggregates::operations(ctx, &function) {
        if let Some(projection) = lossless_projection(ctx, op)
            && is_fp64_carrier(ctx, op.deref(ctx).get_result(0).get_type(ctx))
        {
            return pliron::verify_err!(
                function.loc(ctx).clone(),
                LosslessRepresentationErr(format!("{projection} degraded to f64 carrier"))
            );
        }
    }
    Ok(())
}

/// What `op`'s result projects when that is lossless: a `parseInt` result, a field or element
/// of a lossless type, or a lossless value moved into or out of an optional.
fn lossless_projection(ctx: &Context, op: Ptr<Operation>) -> Option<String> {
    let operand = || op.deref(ctx).get_operand(0).get_type(ctx);
    if crate::intrinsics::intrinsic_of(ctx, op) == Some(crate::intrinsics::Intrinsic::ParseInt) {
        return Some("ParseInt result".into());
    }
    let read = Projection::of(ctx, op)?;
    let payload = read.payload(ctx, operand())?;
    is_lossless_type(ctx, payload).then(|| match read {
        Projection::Field(get) => format!("field_get of lossless field `{}`", get.field(ctx)),
        _ => format!("{} of lossless value", Operation::get_opid(op, ctx)),
    })
}

fn verify_lossless_context(
    ctx: &Context,
    analysis: &ProgramFacts,
    id: usize,
    function: FuncOp,
    mapping: Option<&IrMapping>,
    is_root: bool,
) -> Result<()> {
    let loc = function.loc(ctx);
    let fail = |message: String| -> Result<()> {
        pliron::verify_err!(loc.clone(), LosslessRepresentationErr(message))
    };
    let key = &analysis.keys[id];
    let state = &analysis.states[id];
    let body = &analysis.bodies[&key.function];
    let entry = function.get_entry_block(ctx);
    let orig_arg_types = body.signature.deref(ctx).arg_types();
    for (pos, &param) in body.parameters.iter().enumerate() {
        let orig_arg_ty = orig_arg_types[pos];
        let arg_ty = entry.deref(ctx).get_argument(pos).get_type(ctx);
        let wide = key
            .signature
            .args
            .get(pos)
            .and_then(|a| a.integer())
            .is_some_and(|d| Fact::Integer(d).needs_lossless_64());
        if wide && is_fp64_carrier(ctx, arg_ty) {
            return fail(format!("64-bit parameter {pos} has f64 carrier"));
        }
        if orig_arg_ty.deref(ctx).is::<PromiseType>() {
            continue;
        }
        if state.fact(param) == Fact::Numeric && is_fp64_carrier(ctx, arg_ty) {
            return fail(format!("Fact::Numeric parameter {pos} has f64 carrier"));
        }
        if let Some(&cell) = state.heap_values.get(&param) {
            analysis.verify_cell_layout_lossless(ctx, &loc, arg_ty, cell)?;
        }
    }
    let orig_res_types = body.signature.deref(ctx).res_types();
    let actual_res_types = function.get_type(ctx).deref(ctx).res_types();
    for (pos, res_fact) in state.results.iter().enumerate() {
        let orig_ty = orig_res_types[pos];
        let actual_ty = actual_res_types[pos];
        if (!is_root || super::heap::aggregate(ctx, orig_ty))
            && !orig_ty.deref(ctx).is::<PromiseType>()
        {
            if res_fact.facts.domain.needs_lossless_64() && is_fp64_carrier(ctx, actual_ty) {
                let domain = res_fact.facts.domain;
                return fail(format!("result {pos} with {domain:?} has f64 carrier"));
            }
            if let Some(cell) = res_fact.heap {
                analysis.verify_cell_layout_lossless(ctx, &loc, actual_ty, cell)?;
            }
        }
    }
    if let Some(mapping) = mapping {
        let live_values: HashSet<_> = crate::function_values(ctx, &function);
        let values = state.values.keys().chain(
            state
                .heap_values
                .keys()
                .filter(|value| !state.values.contains_key(*value)),
        );
        for &orig_val in values {
            if body.parameters.contains(&orig_val) {
                continue;
            }
            let mapped = mapping.lookup_value(orig_val).unwrap_or(orig_val);
            if !live_values.contains(&mapped) {
                continue;
            }
            if orig_val.get_type(ctx).deref(ctx).is::<PromiseType>() {
                continue;
            }
            let actual_ty = mapped.get_type(ctx);
            if is_fp64_carrier(ctx, actual_ty) {
                if state
                    .representation(orig_val)
                    .is_some_and(|d| Fact::Integer(d).needs_lossless_64())
                    && matches!(Retyping::of(ctx, state, orig_val), Retyping::Scalar)
                {
                    return fail("64-bit integer SSA value degraded to f64 carrier".into());
                }
                if analysis.definition_domain(ctx, id, orig_val) == Fact::Numeric {
                    let fn_name = function.get_symbol_name(ctx);
                    let def_op = orig_val.defining_op().map_or_else(
                        || "block_arg".to_string(),
                        |op| Operation::get_opid(op, ctx).to_string(),
                    );
                    return fail(format!(
                        "Fact::Numeric SSA value ({def_op} in {fn_name}) degraded to f64 carrier"
                    ));
                }
            }
            if let Some(&cell) = state.heap_values.get(&orig_val) {
                analysis.verify_cell_layout_lossless(ctx, &loc, actual_ty, cell)?;
            }
        }
    }
    verify_lossless_function_ops(ctx, function)
}
