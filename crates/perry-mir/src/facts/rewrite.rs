//! Representation rewriting after ProgramFacts has converged.
use super::{
    ArgumentDomain, Constraint, ContextId, Integer, MirInteger, ProgramFacts, SPECIALIZATION,
    Specializations, WIT_SIGNATURE, comparison_domain, literal,
};
use crate::{
    diagnostics::internal,
    optional::UnwrapOp,
    rows::Rows,
    scalar::NumericCastOp,
    semantics::OperationKind,
    types::{OptionalType, PromiseType},
};
use pliron::{
    builtin::{
        attributes::{FPDoubleAttr, IdentifierAttr, TypeAttr},
        op_interfaces::{OneResultInterface, SymbolOpInterface},
        ops::{ConstantOp, FuncOp},
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    context::{Context, Ptr},
    identifier::Legaliser,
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
    utils::table::{HMap, IMap, ISet},
    value::Value,
};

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
    if specializations != 0 {
        prune_unreachable_originals(root, ctx);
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
struct Implementation<'a> {
    context: ContextId,
    /// None for a context that keeps the types, and thus the body, of its function.
    plan: Option<&'a ContextPlan>,
    function: FuncOp,
    mapping: IrMapping,
    arguments: Vec<TypeHandle>,
    results: Vec<TypeHandle>,
}

crate::rows::row_ids!(ImplementationId);

/// Unique implementations and the implementation chosen for each reachable context.
#[derive(Default)]
struct Implementations<'a> {
    unique: Rows<ImplementationId, Implementation<'a>>,
    of: HMap<ContextId, ImplementationId>,
}

impl Implementations<'_> {
    fn of(&self, id: ContextId) -> Result<&Implementation<'_>> {
        self.of
            .get(&id)
            .map(|&chosen| &self.unique[chosen])
            .ok_or_else(|| internal("a reachable context has no implementation"))
    }
}

fn takes_integer(
    ctx: &Context,
    state: &super::State,
    value: Value,
    kind: Option<OperationKind>,
) -> bool {
    use crate::intrinsics::Intrinsic;
    let ty = value.get_type(ctx);
    let stored = crate::typed::<PromiseType>(ctx, ty).map_or(ty, |ty| ty.deref(ctx).value());
    if stored.deref(ctx).is::<OptionalType>() {
        return false;
    }
    match kind {
        Some(OperationKind::Project(_) | OperationKind::Load | OperationKind::Await) => false,
        Some(OperationKind::Intrinsic(intrinsic)) => {
            matches!(intrinsic, Intrinsic::BytesAt | Intrinsic::ParseInt)
                || intrinsic.word_operator().is_some()
                || intrinsic.preserves_integers()
                    && value.defining_op().is_some_and(|op| {
                        op.deref(ctx)
                            .operands()
                            .all(|input| state.representation(input).is_some())
                    })
        }
        _ => true,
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
    let reachable = crate::reachable(roots.keys().copied().collect(), |id, visit| {
        analysis.callees(id).for_each(visit)
    });
    let plans = reachable
        .iter()
        .map(|&id| (id, ContextPlan::new(ctx, analysis, id)))
        .collect::<IMap<_, _>>();
    let changed = changed_contexts(analysis, &plans);
    let mut implementations = Implementations::default();
    let mut groups: IMap<&BodyPlan, Vec<sharing::Group>> = IMap::default();
    for id in analysis.keys.ids() {
        let Some(plan) = plans.get(&id) else {
            continue;
        };
        let key = &analysis.keys[id];
        let body = &analysis.bodies[key.body];
        let plan = changed.contains(&id).then_some(plan);
        if let Some(plan) = plan
            && !roots.contains_key(&id)
        {
            let next = implementations.unique.next_id();
            let peers = groups.entry(&plan.body).or_default();
            let chosen = sharing::place(peers, &key.signature.args, next);
            if chosen != next {
                implementations.of.insert(id, chosen);
                continue;
            }
        }
        let (arguments, results) = if let Some(plan) = plan {
            (plan.arguments.clone(), plan.body.results.clone())
        } else {
            let signature = body.signature.deref(ctx);
            (signature.arg_types(), signature.res_types())
        };
        let chosen = implementations.unique.push(Implementation {
            context: id,
            plan,
            function: body.function,
            mapping: IrMapping::new(),
            arguments,
            results,
        });
        implementations.of.insert(id, chosen);
    }
    for group in groups.into_values().flatten() {
        let implementation = &mut implementations.unique[group.implementation];
        for (ty, domain) in implementation.arguments.iter_mut().zip(group.signature) {
            if let ArgumentDomain::Integer(integer) = domain {
                *ty = integer.ty(ctx);
            }
        }
    }
    for implementation in implementations.unique.values_mut() {
        if implementation.plan.is_some() {
            clone_implementation(ctx, analysis, &mut rewriter, implementation)?;
        }
    }
    for implementation in implementations.unique.values() {
        if let Some(plan) = implementation.plan {
            operands::rewrite_implementation(
                ctx,
                analysis,
                &mut rewriter,
                &implementations,
                implementation,
                plan,
            )?;
        }
    }
    // The plan still refers to the original status reads. Replace them only after
    // rewriting the copies and before an entry function can be erased.
    for implementation in implementations.unique.values() {
        let original = analysis.body(implementation.context).function;
        if implementation.plan.is_some()
            && let Some(sites) = receivers.get(&original)
        {
            for op in sites {
                let copy = implementation
                    .mapping
                    .lookup_op(op.get_operation())
                    .and_then(|copy| Operation::get_op::<UnwrapOp>(copy, ctx))
                    .ok_or_else(|| internal("a specialized copy lost a receiver"))?;
                crate::receivers::apply(ctx, copy);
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
        let implementation = implementations.of(id)?;
        if !original
            .get_operation()
            .deref(ctx)
            .attributes
            .0
            .contains_key(&WIT_SIGNATURE)
            && analysis.states[id].callers.is_empty()
            && analysis
                .context_of(original.get_operation())
                .is_none_or(|generic| !reachable.contains(&generic))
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

/// After specialization redirects entries to specialized implementations, remove private
/// unspecialized functions that became unreachable. Unreachable WIT-constrained originals retain
/// their symbol, signature, and `perry_specialization` attribute as minimal stubs so export
/// finalization can still resolve them without pinning dead unspecialized callees.
fn prune_unreachable_originals(root: Ptr<Operation>, ctx: &mut Context) {
    let all = crate::functions(root, ctx);
    let mut entry_roots = ISet::default();
    for &f in &all {
        let name = f.get_symbol_name(ctx);
        if super::wit_signature(ctx, &f).is_some() {
            entry_roots.insert(super::specialized_implementation(ctx, &f));
        } else if super::is_entry(ctx, &f) {
            entry_roots.insert(name);
            entry_roots.insert(super::specialized_implementation(ctx, &f));
        }
    }
    if entry_roots.is_empty() {
        return;
    }
    let active = pliron_control::reachable_symbols(ctx, &all, entry_roots);
    for &f in &all {
        let name = f.get_symbol_name(ctx);
        if active.contains(&name) {
            continue;
        }
        if super::wit_signature(ctx, &f).is_some()
            && f.get_operation()
                .deref(ctx)
                .attributes
                .0
                .contains_key(&SPECIALIZATION)
        {
            stub_specialized_original(ctx, f);
        } else {
            Operation::erase(f.get_operation(), ctx);
        }
    }
}

fn stub_specialized_original(ctx: &mut Context, function: FuncOp) {
    use pliron::{
        basic_block::BasicBlock, builtin::op_interfaces::OneRegionInterface,
        linked_list::ContainsLinkedList,
    };
    let region = function.get_region(ctx);
    let blocks: Vec<_> = region.deref(ctx).iter(ctx).collect();
    for &block in &blocks {
        BasicBlock::drop_all_uses(block, ctx);
    }
    for block in blocks {
        BasicBlock::erase(block, ctx);
    }
    let (arg_types, res_types) = {
        let ty = function.get_type(ctx).deref(ctx);
        (ty.arg_types(), ty.res_types())
    };
    let entry = BasicBlock::new(ctx, None, arg_types);
    entry.insert_at_front(region, ctx);
    let mut results = Vec::with_capacity(res_types.len());
    for ty in res_types {
        let undef = crate::locals::UndefOp::new(ctx, ty);
        undef.get_operation().insert_at_back(entry, ctx);
        results.push(undef.get_result(ctx));
    }
    crate::control::ReturnOp::new(ctx, results)
        .get_operation()
        .insert_at_back(entry, ctx);
}

/// Reachable specialized contexts whose types change, plus their specialized callers, which
/// must call the rewritten clone.
fn changed_contexts(
    analysis: &ProgramFacts,
    plans: &IMap<ContextId, ContextPlan>,
) -> ISet<ContextId> {
    let roots = plans
        .iter()
        .filter_map(|(&id, plan)| (analysis.keys[id].specialize && plan.changed).then_some(id));
    crate::reachable(roots.collect(), |id, visit| {
        let callers = analysis.specialized_callers(id);
        let reachable = callers.filter(|caller| plans.contains_key(caller));
        reachable.for_each(visit)
    })
}

/// Clones the context's function next to the original and gives it the specialized signature.
fn clone_implementation(
    ctx: &mut Context,
    analysis: &ProgramFacts,
    rewriter: &mut IRRewriter<DummyListener>,
    implementation: &mut Implementation,
) -> Result<()> {
    let id = implementation.context;
    let body = analysis.body(id);
    let cloned = clone_operation(
        body.function.get_operation(),
        ctx,
        rewriter,
        &mut implementation.mapping,
    );
    let function = Operation::get_op::<FuncOp>(cloned, ctx)
        .ok_or_else(|| internal("a specialized copy is no function"))?;
    // Legalising a prefix of identifier characters plus an existing identifier is
    // the identity, so names stay as before without a fallible conversion.
    let orig_name = body.function.get_symbol_name(ctx);
    let mut name = Legaliser::default().legalise(&format!("__perry_integer_{}_{orig_name}", id.0));
    while analysis.names.contains_key(&name) {
        name = Legaliser::default().legalise(&format!("_{name}"));
    }
    function.set_symbol_name(ctx, name);
    cloned.deref_mut(ctx).attributes.0.remove(&WIT_SIGNATURE);
    cloned.insert_after(ctx, body.function.get_operation());
    implementation.function = function;
    set_signature(ctx, implementation);
    Ok(())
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
