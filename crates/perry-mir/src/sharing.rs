use crate::routing::{Boundary, Comparison, Edge, Routing};
use crate::{block_operations, calls, facts, functions};
use pliron::{
    builtin::{
        attributes::IdentifierAttr,
        op_interfaces::{OneRegionInterface, SymbolOpInterface},
        ops::FuncOp,
    },
    context::{Context, Ptr},
    irbuild::{
        cloning::IrMapping,
        equivalence::{EqResult, IGNORE_LOC_NAMES, region_eq, region_hash},
    },
    op::Op,
    operation::Operation,
    pass::{AnalysisManager, PassResult},
    result::Result,
    utils::table::HMap,
};

pub(crate) fn boundary(ctx: &Context, f: &FuncOp) -> Boundary {
    Boundary {
        entry: facts::is_entry(ctx, f),
        wit: facts::wit_signature(ctx, f).is_some(),
        specialized: calls::is_specialized_entry(ctx, f),
        atomic: calls::is_atomic_construction(ctx, f),
        asynchronous: calls::is_async(ctx, f),
    }
}

#[derive(Debug, thiserror::Error)]
#[error("MIR call graph disagrees with the verified sharing plan")]
struct InvalidRoute;

/// Rewalk the module through the typed getters. A missing, extra or reordered call
/// fails validation even if its target coincides with another site's target.
fn readback(
    ctx: &Context,
    bodies: &[FuncOp],
    sites: &[Ptr<Operation>],
    graph: &calls::CallGraph,
) -> Option<Vec<Edge>> {
    let mut after = Vec::with_capacity(sites.len());
    for (caller, body) in bodies.iter().enumerate() {
        for (_, op) in block_operations(ctx, body) {
            let (symbol, asynchronous) =
                if let Some(call) = Operation::get_op::<calls::CallOp>(op, ctx) {
                    (call.callee(ctx), false)
                } else if let Some(call) = Operation::get_op::<calls::AsyncCallOp>(op, ctx) {
                    (call.callee(ctx), true)
                } else {
                    continue;
                };
            if sites.get(after.len()) != Some(&op) {
                return None;
            }
            after.push(Edge {
                caller,
                target: graph.resolve(&symbol)?,
                asynchronous,
            });
        }
    }
    Some(after)
}

/// Each incoming edge is redirected at most once. Calls inside a cycle have to
/// match literally when compared. A hash collision can only miss a sharing opportunity.
pub(crate) fn share(
    root: Ptr<Operation>,
    ctx: &mut Context,
    _: &mut AnalysisManager,
) -> Result<PassResult> {
    let bodies = functions(root, ctx);
    let mut graph = calls::CallGraph::new(ctx, &bodies);
    let mut sites = Vec::new();
    let mut before = Vec::new();
    let names: Vec<_> = bodies
        .iter()
        .map(|f| IdentifierAttr::new(f.get_symbol_name(ctx)))
        .collect();
    for (from, body) in bodies.iter().enumerate() {
        if graph.resolve(names[from].as_ref()) != Some(from) {
            return pliron::verify_err_noloc!(InvalidRoute);
        }
        for (_, op) in block_operations(ctx, body) {
            if let Some(symbol) = calls::callee(ctx, op) {
                let Some(target) = graph.connect(from, &symbol) else {
                    return pliron::verify_err_noloc!(InvalidRoute);
                };
                sites.push(op);
                before.push(Edge {
                    caller: from,
                    target,
                    asynchronous: Operation::is_op::<calls::AsyncCallOp>(op, ctx),
                });
            }
        }
    }
    let mut candidates: HMap<_, usize> = HMap::default();
    let mut plan = Routing::new(bodies.len(), before);
    for index in graph.callees_first().flat_map(|group| group.nodes) {
        let f = bodies[index];
        let role = boundary(ctx, &f);
        if !role.private() {
            plan.visit(index, role, None);
            continue;
        }
        let region = f.get_region(ctx);
        let key = (f.get_type(ctx), region_hash(ctx, region, &IGNORE_LOC_NAMES));
        let proposal = candidates.get(&key).map(|&target| {
            let first = bodies[target];
            Comparison {
                target,
                same_signature: first.get_type(ctx) == f.get_type(ctx),
                same_region: region_eq(
                    ctx,
                    &mut IrMapping::new(),
                    first.get_region(ctx),
                    region,
                    &IGNORE_LOC_NAMES,
                ) == EqResult::Eq,
            }
        });
        if plan.visit(index, role, proposal).is_none() {
            candidates.entry(key).or_insert(index);
            continue;
        }
        for &site in plan.sites(index) {
            let mut op = sites[site].deref_mut(ctx);
            let Some(slot) = op
                .attributes
                .get_mut::<IdentifierAttr>(&pliron::ident!("perry_callee"))
            else {
                return pliron::verify_err_noloc!(InvalidRoute);
            };
            if !plan.redirect(site, graph.resolve(slot.as_ref()), &names, slot) {
                return pliron::verify_err_noloc!(InvalidRoute);
            }
        }
    }
    let Some(checked) = readback(ctx, &bodies, &sites, &graph).and_then(|after| plan.check(&after))
    else {
        return pliron::verify_err_noloc!(InvalidRoute);
    };
    let mut changed = false;
    for (index, f) in bodies.iter().enumerate() {
        if checked.erase(index) {
            Operation::erase(f.get_operation(), ctx);
            changed = true;
        }
    }
    Ok(crate::pipeline::changed(changed))
}
