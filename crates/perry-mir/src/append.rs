//! Shared final-use analysis for owned strings and mutable dense arrays.
use crate::{
    collections::{ConcatOp, StringConstOp},
    control::ReturnOp,
    intrinsics::Intrinsic,
    semantics::Mutation,
    semantics::{OperationKind, Projection},
    types::{ArrayType, StringType},
    views::AggregateViewOp,
};
use pliron_control::functions;

use pliron::{
    context::{Context, Ptr},
    irbuild::{
        listener::DummyListener,
        rewriter::{IRRewriter, Rewriter},
    },
    linked_list::LinkedList,
    op::Op,
    operation::Operation,
    pass::{AnalysisManager, PassResult},
    result::Result,
    r#type::Typed,
    utils::{
        table::{HMap, ISet},
        union_find::UnionFind,
    },
    value::Value,
};

fn sequence(ctx: &Context, v: Value) -> bool {
    let ty = v.get_type(ctx).deref(ctx);
    ty.is::<StringType>() || ty.is::<ArrayType>()
}

impl OperationKind {
    fn copies_sequence(self) -> bool {
        matches!(
            self,
            Self::Concat { depth: 1 }
                | Self::Intrinsic(
                    Intrinsic::StringCharAt
                        | Intrinsic::StringCharAtIndex
                        | Intrinsic::StringSlice
                        | Intrinsic::StringSubstring
                )
        )
    }

    fn borrows_sequence(self, ctx: &Context, user: Ptr<Operation>, value: Value) -> bool {
        match self {
            Self::ArrayLength
            | Self::Project(Projection::Element { .. })
            | Self::Mutate(Mutation::Element { .. } | Mutation::InBoundsElement) => {
                let op = user.deref(ctx);
                op.get_operand(0) == value && !op.operands().skip(1).any(|v| v == value)
            }
            Self::Alias
            | Self::Mutate(Mutation::Extend)
            | Self::StringLength
            | Self::Compare
            | Self::Return
            | Self::Intrinsic(
                Intrinsic::StringCharCodeAt
                | Intrinsic::StringIndex
                | Intrinsic::StringCodePointAt
                | Intrinsic::StringIndexOf
                | Intrinsic::StringLastIndexOf
                | Intrinsic::StringStartsWith
                | Intrinsic::StringEndsWith,
            ) => true,
            _ => self.copies_sequence(),
        }
    }
}

/// A reusable header needs a fresh definition and no later observation of any alias.
fn reuse_candidates(
    root: Ptr<Operation>,
    ctx: &Context,
    live: &crate::liveness::LiveValues,
) -> Vec<(Ptr<Operation>, crate::attrs::ReuseOperands)> {
    let functions = functions(root, ctx);
    let symbols = crate::calls::function_index(ctx, &functions);
    let mut dependencies = vec![Vec::new(); functions.len()];
    let mut incoming = HMap::<Value, Vec<Value>>::default();
    let mut aliases = UnionFind::default();
    let mut sites = Vec::new();
    let mut values = ISet::<Value>::default();
    let mut valid = vec![true; functions.len()];
    let node = |values: &mut ISet<Value>, v| functions.len() + values.insert_full(v).0;
    for (id, f) in functions.iter().enumerate() {
        for (_, op) in crate::block_operations(ctx, f) {
            for (position, arg) in pliron_control::forwarded_arguments(ctx, op) {
                if !sequence(ctx, arg) {
                    continue;
                }
                let source = op.deref(ctx).get_operand(position);
                let deps = incoming.entry(arg).or_default();
                if !source
                    .defining_op()
                    .is_some_and(|op| Operation::is_op::<StringConstOp>(op, ctx))
                {
                    deps.push(source);
                }
            }
            if Operation::is_op::<AggregateViewOp>(op, ctx) {
                let view = op.deref(ctx).get_result(0);
                if sequence(ctx, view) {
                    aliases.union(op.deref(ctx).get_operand(0), view);
                }
            } else if Operation::is_op::<ReturnOp>(op, ctx) {
                let ret = op.deref(ctx);
                if ret.get_num_operands() == 1 && sequence(ctx, ret.get_operand(0)) {
                    dependencies[id].push(node(&mut values, ret.get_operand(0)));
                } else {
                    valid[id] = false;
                }
            } else if Operation::is_op::<ConcatOp>(op, ctx) {
                sites.push(op);
                values.extend(op.deref(ctx).operands());
            }
        }
        valid[id] &= !dependencies[id].is_empty();
    }
    // A view shares the header. A branch transfers it only on a final, unique use.
    while let Some(&value) = values.get_index(valid.len() - functions.len()) {
        let id = valid.len();
        dependencies.push(Vec::new());
        let aliases = aliases.set_members(value);
        let fresh = if let Some(op) = value.defining_op() {
            if let Some(call) = Operation::get_op::<crate::calls::CallOp>(op, ctx) {
                if op.deref(ctx).get_result(0) == value
                    && let Some(&callee) = symbols.get(&call.callee(ctx))
                {
                    dependencies[id].push(callee);
                    true
                } else {
                    false
                }
            } else {
                match OperationKind::classify(ctx, op) {
                    OperationKind::Alias => sequence(ctx, value),
                    OperationKind::Allocate { array: true } | OperationKind::Concat { .. } => true,
                    kind => kind.copies_sequence(),
                }
            }
        } else if let Some(deps) = incoming.get(&value) {
            dependencies[id].extend(deps.iter().map(|&v| node(&mut values, v)));
            true
        } else {
            false
        };
        if aliases.len() > 1 {
            let adjacent = if aliases[0] == value {
                &aliases[1..]
            } else {
                &aliases[..1]
            };
            dependencies[id].extend(adjacent.iter().map(|&v| node(&mut values, v)));
        }
        let usable = fresh
            && value.uses(ctx).iter().all(|use_| {
                let user = use_.user_op();
                if OperationKind::classify(ctx, user).borrows_sequence(ctx, user, value) {
                    return true;
                }
                let Some(edge) = pliron_control::forwarded_operand(ctx, user, use_.find_index(ctx))
                else {
                    return !aliases.iter().any(|alias| live.after(user).contains(alias));
                };
                dependencies[id].push(node(&mut values, edge.argument));
                edge.arm_operands
                    .filter(|&i| aliases.contains(&user.deref(ctx).get_operand(i)))
                    .count()
                    == 1
                    && !aliases
                        .iter()
                        .any(|&alias| live.on_entry(edge.block, alias))
            });
        valid.push(usable);
    }
    // A local loop can carry an owned header. A function cannot certify its own return.
    let mut owned = valid;
    for group in pliron_control::graph::components(&dependencies)
        .into_iter()
        .rev()
    {
        let proven = group.nodes.iter().all(|&id| {
            (!group.is_cyclic || id >= functions.len())
                && owned[id]
                && dependencies[id].iter().all(|&input| owned[input])
        });
        for id in group.nodes {
            owned[id] = proven;
        }
    }
    let mut candidates = Vec::new();
    for op in sites {
        let operation = op.deref(ctx);
        let array = operation
            .get_operand(0)
            .get_type(ctx)
            .deref(ctx)
            .is::<ArrayType>();
        let indices = operation
            .operands()
            .enumerate()
            .filter_map(|(index, value)| {
                if !(array || index == 0)
                    || !owned[functions.len() + values.get_index_of(&value).unwrap()]
                {
                    return None;
                }
                let aliases = aliases.set_members(value);
                (operation
                    .operands()
                    .filter(|other| aliases.contains(other))
                    .count()
                    == 1
                    && !aliases.iter().any(|&alias| live.after(op).contains(&alias)))
                .then_some(index as u32)
            })
            .collect::<Vec<_>>();
        if indices.is_empty() {
            continue;
        }
        let reuse = crate::attrs::ReuseOperands(indices);
        candidates.push((op, reuse));
    }
    candidates
}

/// Fuse unobserved array combinations while their snapshots remain unchanged.
pub(crate) fn fuse_arrays(root: Ptr<Operation>, ctx: &mut Context) -> bool {
    use crate::{collections::ConcatOp, types::ArrayType};
    use pliron::opts::dce::has_side_effects;
    let mut changed = false;
    let mut concats = Vec::new();
    for function in functions(root, ctx) {
        concats.clear();
        for (_, op) in crate::block_operations(ctx, &function) {
            if Operation::get_op::<ConcatOp>(op, ctx).is_some()
                && op
                    .deref(ctx)
                    .get_result(0)
                    .get_type(ctx)
                    .deref(ctx)
                    .is::<ArrayType>()
            {
                concats.push(op);
            }
        }
        let mut erased_set = pliron::utils::table::HSet::new();
        for &op in &concats {
            if erased_set.contains(&op) {
                continue;
            }
            let mut sources = Vec::new();
            let mut erased = Vec::new();
            for source in op.deref(ctx).operands() {
                let prior = source.defining_op().filter(|&prior| {
                    if Operation::get_op::<ConcatOp>(prior, ctx).is_none()
                        || source.uses(ctx).len() != 1
                        || prior.deref(ctx).get_parent_block() != op.deref(ctx).get_parent_block()
                    {
                        return false;
                    }
                    let mut next = prior.deref(ctx).get_next();
                    while let Some(intermediate) = next {
                        if intermediate == op {
                            return true;
                        }
                        if crate::semantics::exception(ctx, intermediate).is_some()
                            || has_side_effects(intermediate, ctx)
                        {
                            return false;
                        }
                        next = intermediate.deref(ctx).get_next();
                    }
                    false
                });
                if let Some(prior) = prior {
                    sources.extend(prior.deref(ctx).operands());
                    erased.push(prior);
                } else {
                    sources.push(source);
                }
            }
            if erased.is_empty() {
                continue;
            }
            changed = true;
            let combined = ConcatOp::from_sources(ctx, sources).get_operation();
            combined.insert_before(ctx, op);
            let (old, new) = (
                op.deref(ctx).get_result(0),
                combined.deref(ctx).get_result(0),
            );
            old.replace_all_uses_with(ctx, &new);
            Operation::erase(op, ctx);
            for prior in erased {
                erased_set.insert(prior);
                Operation::erase(prior, ctx);
            }
        }
    }
    changed
}

pub(crate) fn reuse(
    root: Ptr<Operation>,
    ctx: &mut Context,
    analyses: &mut AnalysisManager,
) -> Result<PassResult> {
    let live = analyses.get_analysis::<crate::liveness::LiveValues>(root, ctx)?;
    let candidates = reuse_candidates(root, ctx, &live);
    let mut result = PassResult::default();
    result.ir_changed = (!candidates.is_empty()).into();
    let mut rewriter = IRRewriter::<DummyListener>::default();
    for (op, reuse) in candidates {
        let operands = op.deref(ctx).operands().collect();
        let append =
            crate::collections::ConcatReuseOp::from_sources(ctx, operands, reuse).get_operation();
        append.insert_before(ctx, op);
        rewriter.replace_operation(ctx, op, append);
    }
    Ok(result)
}
