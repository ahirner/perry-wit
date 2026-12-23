//! Reuse successful optional unwraps within their dominance scope.
use crate::{aggregates::functions, exceptions::caught, optional::UnwrapOp};
use pliron::{
    builtin::op_interfaces::OneRegionInterface,
    context::Ptr,
    graph::{
        dominance::DomInfo,
        walkers::{Direction, interruptible::walk_advance},
    },
    irbuild::{
        listener::DummyListener,
        rewriter::{IRRewriter, Rewriter},
    },
    linked_list::ContainsLinkedList,
    operation::Operation,
    pass::AnalysisManager,
    result::Result,
    r#type::{TypeHandle, Typed},
    utils::table::HMap,
    value::Value,
};

type Key = (Value, TypeHandle);

pub(crate) fn reuse_unwraps(
    root: Ptr<Operation>,
    ctx: &mut crate::pipeline::Edits,
    analyses: &mut AnalysisManager,
) -> Result<()> {
    ctx.result.set_preserved::<DomInfo>();
    let mut dominance = analyses.get_analysis_mut::<DomInfo>(root, ctx)?;
    let mut rewriter = IRRewriter::<DummyListener>::default();
    let mut ops = Vec::new();
    for function in functions(root, ctx) {
        let region = function.get_region(ctx);
        let tree = dominance.get_dom_tree(ctx, region);
        let mut state = (HMap::<Key, Value>::new(), Vec::<Vec<Key>>::new(), &mut ops);
        let _ = tree.walk(
            &mut state,
            Direction::Forward,
            |(successful, scopes, ops), block| {
                ops.clear();
                ops.extend(block.deref(ctx).iter(ctx));
                let mut introduced = Vec::new();
                for &op in ops.iter() {
                    if Operation::get_op::<UnwrapOp>(op, ctx).is_none() || caught(ctx, op).is_some()
                    {
                        continue;
                    }
                    let input = op.deref(ctx).get_operand(0);
                    let result = op.deref(ctx).get_result(0);
                    let key = (input, result.get_type(ctx));
                    if let Some(value) = successful.get(&key) {
                        let ctx = ctx.edit(function);
                        rewriter.replace_value_uses_with(ctx, result, *value);
                        rewriter.erase_operation(ctx, op);
                    } else {
                        successful.insert(key, result);
                        introduced.push(key);
                    }
                }
                scopes.push(introduced);
                walk_advance::<()>()
            },
            |(successful, scopes, _), _| {
                if let Some(keys) = scopes.pop() {
                    for key in keys {
                        successful.remove(&key);
                    }
                }
                walk_advance()
            },
        );
    }
    Ok(())
}
