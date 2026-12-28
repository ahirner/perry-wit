use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{OneRegionInterface, SymbolOpInterface},
        ops::FuncOp,
    },
    context::{Context, Ptr},
    identifier::Identifier,
    linked_list::ContainsLinkedList,
    operation::Operation,
    value::Value,
};
use pliron_control::functions;

/// Functions reachable from the selected implementation names, in declaration order.
pub fn reachable_functions(
    ctx: &Context,
    module: Ptr<Operation>,
    entry: impl FnMut(&FuncOp) -> Option<Identifier>,
) -> Vec<FuncOp> {
    let mut functions = functions(module, ctx);
    let roots = functions.iter().filter_map(entry).collect();
    let active = pliron_control::reachable_symbols(ctx, &functions, roots);
    functions.retain(|func| active.contains(&func.get_symbol_name(ctx)));
    functions
}

pub fn block_operations<'c>(
    ctx: &'c Context,
    function: &FuncOp,
) -> impl Iterator<Item = (Ptr<BasicBlock>, Ptr<Operation>)> + use<'c> {
    function
        .get_region(ctx)
        .iter(ctx)
        .flat_map(move |block| block.iter(ctx).map(move |op| (block, op)))
}

pub fn operations(ctx: &Context, function: &FuncOp) -> Vec<Ptr<Operation>> {
    block_operations(ctx, function).map(|(_, op)| op).collect()
}

pub fn function_values<C: Default + Extend<Value>>(ctx: &Context, function: &FuncOp) -> C {
    let mut values = C::default();
    for block in function.get_region(ctx).deref(ctx).iter(ctx) {
        let block = block.deref(ctx);
        values.extend(block.arguments());
        for op in block.iter(ctx) {
            values.extend(op.deref(ctx).results());
        }
    }
    values
}
