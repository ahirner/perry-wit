//! Select the raw entry point when its wrapper is transparent.

use crate::emit::image::ModuleState;
use pliron::{
    builtin::{
        op_interfaces::{OneRegionInterface, SingleBlockRegionInterface, SymbolOpInterface},
        ops::FuncOp,
    },
    context::Context,
    linked_list::ContainsLinkedList,
    op::Op,
    operation::Operation,
};
use pliron_wasm::{
    control::ReturnOp,
    ops::{CallOp, set_export},
};

/// A generated export whose entire body forwards its arguments and results contributes
/// only an export name. All marshalling, initialization and cleanup remain in real stubs.
pub(crate) fn append_export<'a>(
    ctx: &mut Context,
    state: &mut ModuleState,
    wrapper: &FuncOp,
    inner: &FuncOp,
    names: impl IntoIterator<Item = &'a str>,
) {
    let transparent = (|| {
        let region = wrapper.get_region(ctx);
        let region = region.deref(ctx);
        let mut blocks = region.iter(ctx);
        let block = blocks.next()?;
        if blocks.next().is_some() || wrapper.get_type(ctx) != inner.get_type(ctx) {
            return None;
        }
        let block = block.deref(ctx);
        let mut ops = block.iter(ctx);
        let call = Operation::get_op::<CallOp>(ops.next()?, ctx)?;
        let ret = Operation::get_op::<ReturnOp>(ops.next()?, ctx)?;
        (ops.next().is_none()
            && call.get_attr_wasm_callee(ctx)?.as_ref() == &inner.get_symbol_name(ctx)
            && call
                .get_operation()
                .deref(ctx)
                .operands()
                .eq(block.arguments())
            && ret
                .get_operation()
                .deref(ctx)
                .operands()
                .eq(call.get_operation().deref(ctx).results()))
        .then_some(())
    })()
    .is_some();
    let entry = if transparent { inner } else { wrapper };
    for name in names {
        set_export(ctx, entry, name);
    }
    if transparent {
        Operation::erase(wrapper.get_operation(), ctx);
    } else {
        state.wasm.append_operation(ctx, wrapper.get_operation(), 0);
    }
}
