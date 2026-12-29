//! Typed module cells. Local slots promote to SSA values, while module cells persist across export calls.
use crate::operation_schema::op_schema;
use crate::signatures::{ResultType, Ty};
use crate::types::SlotType;
use pliron::{
    builtin::{
        attributes::{IdentifierAttr, UnitAttr},
        op_interfaces::OneResultInterface,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    identifier::Identifier,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};

pub const INITIALIZER: &str = "perry_module_init";

op_schema! {
    /// Address of a statically typed persistent cell, initialized by the module initializer.
    pub GlobalOp() -> fallible;
    name = "perry.global";
    format = "attr($perry_global, $IdentifierAttr) ` : ` type($0)";
    attributes = (perry_global: IdentifierAttr);
    constructors {
        pub new(name: Identifier, value: TypeHandle) -> infallible
            => explicit(SlotType::get(ctx, value).into());
    }
    attribute(name: Identifier, get_attr_perry_global, set_attr_perry_global) = IdentifierAttr::new(name);
    prepare(this) {
        <Self as OneResultInterface>::verify(this, ctx)?;
        let value = this.get_result(ctx).get_type(ctx);
    }
    result(ctx, value: TypeHandle): TypeHandle =
        Ok(TypedHandle::<SlotType>::from_handle(value, ctx)?.into());
    error = crate::locals::LocalErr::NotSlot("perry.global");
}

impl GlobalOp {
    pub fn of(ctx: &Context, slot: Value) -> Option<Self> {
        Operation::get_op::<Self>(slot.defining_op()?, ctx)
    }
}

#[derive(Debug, thiserror::Error)]
#[error("initialization requires a boolean flag")]
struct InitializationFlag;

op_schema! {
    /// Reads and assignments before lexical initialization both raise ReferenceError.
    pub RequireInitializedOp(flag) -> infallible;
    name = "perry.require_initialized";
    format = "$0";
    constructors { pub new(flag: Value) => empty(); }
    result(ctx): () = ();
    error = InitializationFlag;
    check Ty::Predicate.matches(ctx,flag.get_type(ctx)) => InitializationFlag;
}

op_schema! {
    /// Whether a persistent cell has received its first store.
    pub GlobalInitializedOp(slot) -> infallible;
    name = "perry.global_initialized";
    format = "$0 ` : ` type($0)";
    constructors { pub new(slot: Value) => infer(); }
    result(ctx): Ty = Ty::Predicate;
    error = crate::locals::LocalErr::NotSlot("perry.global_initialized");
    require TypedHandle::<SlotType>::from_handle(slot.get_type(ctx), ctx)?;
}

op_schema! {
    /// Read a module binding, raising a `ReferenceError` unless initialization is established.
    pub GlobalLoadOp(slot) -> fallible;
    name = "perry.global_load";
    format = "$0 ` : ` type($0) opt_attr($perry_initialized, $UnitAttr, label($initialized))";
    attributes = (perry_initialized: UnitAttr);
    constructors { pub new(slot: Value) => infer(slot); }
    result(ctx, slot: Value): TypeHandle = Ok(
        TypedHandle::<SlotType>::from_handle(slot.get_type(ctx), ctx)?
            .deref(ctx)
            .value(),
    );
    error = crate::locals::LocalErr::Type("perry.global_load");
}

impl GlobalLoadOp {
    /// Read a cell on a path that has established its initialization.
    pub fn initialized(ctx: &mut Context, slot: Value) -> Result<Self> {
        let load = Self::new(ctx, slot)?;
        load.set_attr_perry_initialized(ctx, UnitAttr::new());
        Ok(load)
    }
}

/// An entry-block store precedes every successful return from the initializer.
/// Functions it can call still need the temporal dead zone check.
pub(super) fn prove_initialized(
    root: Ptr<Operation>,
    ctx: &mut Context,
    _: &mut pliron::pass::AnalysisManager,
) -> Result<pliron::pass::PassResult> {
    let mut result = pliron::pass::PassResult::default();
    use pliron::{
        builtin::op_interfaces::{OneOpdInterface, SymbolOpInterface},
        utils::table::HSet,
    };
    let functions = pliron_control::functions(root, ctx);
    let Some(init) = functions
        .iter()
        .find(|f| f.get_symbol_name(ctx).as_ref() == INITIALIZER)
    else {
        return Ok(result);
    };
    if crate::is_async(ctx, init) {
        return Ok(result);
    }
    let entry = init.get_entry_block(ctx);
    let mut initialized = HSet::new();
    for (block, op) in crate::block_operations(ctx, init) {
        if crate::may_throw(ctx, op)
            || crate::calls::callee(ctx, op).is_some()
            || matches!(
                crate::semantics::OperationKind::classify(ctx, op),
                crate::semantics::OperationKind::Foreign(_)
                    | crate::semantics::OperationKind::Await
            )
        {
            return Ok(result);
        }
        if block == entry
            && Operation::is_op::<crate::StoreOp>(op, ctx)
            && let Some(cell) = GlobalOp::of(ctx, op.deref(ctx).get_operand(0))
        {
            initialized.insert(cell.name(ctx));
        }
    }
    if initialized.is_empty() {
        return Ok(result);
    }
    for f in &functions {
        if f.get_symbol_name(ctx).as_ref() == INITIALIZER {
            continue;
        }
        for op in crate::operations(ctx, f).into_iter().rev() {
            if let Some(load) = Operation::get_op::<GlobalLoadOp>(op, ctx)
                && let Some(cell) = GlobalOp::of(ctx, load.get_operand(ctx))
                && initialized.contains(&cell.name(ctx))
                && load.get_attr_perry_initialized(ctx).is_none()
            {
                crate::exceptions::clear_caught(ctx, op);
                load.set_attr_perry_initialized(ctx, UnitAttr::new());
                result.ir_changed = pliron::irbuild::IRStatus::Changed;
            }
        }
    }
    Ok(result)
}
