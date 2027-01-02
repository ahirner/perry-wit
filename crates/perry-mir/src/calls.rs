//! Direct calls and async calls to functions of the enclosing module.
//!
//! Every MIR callee is a static module symbol, keeping interprocedural escape summaries and
//! inlining exact.
use crate::{
    attrs::{attribute, set_attribute},
    rows::Rows,
    signatures::{OutputContract, ResultType, Signature, Ty},
    types::PromiseType,
};
use pliron::{
    builtin::{
        attributes::{IdentifierAttr, StringAttr},
        op_interfaces::SymbolOpInterface,
        ops::FuncOp,
        type_interfaces::FunctionTypeInterface,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    graph::traversals::region::Scc,
    identifier::Identifier,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    utils::table::HMap,
    value::Value,
    verify_err,
};
use pliron_control::op_schema;

/// Signature `(arguments, results)` of the module-level function `callee` seen from `op`.
fn callee_signature(
    ctx: &Context,
    op: Ptr<Operation>,
    callee: &Identifier,
    tables: &mut pliron::symbol_table::SymbolTableCollection,
) -> Result<(Vec<TypeHandle>, Vec<TypeHandle>)> {
    if let Some(function) = tables
        .lookup_symbol_in_nearest_table(ctx, op, callee)
        .and_then(|symbol| Operation::get_op::<FuncOp>(symbol.get_operation(), ctx))
    {
        let ty = function.get_type(ctx).deref(ctx);
        return Ok((ty.arg_types(), ty.res_types()));
    }
    let loc = Operation::get_op_dyn(op, ctx).loc(ctx);
    verify_err!(
        loc,
        "callee {callee} is not a function of the enclosing module"
    )
}

/// Return the function symbol that `op` calls synchronously or asynchronously.
pub(crate) fn callee(ctx: &Context, op: Ptr<Operation>) -> Option<Identifier> {
    Operation::get_op::<CallOp>(op, ctx)
        .map(|call| call.callee(ctx))
        .or_else(|| Operation::get_op::<AsyncCallOp>(op, ctx).map(|call| call.callee(ctx)))
}

pub(crate) fn set_callee(ctx: &Context, op: Ptr<Operation>, callee: Identifier) {
    let callee = IdentifierAttr::new(callee);
    if let Some(call) = Operation::get_op::<CallOp>(op, ctx) {
        call.set_attr_perry_callee(ctx, callee);
    } else if let Some(call) = Operation::get_op::<AsyncCallOp>(op, ctx) {
        call.set_attr_perry_async_callee(ctx, callee);
    }
}

crate::rows::row_ids!(FunctionId);

pub(crate) type Functions = Rows<FunctionId, FuncOp>;

pub(crate) struct CallGraph {
    symbols: HMap<Identifier, FunctionId>,
    callees: Rows<FunctionId, Vec<usize>>,
}

impl CallGraph {
    pub(crate) fn new(ctx: &Context, functions: &Functions) -> Self {
        let named = |id| (functions[id].get_symbol_name(ctx), id);
        Self {
            symbols: functions.ids().map(named).collect(),
            callees: functions.map(|_| Vec::new()),
        }
    }

    pub(crate) fn connect(&mut self, from: FunctionId, callee: &Identifier) -> Option<FunctionId> {
        let &to = self.symbols.get(callee)?;
        self.callees[from].push(to.0);
        Some(to)
    }

    pub(crate) fn callees(&self, id: FunctionId) -> impl Iterator<Item = FunctionId> {
        self.callees[id].iter().copied().map(FunctionId)
    }

    pub(crate) fn callees_first(&self) -> impl Iterator<Item = Scc<FunctionId>> {
        let groups = pliron_control::graph::components(self.callees.values().as_slice());
        groups.into_iter().rev().map(|group| Scc {
            nodes: group.nodes.into_iter().map(FunctionId).collect(),
            is_cyclic: group.is_cyclic,
        })
    }
}

op_schema! {
    /// Synchronous call returning the callee's results.
    pub CallOp(.._operands) -> infallible;
    name = "perry.call";
    format = "attr($perry_callee, $IdentifierAttr) ` (` operands(CharSpace(`,`)) `) : ` types(CharSpace(`,`))";
    constructors {
        pub new(callee: Identifier, args: Vec<Value>, results: Vec<TypeHandle>)
            operands(args) => results(results);
    }
    attribute(callee: Identifier, perry_callee: IdentifierAttr, get_attr_perry_callee, set_attr_perry_callee) = IdentifierAttr::new(callee);
    prepare(this, tables => get_attr_perry_callee) {
        let callee = callee.as_ref();
        let (args, results) = callee_signature(ctx, this.get_operation(), callee, tables)?;
    }
    result(ctx, args: Vec<TypeHandle>, results: Vec<TypeHandle>): impl OutputContract =
        Signature { inputs: args, outputs: results };
    error = format!("to {callee} does not match the callee's signature");
}

op_schema! {
    /// Start an async function eagerly and run it until its first pending `await`.
    pub AsyncCallOp(.._operands) -> infallible;
    name = "perry.async_call";
    format = "attr($perry_async_callee, $IdentifierAttr) ` (` operands(CharSpace(`,`)) `) : ` type($0)";
    constructors {
        pub new(callee: Identifier, args: Vec<Value>, value: TypeHandle)
            operands(args) => explicit(PromiseType::get(ctx, value).into());
    }
    attribute(callee: Identifier, perry_async_callee: IdentifierAttr, get_attr_perry_async_callee, set_attr_perry_async_callee) = IdentifierAttr::new(callee);
    prepare(this, tables => get_attr_perry_async_callee) {
        let callee = callee.as_ref();
        let (args, results) = callee_signature(ctx, this.get_operation(), callee, tables)?;
    }
    result(ctx, args: Vec<TypeHandle>, results: Vec<TypeHandle>): impl OutputContract =
        Signature {
            inputs: args,
            outputs: results.into_iter().map(|ty| TypeHandle::from(PromiseType::get(ctx, ty))),
        };
    error = format!("to {callee} does not match the callee's signature");
}

op_schema! {
    /// Suspend until the next reaction job even if the input is already fulfilled.
    pub AwaitOp(promise) -> fallible;
    name = "perry.await";
    result(ctx, promise: Value): TypeHandle = PromiseType::payload(ctx, promise.get_type(ctx));
}

op_schema! {
    /// Forward the promise outcome to the async return without scheduling another reaction.
    pub ForwardOp(promise) -> fallible;
    name = "perry.forward";
    result(ctx, promise: Value): TypeHandle = PromiseType::payload(ctx, promise.get_type(ctx));
}

pliron::dict_key!(FUNCTION_META, "perry_function_meta");

fn update_meta(
    ctx: &mut Context,
    function: &FuncOp,
    update: impl FnOnce(&mut crate::attrs::FunctionMeta),
) {
    let mut meta = function_meta(ctx, function);
    update(&mut meta);
    set_attribute(ctx, function.get_operation(), &FUNCTION_META, meta);
}

/// Read the function's [crate::attrs::FunctionMeta] flags.
pub(crate) fn function_meta(ctx: &Context, function: &FuncOp) -> crate::attrs::FunctionMeta {
    attribute(ctx, function.get_operation(), &FUNCTION_META).unwrap_or_default()
}

/// Mark `function` as exported from the component so each invocation runs as a component task.
pub fn set_exported(ctx: &mut Context, function: &FuncOp) {
    update_meta(ctx, function, |m| m.exported = true);
}

/// Whether `function` is exported from the component.
pub fn is_exported(ctx: &Context, function: &FuncOp) -> bool {
    function_meta(ctx, function).exported
}

pliron::dict_key!(EXPORT_NAMES, "perry_export_names");

/// Name an export of `function` as the source spells it, which need not be an identifier.
/// Specialized copies share the original's export and carry no names.
pub fn add_export_name(ctx: &mut Context, function: &FuncOp, name: &str) {
    let mut names = export_names(ctx, function);
    names.push(StringAttr::new(name.to_owned()));
    let names = crate::attrs::ExportNames(names);
    set_attribute(ctx, function.get_operation(), &EXPORT_NAMES, names);
}

pub fn export_names(ctx: &Context, function: &FuncOp) -> Vec<StringAttr> {
    attribute::<crate::attrs::ExportNames>(ctx, function.get_operation(), &EXPORT_NAMES)
        .unwrap_or_default()
        .0
}

/// Called by the host at a job boundary, even without an explicit call in guest code.
pub fn set_finalization_job(ctx: &mut Context, function: &FuncOp) {
    update_meta(ctx, function, |m| m.finalization_job = true);
}

pub fn is_finalization_job(ctx: &Context, function: &FuncOp) -> bool {
    function_meta(ctx, function).finalization_job
}

/// Mark `function` as a specialized implementation entry created by ProgramFacts.
pub(crate) fn set_specialized_entry(ctx: &mut Context, function: &FuncOp) {
    update_meta(ctx, function, |m| m.specialized_entry = true);
}

/// Whether `function` is a specialized implementation entry.
pub(crate) fn is_specialized_entry(ctx: &Context, function: &FuncOp) -> bool {
    function_meta(ctx, function).specialized_entry
}

/// Request one uninterrupted construction scope. ProgramFacts verifies the closed
/// synchronous call group and each operation before codegen omits internal safe points.
#[cfg(test)]
pub(crate) fn set_atomic_construction(ctx: &mut Context, function: &FuncOp) {
    update_meta(ctx, function, |m| m.atomic_construction = true);
}

/// Whether `function` requested an uninterrupted construction scope.
pub(crate) fn is_atomic_construction(ctx: &Context, function: &FuncOp) -> bool {
    function_meta(ctx, function).atomic_construction
}

/// Mark `function` as an `async` function. Its body may use `perry.await`, callers start it
/// with `perry.async_call`, and codegen splits it into a ramp and a state machine.
pub fn set_async(ctx: &mut Context, function: &FuncOp) {
    update_meta(ctx, function, |m| m.asynchronous = true);
}

pub fn is_async(ctx: &Context, function: &FuncOp) -> bool {
    function_meta(ctx, function).asynchronous
}

op_schema! {
    /// `setTimeout(delay, value, { signal })` from `node:timers/promises`: a promise that settles
    /// with `value` once `delay` milliseconds (at least 1, as in Node) have passed on the host's
    /// monotonic clock. An optional third operand is the `AbortSignal` that rejects it early.
    pub TimerOp(..operands) -> infallible;
    name = "perry.timer";
    format = "operands(CharSpace(`,`)) ` : ` type($0)";
    constructors {
        pub new(delay: Value, value: Value, signal: Option<Value>) operands({
            let mut args = vec![delay, value];
            args.extend(signal);
            args
        }) => infer(value.get_type(ctx));
    }
    prepare(this) {
        if !(2..=3).contains(&operands.get_num_operands()) {
            return verify_err!(this.loc(ctx), "perry.timer takes a delay, a value and an optional signal");
        }
        let value = operands.get_operand(1).get_type(ctx);
    }
    result(ctx, value: TypeHandle): TypeHandle = PromiseType::get(ctx, value).into();
    check Ty::Number.matches(ctx, operands.get_operand(0).get_type(ctx))
        && (operands.get_num_operands() == 2 || Ty::AbortSignal.matches(ctx, operands.get_operand(2).get_type(ctx)))
        => "takes an f64 delay in milliseconds and an abort signal";
}
