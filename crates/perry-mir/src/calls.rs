//! Direct calls and async calls to functions of the enclosing module.
//!
//! Every MIR callee is a static module symbol, keeping interprocedural escape summaries and
//! inlining exact.
use crate::operation_schema::op_schema;
use crate::signatures::{OutputContract, ResultType, Signature, Ty};
use crate::types::PromiseType;
use pliron::{
    builtin::{
        attributes::IdentifierAttr, op_interfaces::SymbolOpInterface, ops::FuncOp,
        type_interfaces::FunctionTypeInterface,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    identifier::Identifier,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    value::Value,
    verify_err,
};

#[derive(Debug, thiserror::Error)]
pub(crate) enum CallErr {
    #[error("callee {0} is not a function of the enclosing module")]
    Unknown(String),
    #[error("call to {0} does not match the callee's signature")]
    Signature(String),
    #[error("perry.await operand must be a perry.promise of the result type")]
    Await,
    #[error(
        "perry.timer takes an f64 delay in milliseconds and settles a perry.promise of its value"
    )]
    Timer,
}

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
        if is_async(ctx, &function) != Operation::get_op::<AsyncCallOp>(op, ctx).is_some() {
            let loc = Operation::get_op_dyn(op, ctx).loc(ctx);
            return verify_err!(loc, CallErr::Signature(callee.to_string()));
        }
        let ty = function.get_type(ctx).deref(ctx);
        return Ok((ty.arg_types(), ty.res_types()));
    }
    let loc = Operation::get_op_dyn(op, ctx).loc(ctx);
    verify_err!(loc, CallErr::Unknown(callee.to_string()))
}

/// Return the function symbol that `op` calls synchronously or asynchronously.
pub(crate) fn callee(ctx: &Context, op: Ptr<Operation>) -> Option<Identifier> {
    Operation::get_op::<CallOp>(op, ctx)
        .map(|call| call.callee(ctx))
        .or_else(|| Operation::get_op::<AsyncCallOp>(op, ctx).map(|call| call.callee(ctx)))
}

pub(crate) fn function_index(
    ctx: &Context,
    functions: &[FuncOp],
) -> pliron::utils::table::HMap<Identifier, usize> {
    functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.get_symbol_name(ctx), i))
        .collect()
}

/// Dense indices are shared by the call graph and the pass's per-function rows.
pub(crate) struct CallGraph {
    symbols: pliron::utils::table::HMap<Identifier, usize>,
    callees: Vec<Vec<usize>>,
}

impl CallGraph {
    pub(crate) fn new(ctx: &Context, functions: &[FuncOp]) -> Self {
        Self {
            symbols: function_index(ctx, functions),
            callees: vec![Vec::new(); functions.len()],
        }
    }

    pub(crate) fn connect(&mut self, from: usize, callee: &Identifier) -> Option<usize> {
        let &to = self.symbols.get(callee)?;
        self.callees[from].push(to);
        Some(to)
    }

    pub(crate) fn targets(&self, id: usize) -> &[usize] {
        &self.callees[id]
    }
    pub(crate) fn callees_first(
        &self,
    ) -> impl Iterator<Item = pliron::graph::traversals::region::Scc<usize>> {
        pliron_control::graph::components(&self.callees)
            .into_iter()
            .rev()
    }
}

op_schema! {
    /// Synchronous call returning the callee's results.
    pub CallOp(.._operands) -> infallible;
    name = "perry.call";
    format = "attr($perry_callee, $IdentifierAttr) ` (` operands(CharSpace(`,`)) `) : ` types(CharSpace(`,`))";
    attributes = (perry_callee: IdentifierAttr);
    constructors {
        pub new(callee: Identifier, args: Vec<Value>, results: Vec<TypeHandle>)
            operands(args) => results(results);
    }
    attribute(callee: Identifier, get_attr_perry_callee, set_attr_perry_callee) = IdentifierAttr::new(callee)
        => CallErr::Unknown("<missing>".into());
    prepare(this, tables => get_attr_perry_callee) {
        let callee = callee.as_ref();
        let (args, results) = callee_signature(ctx, this.get_operation(), callee, tables)?;
    }
    result(ctx, args: Vec<TypeHandle>, results: Vec<TypeHandle>): impl OutputContract =
        Signature { inputs: args, outputs: results };
    error = CallErr::Signature(callee.to_string());
}

op_schema! {
    /// Start an async function eagerly and run it until its first pending `await`.
    pub AsyncCallOp(.._operands) -> infallible;
    name = "perry.async_call";
    format = "attr($perry_async_callee, $IdentifierAttr) ` (` operands(CharSpace(`,`)) `) : ` type($0)";
    attributes = (perry_async_callee: IdentifierAttr);
    constructors {
        pub new(callee: Identifier, args: Vec<Value>, value: TypeHandle)
            operands(args) => explicit(PromiseType::get(ctx, value).into());
    }
    attribute(callee: Identifier, get_attr_perry_async_callee, set_attr_perry_async_callee) = IdentifierAttr::new(callee)
        => CallErr::Unknown("<missing>".into());
    prepare(this, tables => get_attr_perry_async_callee) {
        let callee = callee.as_ref();
        let (args, results) = callee_signature(ctx, this.get_operation(), callee, tables)?;
    }
    result(ctx, args: Vec<TypeHandle>, results: Vec<TypeHandle>): impl OutputContract =
        Signature {
            inputs: args,
            outputs: results.into_iter().map(|ty| TypeHandle::from(PromiseType::get(ctx, ty))),
        };
    error = CallErr::Signature(callee.to_string());
    check_before results.len() == 1 => CallErr::Signature(callee.to_string());
}

op_schema! {
    /// Suspend until the next reaction job even if the input is already fulfilled.
    pub AwaitOp(promise) -> fallible;
    name = "perry.await";
    format = "$0 ` : ` type($0)";
    constructors { pub new(promise: Value) => infer(promise); }
    result(ctx, promise: Value): TypeHandle = PromiseType::payload(ctx, promise.get_type(ctx));
    error = CallErr::Await;
    invalid_source = CallErr::Await;
}

op_schema! {
    /// Forward the promise outcome to the async return without scheduling another reaction.
    pub ForwardOp(promise) -> fallible;
    name = "perry.forward";
    format = "$0 ` : ` type($0)";
    constructors { pub new(promise: Value) => infer(promise); }
    result(ctx, promise: Value): TypeHandle = PromiseType::payload(ctx, promise.get_type(ctx));
    error = CallErr::Await;
    invalid_source = CallErr::Await;
}

pliron::dict_key!(FUNCTION_META, "perry_function_meta");

fn update_meta(
    ctx: &mut Context,
    function: &FuncOp,
    update: impl FnOnce(&mut crate::attrs::FunctionMeta),
) {
    let mut meta = function_meta(ctx, function);
    update(&mut meta);
    function
        .get_operation()
        .deref_mut(ctx)
        .attributes
        .set(FUNCTION_META.clone(), meta);
}

/// Read the function's [crate::attrs::FunctionMeta] flags.
pub(crate) fn function_meta(ctx: &Context, function: &FuncOp) -> crate::attrs::FunctionMeta {
    function
        .get_operation()
        .deref(ctx)
        .attributes
        .get::<crate::attrs::FunctionMeta>(&FUNCTION_META)
        .copied()
        .unwrap_or_default()
}

/// Mark `function` as exported from the component so each invocation runs as a component task.
pub fn set_exported(ctx: &mut Context, function: &FuncOp) {
    update_meta(ctx, function, |m| m.exported = true);
}

/// Whether `function` is exported from the component.
pub fn is_exported(ctx: &Context, function: &FuncOp) -> bool {
    function_meta(ctx, function).exported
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
            return verify_err!(this.loc(ctx), CallErr::Timer);
        }
        let value = operands.get_operand(1).get_type(ctx);
    }
    result(ctx, value: TypeHandle): TypeHandle = PromiseType::get(ctx, value).into();
    error = CallErr::Timer;
    check_before Ty::Number.matches(ctx, operands.get_operand(0).get_type(ctx))
        && (operands.get_num_operands() == 2 || Ty::AbortSignal.matches(ctx, operands.get_operand(2).get_type(ctx)))
        => CallErr::Timer;
}
