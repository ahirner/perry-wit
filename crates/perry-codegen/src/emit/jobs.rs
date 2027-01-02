//! Dispatch queued promise continuations.
use crate::{
    boundary::trap_if,
    emit::{Body, image::ModuleState, runtime, runtime::Runtime},
    entry::Exit,
    repr::i32_type,
};
/// Frame header: dispatch kind, resume state, result promise, awaited promise.
use perry_abi::layout::async_frame::KIND;
use perry_abi::layout::promise as promises;
use perry_wit_diagnostics::Result;
use pliron::{
    builtin::{ops::FuncOp, types::FunctionType},
    context::Context,
    identifier::Identifier,
    op::Op,
    value::Value,
};
use pliron_wasm::{
    attrs::{MemKind, NumOpcode},
    ops::CallOp,
};

pub(crate) fn step_name(name: &Identifier) -> Identifier {
    pliron::ident!("step_") + name.clone()
}

const DRAIN: Identifier = pliron::ident!("drain_jobs");

/// Run each continuation to its next suspension before taking another job.
pub(crate) fn emit_jobs(ctx: &mut Context, state: &mut ModuleState) {
    if !state.drains_jobs {
        return;
    }
    let native = state.runtime.contains(&runtime::Helper::PromiseCombine);
    let ty = FunctionType::get(ctx, vec![], vec![]);
    let function = FuncOp::new(ctx, DRAIN, ty);
    let mut b = Body::new(state, ctx, function);
    let (next, job) = b.drain_loop(Runtime::PromiseNext, vec![]);
    let frame = b.load(MemKind::I32, job, promises::OBSERVER_FRAME);
    let kind = b.load(MemKind::I32, frame, KIND);
    if native {
        let native = b.i32_const(promises::COMBINATOR_KIND as i32);
        let matches = b.num(NumOpcode::I32Eq, vec![kind, native]);
        let guest = b.enter_if(matches);
        b.runtime_void(Runtime::CombinatorStep, vec![job]);
        b.br(next, vec![]);
        b.block = guest;
    }
    let steps: Vec<_> = b.state.async_functions.iter().map(step_name).collect();
    let mut calls = Vec::with_capacity(steps.len());
    for step in steps {
        let call_block = b.new_block(vec![]);
        b.in_block(call_block, |b| {
            b.call_void(step, vec![frame]);
            b.br(next, vec![]);
        });
        calls.push(call_block);
    }
    let invalid = b.new_block(vec![]);
    b.br_table(kind, calls, invalid);
    b.block = invalid;
    b.trap();
    b.attach();
}

pub(crate) fn drain_jobs(body: &mut Body<'_, '_>) {
    body.state.drains_jobs = true;
    body.call_void(DRAIN, vec![]);
    if let Some(cleanup) = body.state.finalization_job.clone() {
        // Caught throws still add a status result to a synchronous helper.
        let results = body
            .state
            .may_throw(&cleanup)
            .then(|| i32_type(body.ctx))
            .into_iter()
            .collect();
        let call = CallOp::new(body.ctx, cleanup, vec![], results);
        body.insert(call.get_operation());
        body.call_void(DRAIN, vec![]);
    }
}

pub(crate) fn finish_sync_jobs(body: &mut Body<'_, '_>, name: &Identifier) -> Result<()> {
    let entry = body.state.entry_point(name)?;
    if entry.cleanup.is_some() || entry.any(|effects| effects.may_suspend) {
        drain_jobs(body);
        body.runtime_void(Runtime::TaskCloseSet, vec![]);
    }
    Ok(())
}

/// Report `process.exit` in `export` instead of `status`, or trap without one.
pub(crate) fn report_exit(
    body: &mut Body<'_, '_>,
    export: &Identifier,
    status: Option<Value>,
) -> Result<Option<Value>> {
    let entry = body.state.entry_point(export)?;
    let Some(exit) = entry.exit(status, |effects| effects.exits) else {
        return Ok(status);
    };
    let ended = body.runtime(Runtime::TaskEnded, vec![]);
    Ok(match exit {
        Exit::Status(status) => Some(body.select(ended, ended, status)),
        Exit::Trap => {
            trap_if(body, ended);
            None
        }
    })
}
