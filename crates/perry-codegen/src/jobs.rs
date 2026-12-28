//! Dispatch settled promise continuations by their frame kind.
use crate::{body::Body, image::ModuleState, runtime::Runtime};
use perry_abi::layout::promise as promises;
use pliron::{
    builtin::{ops::FuncOp, types::FunctionType},
    context::Context,
    identifier::Identifier,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

/// Frame header: dispatch kind, resume state, result promise, awaited promise.
pub(crate) use perry_abi::layout::async_frame::KIND;

pub(crate) fn step_name(name: &Identifier) -> Identifier {
    pliron::ident!("step_") + name.clone()
}

const DRAIN: Identifier = pliron::ident!("drain_jobs");

/// Run each continuation to its next suspension before taking another job.
pub(crate) fn emit_jobs(ctx: &mut Context, state: &mut ModuleState) {
    if !state.drains_jobs {
        return;
    }
    let native = state.runtime.contains(&Runtime::PromiseCombine);
    let ty = FunctionType::get(ctx, vec![], vec![]);
    let function = FuncOp::new(ctx, DRAIN, ty);
    let mut b = Body::glue(state, ctx, &function);
    let (next, job) = b.drain_loop(ctx, Runtime::PromiseNext, vec![]);
    let frame = b
        .cursor
        .load(ctx, MemKind::I32, job, promises::OBSERVER_FRAME);
    let kind = b.cursor.load(ctx, MemKind::I32, frame, KIND);
    if native {
        let native = b.cursor.i32_const(ctx, promises::COMBINATOR_KIND as i32);
        let matches = b.cursor.num(ctx, NumOpcode::I32Eq, vec![kind, native]);
        let guest = b.cursor.enter_if(ctx, matches);
        b.runtime_void(ctx, Runtime::CombinatorStep, vec![job]);
        b.cursor.br(ctx, next, vec![]);
        b.cursor.block = guest;
    }
    let mut calls = Vec::new();
    for index in 0..b.state.async_functions.len() {
        let step = step_name(&b.state.async_functions[index]);
        let call_block = b.cursor.new_block(ctx, vec![]);
        b.in_block(call_block, |b| {
            b.cursor.call_void(ctx, step, vec![frame]);
            b.cursor.br(ctx, next, vec![]);
        });
        calls.push(call_block);
    }
    let invalid = b.cursor.new_block(ctx, vec![]);
    b.cursor.br_table(ctx, kind, calls, invalid);
    b.cursor.block = invalid;
    b.cursor.trap(ctx);
    b.attach(ctx);
}

pub(crate) fn drain_jobs(body: &mut Body<'_, '_>, ctx: &mut Context) {
    body.state.drains_jobs = true;
    body.cursor.call_void(ctx, DRAIN, vec![]);
}

pub(crate) fn finish_sync_jobs(body: &mut Body<'_, '_>, ctx: &mut Context, name: &Identifier) {
    if [name, &Identifier::new(perry_mir::INITIALIZER)]
        .into_iter()
        .any(|id| {
            body.state
                .program_facts
                .effects(id)
                .is_some_and(|f| f.effects.may_suspend)
        })
    {
        drain_jobs(body, ctx);
        body.runtime_void(ctx, Runtime::TaskCloseSet, vec![]);
    }
}
