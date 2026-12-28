//! Opaque resource lowering and acknowledgement-scoped canonical ownership changes.
use super::*;
use crate::image::ModuleState;
use pliron::{context::Ptr, operation::Operation, r#type::Typed};

pub(crate) fn emit_drain(ctx: &mut Context, state: &mut ModuleState) {
    if state.resources.is_empty() {
        return;
    }
    let ty = FunctionType::get(ctx, vec![], vec![]);
    let function = FuncOp::new(ctx, pliron::ident!("perry_resources_drain"), ty);
    let mut b = Body::glue(state, ctx, &function);
    let (next, drop) = b.drain_loop(ctx, Runtime::ResourceDropNext, vec![]);
    let handle = b.cursor.num(ctx, NumOpcode::I32WrapI64, vec![drop]);
    let shift = b.cursor.i64_const(ctx, 32);
    let kind = b.cursor.num(ctx, NumOpcode::I64ShrU, vec![drop, shift]);
    let kind = b.cursor.num(ctx, NumOpcode::I32WrapI64, vec![kind]);
    for &resource in b.state.resources.keys() {
        let key = b.cursor.i32_const(ctx, resource as i32 + 1);
        let matches = b.cursor.num(ctx, NumOpcode::I32Eq, vec![kind, key]);
        let other = b.cursor.enter_if(ctx, matches);
        resource_drop(&mut b, ctx, resource, handle);
        b.cursor.br(ctx, next, vec![]);
        b.cursor.block = other;
    }
    b.cursor.trap(ctx);
    b.attach(ctx);
    if state.uses_gc_poll {
        let poll = FuncOp::new(ctx, pliron::ident!("perry_gc_poll"), ty);
        let mut b = Body::glue(state, ctx, &poll);
        b.runtime_void(ctx, Runtime::GcCheck, vec![]);
        drain_resources(&mut b, ctx);
        b.finish(ctx, vec![]);
    }
}

/// Expire incoming call borrows at `task.return` without asserting that post-return async
/// import transfer scopes have finished.
pub(super) fn expire_call_borrows(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if body.state.resources.is_empty() {
        return;
    }
    body.runtime_void(ctx, Runtime::ResourceTaskExpireBorrows, vec![]);
    drain_resources(body, ctx);
}

pub(super) fn return_resources(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if body.state.resources.is_empty() {
        return;
    }
    body.runtime_void(ctx, Runtime::ResourceTaskReturn, vec![]);
    body.runtime_void(ctx, Runtime::GcBoundary, vec![]);
    drain_resources(body, ctx);
}

pub(super) fn drain_resources(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if body.state.resources.is_empty() {
        return;
    }
    // This is a generated function, not a runtime helper import.
    body.cursor
        .call_void(ctx, pliron::ident!("perry_resources_drain"), vec![]);
}

/// Call `[resource-new]` or `[resource-rep]` of resource `key`.
fn resource_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    key: u32,
    operation: &str,
    argument: Value,
) -> Value {
    let host = ValueHost::Foreign(resource_builtin(body.state, key, operation), WasmType::I32);
    body.preserving_task(ctx, |b, ctx| b.host(ctx, host, vec![argument]))
}

/// Call `[resource-drop]` of resource `key`.
pub(super) fn resource_drop(body: &mut Body<'_, '_>, ctx: &mut Context, key: u32, handle: Value) {
    let host = EffectHost::Foreign(resource_builtin(body.state, key, "drop"));
    body.preserving_task(ctx, |b, ctx| b.host_void(ctx, host, vec![handle]));
}

/// The canonical `[resource-<operation>]` built-in of resource `key`, taking one handle.
fn resource_builtin(state: &ModuleState<'_>, key: u32, operation: &str) -> Foreign {
    let resource = &state.resources[&key];
    let module = if resource.exported {
        format!("[export]{}", resource.module)
    } else {
        resource.module.clone()
    };
    Foreign {
        module,
        name: format!("[resource-{operation}]{}", resource.name),
        params: vec![WasmType::I32],
    }
}

/// Open a non-nesting canonical lowering transaction recording rollback state for resources,
/// GC root marks, and newly lowered outbound streams/futures.
pub(super) fn begin_boundary(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    tracked: Handles,
    roots: Option<Value>,
) -> Result<()> {
    ensure_internal!(
        body.boundary.scope.is_none()
            && body.boundary.stream_mark.is_none()
            && body.boundary.future_mark.is_none(),
        "boundary transactions are not nested; the previous one must end first"
    );
    body.boundary = crate::body::BoundaryRollback {
        scope: tracked
            .contains(Handles::RESOURCE)
            .then(|| body.runtime(ctx, Runtime::ResourceScopeNew, vec![])),
        roots,
        moved_owner: None,
        stream_mark: tracked
            .contains(Handles::STREAM)
            .then(|| body.runtime(ctx, Runtime::WebStreamLowerMark, vec![])),
        future_mark: tracked
            .contains(Handles::FUTURE)
            .then(|| body.runtime(ctx, Runtime::FutureWriteMark, vec![])),
    };
    Ok(())
}

pub(super) fn commit_resources(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if let Some(scope) = body.boundary.scope {
        body.runtime_void(ctx, Runtime::ResourceScopeCommit, vec![scope]);
    }
    if let Some(mark) = body.boundary.stream_mark.take() {
        body.runtime_void(ctx, Runtime::WebStreamLowerCommit, vec![mark]);
    }
    body.boundary.future_mark = None;
    body.boundary.moved_owner = None;
}

pub(super) fn finish_resources(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if let Some(scope) = body.boundary.scope.take() {
        body.runtime_void(ctx, Runtime::ResourceScopeFinish, vec![scope]);
        drain_resources(body, ctx);
    }
    body.boundary = crate::body::BoundaryRollback::default();
}

pub(super) fn rollback_boundary(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if let Some(owner) = body.boundary.moved_owner {
        body.runtime_void(ctx, Runtime::ResourceRestore, vec![owner]);
    }
    let had_scope = body.boundary.scope.is_some();
    if let Some(scope) = body.boundary.scope {
        body.runtime_void(ctx, Runtime::ResourceScopeFinish, vec![scope]);
    }
    if let Some(mark) = body.boundary.stream_mark {
        body.runtime_void(ctx, Runtime::WebStreamLowerRollback, vec![mark]);
    }
    if let Some(mark) = body.boundary.future_mark {
        body.cursor.call_void(ctx, WRITE_ROLLBACK, vec![mark]);
    }
    if let Some(roots) = body.boundary.roots {
        crate::memory::reset_roots(body, ctx, roots);
    }
    if had_scope {
        drain_resources(body, ctx);
    }
}

pub(super) fn resource_status(body: &mut Body<'_, '_>, ctx: &mut Context) {
    let status = body.runtime(ctx, Runtime::Status, vec![]);
    let normal = body.cursor.enter_if(ctx, status);
    rollback_boundary(body, ctx);
    if body.exits.throws {
        let (target, args) = crate::exceptions::throw_target(body, ctx, status);
        body.cursor.br(ctx, target, args);
    } else {
        crate::memory::task_free(body, ctx);
        body.cursor.trap(ctx);
    }
    body.cursor.block = normal;
}

fn check_resource_type(ctx: &Context, ty: TypeHandle, key: u32) -> Result<()> {
    ensure_diag!(
        ty.deref(ctx)
            .downcast_ref::<perry_mir::ResourceType>()
            .is_some_and(|r| r.key() == key),
        codes::CONTRACT_MISMATCH,
        "WIT resource requires its declared opaque SDK type"
    );
    Ok(())
}

pub(super) fn lift_resource(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    key: u32,
    owned: bool,
    ty: TypeHandle,
    handle: Value,
) -> Result<Value> {
    check_resource_type(ctx, ty, key)?;
    let representation = body.state.resources[&key].exported;
    let mode = body.cursor.i32_const(
        ctx,
        if owned {
            0
        } else if representation {
            2
        } else {
            1
        },
    );
    let key = body.cursor.i32_const(ctx, key as i32);
    Ok(body.runtime(ctx, Runtime::ResourceNew, vec![key, handle, mode]))
}

pub(super) fn lower_resource(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    key: u32,
    owned: bool,
    ty: TypeHandle,
    value: Value,
) -> Result<Value> {
    check_resource_type(ctx, ty, key)?;
    let handle = if let Some(scope) = body.boundary.scope {
        let own = body.cursor.i32_const(ctx, i32::from(owned));
        body.runtime(ctx, Runtime::ResourceLower, vec![scope, value, own])
    } else if !owned {
        body.runtime(ctx, Runtime::ResourceBorrowEnter, vec![value])
    } else {
        body.runtime(ctx, Runtime::ResourceTake, vec![value])
    };
    resource_status(body, ctx);
    Ok(handle)
}

pub(crate) fn resource_helper(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    operation: perry_mir::ResourceAction,
) -> Result<()> {
    use perry_mir::ResourceAction;
    let value = body.operand(ctx, op, 0)?;
    let result = match operation {
        ResourceAction::New(key) | ResourceAction::Retain(key) => {
            let rep = if matches!(operation, ResourceAction::Retain(_)) {
                let owner = resource_owner(body, ctx, key);
                body.runtime(ctx, Runtime::ResourceRetain, vec![owner, value])
            } else {
                body.cursor
                    .num(ctx, NumOpcode::I32TruncSatF64U, vec![value])
            };
            let handle = resource_value(body, ctx, key, "new", rep);
            let ty = op.deref(ctx).get_result(0).get_type(ctx);
            lift_resource(body, ctx, key, true, ty, handle)?
        }
        ResourceAction::Drop => {
            body.runtime_void(ctx, Runtime::ResourceDrop, vec![value]);
            resource_status(body, ctx);
            drain_resources(body, ctx);
            return Ok(());
        }
        ResourceAction::Representation(key) => {
            let rep = resource_representation(body, ctx, key, value);
            body.cursor.num(ctx, NumOpcode::F64ConvertI32U, vec![rep])
        }
        ResourceAction::Lookup(key) | ResourceAction::Release(key) => {
            let release = matches!(operation, ResourceAction::Release(_));
            let rep = if release {
                body.cursor
                    .num(ctx, NumOpcode::I32TruncSatF64U, vec![value])
            } else {
                resource_representation(body, ctx, key, value)
            };
            let owner = resource_owner(body, ctx, key);
            let release = body.cursor.i32_const(ctx, i32::from(release));
            let instance = body.runtime(ctx, Runtime::ResourceInstance, vec![owner, rep, release]);
            resource_status(body, ctx);
            instance
        }
    };
    body.define(ctx, op, result);
    Ok(())
}

/// One stable, non-null pin owner per canonical kind, distinct from every heap task.
fn resource_owner(body: &mut Body<'_, '_>, ctx: &mut Context, key: u32) -> Value {
    let marker = body.state.data.words([key]);
    body.cursor.i32_const(ctx, marker as i32)
}

fn resource_representation(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    key: u32,
    value: Value,
) -> Value {
    let handle = body.runtime(ctx, Runtime::ResourceHandle, vec![value]);
    resource_status(body, ctx);
    let rep = body.runtime(ctx, Runtime::ResourceIsRep, vec![value]);
    let i32 = i32_type(ctx);
    let done = body.cursor.new_block(ctx, vec![i32]);
    body.cursor.br_if(ctx, rep, (done, vec![handle]));
    let representation = resource_value(body, ctx, key, "rep", handle);
    body.cursor.join_value(ctx, done, representation)
}

/// Enter the current export's task, and with it the collector: the task's scheduler
/// roots register, and resources released since the last entry are dropped.
pub(crate) fn task_enter(body: &mut Body<'_, '_>, ctx: &mut Context) -> Value {
    let task = body.runtime(ctx, Runtime::TaskEnter, vec![]);
    if body.state.collectible {
        if body.state.memory_checks {
            let flags = body.cursor.i32_const(ctx, 3);
            body.runtime_void(ctx, Runtime::GcDebug, vec![flags]);
        }
        body.runtime_void(ctx, Runtime::GcTaskEnter, vec![]);
        crate::boundary::resources::drain_resources(body, ctx);
    }
    task
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::records::RecordLayouts;
    use pliron::{irfmt::parsers::type_parser, parsable::parse_from_str};

    #[test]
    fn finds_resource_reachable_only_through_a_value_union() {
        let ctx = &mut Context::new();
        let union = parse_from_str(
            type_parser(),
            ctx,
            r#"perry.value_union <perry.variant <
                "string": perry.string,
                "object": perry.record <Envelope { handle: perry.resource <7> }>
            >>"#,
        )
        .unwrap();
        union.deref(ctx).verify(ctx).unwrap();
        let signature = FunctionType::get(ctx, vec![union], vec![]);
        let function = FuncOp::new(ctx, pliron::ident!("receive"), signature);
        assert_eq!(
            RecordLayouts::prepare(ctx, &[function]).unwrap().resources,
            std::collections::HashSet::from([7])
        );
    }
}
