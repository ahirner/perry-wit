//! Opaque resource lowering and acknowledgement-scoped canonical ownership changes.
use super::*;
use crate::{emit::memory, value::exceptions};
use perry_contract::ResourceDefinition;
use pliron::{context::Ptr, operation::Operation, r#type::Typed};

/// How the runtime treats a handle that it wraps (`perry_resource_new`).
#[derive(Clone, Copy)]
enum HandleMode {
    Owned = 0,
    Borrowed = 1,
    BorrowedRepresentation = 2,
}

/// The canonical `[resource-<operation>]` built-in of `resource`, taking one handle.
fn resource_builtin(resource: &ResourceDefinition, operation: &str) -> Foreign {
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
    let resources = b.state.resources;
    for (&key, resource) in resources {
        let key = b.cursor.i32_const(ctx, key as i32 + 1);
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

pub(super) fn resource<'e>(body: &Body<'_, 'e>, key: u32) -> Result<&'e ResourceDefinition> {
    body.state
        .resources
        .get(&key)
        .copied()
        .ok_or_else(|| internal!("no reachable value has resource type {key}"))
}

/// Call `[resource-new]` or `[resource-rep]` of resource `key`.
fn resource_value(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    key: u32,
    operation: &str,
    argument: Value,
) -> Result<Value> {
    let builtin = resource_builtin(resource(body, key)?, operation);
    let host = ValueHost::Foreign(builtin, WasmType::I32);
    Ok(body.preserving_task(ctx, |b, ctx| b.host(ctx, host, vec![argument])))
}

/// Call `[resource-drop]` of `resource`.
pub(super) fn resource_drop(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    resource: &ResourceDefinition,
    handle: Value,
) {
    let host = EffectHost::Foreign(resource_builtin(resource, "drop"));
    body.preserving_task(ctx, |b, ctx| b.host_void(ctx, host, vec![handle]));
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
        body.transaction.scope.is_none()
            && body.transaction.stream_mark.is_none()
            && body.transaction.future_mark.is_none(),
        "boundary transactions are not nested; the previous one must end first"
    );
    body.transaction = crate::emit::BoundaryRollback {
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
    if let Some(scope) = body.transaction.scope {
        body.runtime_void(ctx, Runtime::ResourceScopeCommit, vec![scope]);
    }
    if let Some(mark) = body.transaction.stream_mark.take() {
        body.runtime_void(ctx, Runtime::WebStreamLowerCommit, vec![mark]);
    }
    body.transaction.future_mark = None;
    body.transaction.moved_owner = None;
}

pub(super) fn finish_resources(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if let Some(scope) = body.transaction.scope.take() {
        body.runtime_void(ctx, Runtime::ResourceScopeFinish, vec![scope]);
        drain_resources(body, ctx);
    }
    body.transaction = crate::emit::BoundaryRollback::default();
}

pub(super) fn rollback_boundary(body: &mut Body<'_, '_>, ctx: &mut Context) {
    if let Some(owner) = body.transaction.moved_owner {
        body.runtime_void(ctx, Runtime::ResourceRestore, vec![owner]);
    }
    let had_scope = body.transaction.scope.is_some();
    if let Some(scope) = body.transaction.scope {
        body.runtime_void(ctx, Runtime::ResourceScopeFinish, vec![scope]);
    }
    if let Some(mark) = body.transaction.stream_mark {
        body.runtime_void(ctx, Runtime::WebStreamLowerRollback, vec![mark]);
    }
    if let Some(mark) = body.transaction.future_mark {
        body.cursor.call_void(ctx, WRITE_ROLLBACK, vec![mark]);
    }
    if let Some(roots) = body.transaction.roots {
        memory::reset_roots(body, ctx, roots);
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
        let (target, args) = exceptions::throw_target(body, ctx, status);
        body.cursor.br(ctx, target, args);
    } else {
        memory::task_free(body, ctx);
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
    let mode = if owned {
        HandleMode::Owned
    } else if resource(body, key)?.exported {
        HandleMode::BorrowedRepresentation
    } else {
        HandleMode::Borrowed
    };
    Ok(wrap_resource(body, ctx, key, mode, handle))
}

fn wrap_resource(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    key: u32,
    mode: HandleMode,
    handle: Value,
) -> Value {
    let mode = body.cursor.i32_const(ctx, mode as i32);
    let key = body.cursor.i32_const(ctx, key as i32);
    body.runtime(ctx, Runtime::ResourceNew, vec![key, handle, mode])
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
    let handle = if let Some(scope) = body.transaction.scope {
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
            let handle = resource_value(body, ctx, key, "new", rep)?;
            let ty = op.deref(ctx).get_result(0).get_type(ctx);
            check_resource_type(ctx, ty, key)?;
            wrap_resource(body, ctx, key, HandleMode::Owned, handle)
        }
        ResourceAction::Drop => {
            body.runtime_void(ctx, Runtime::ResourceDrop, vec![value]);
            resource_status(body, ctx);
            drain_resources(body, ctx);
            return Ok(());
        }
        ResourceAction::Representation(key) => {
            let rep = resource_representation(body, ctx, key, value)?;
            body.cursor.num(ctx, NumOpcode::F64ConvertI32U, vec![rep])
        }
        ResourceAction::Lookup(key) | ResourceAction::Release(key) => {
            let release = matches!(operation, ResourceAction::Release(_));
            let rep = if release {
                body.cursor
                    .num(ctx, NumOpcode::I32TruncSatF64U, vec![value])
            } else {
                resource_representation(body, ctx, key, value)?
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
) -> Result<Value> {
    let handle = body.runtime(ctx, Runtime::ResourceHandle, vec![value]);
    resource_status(body, ctx);
    let rep = body.runtime(ctx, Runtime::ResourceIsRep, vec![value]);
    let i32 = i32_type(ctx);
    let done = body.cursor.new_block(ctx, vec![i32]);
    body.cursor.br_if(ctx, rep, (done, vec![handle]));
    let representation = resource_value(body, ctx, key, "rep", handle)?;
    Ok(body.cursor.join_value(ctx, done, representation))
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
        drain_resources(body, ctx);
    }
    task
}

#[cfg(test)]
mod tests {
    use super::*;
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
            crate::records::RecordLayouts::prepare(ctx, &[function])
                .unwrap()
                .resources,
            std::collections::HashSet::from([7])
        );
    }
}
