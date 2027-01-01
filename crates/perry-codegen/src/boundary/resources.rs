//! Opaque resource lowering and acknowledgement-scoped canonical ownership changes.
use super::*;
use perry_contract::ResourceDefinition;
use pliron::{context::Ptr, operation::Operation, r#type::Typed};

bitflags::bitflags! {
    #[derive(Clone, Copy, Default)]
    pub(super) struct Handles: u8 {
        const RESOURCE = 1;
        const STREAM = 2;
        const FUTURE = 4;
    }
}

/// What discarding a value does with the canonical buffers of its strings and lists.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Buffers {
    Keep,
    Release,
}

/// How the runtime treats a handle that it wraps (`perry_resource_new`).
#[derive(Clone, Copy)]
enum HandleMode {
    Owned = 0,
    Borrowed = 1,
    BorrowedRepresentation = 2,
}

/// Future payloads are prepared in a separate transaction when their promise settles.
#[derive(Clone, Copy, Default)]
pub(super) struct LoweringEffects {
    pub(super) handles: Handles,
    pub(super) tracked: Handles,
}

impl LoweringEffects {
    fn either(self, other: Self) -> Self {
        Self {
            handles: self.handles.union(other.handles),
            tracked: self.tracked.union(other.tracked),
        }
    }

    pub(super) fn with_later_failure(mut self, can_fail: bool) -> Self {
        if can_fail {
            self.tracked = self.tracked.union(self.handles);
        }
        self
    }

    pub(super) fn then(self, next: Self) -> Self {
        self.with_later_failure(next.handles.intersects(Handles::RESOURCE | Handles::STREAM))
            .either(next)
    }
}

impl AbiType {
    pub(super) fn has_handles(&self) -> bool {
        !self.lowering_effects().handles.is_empty()
    }

    pub(super) fn lowering_effects(&self) -> LoweringEffects {
        use LoweringEffects as Effects;
        match &self.kind {
            AbiKind::Resource { owned, .. } => Effects {
                handles: Handles::RESOURCE,
                tracked: if *owned {
                    Handles::empty()
                } else {
                    Handles::RESOURCE
                },
            },
            AbiKind::ByteStream => Effects {
                handles: Handles::STREAM,
                ..Effects::default()
            },
            AbiKind::Future { .. } => Effects {
                handles: Handles::FUTURE,
                ..Effects::default()
            },
            AbiKind::Record(record) => record
                .fields
                .iter()
                .map(|(_, f)| f.ty.lowering_effects())
                .fold(Effects::default(), Effects::then),
            AbiKind::Sum(sum) => sum
                .cases()
                .filter_map(|(_, f)| f)
                .map(|f| f.ty.lowering_effects())
                .fold(Effects::default(), Effects::either),
            AbiKind::List(element) => {
                let item = element.lowering_effects();
                item.then(item)
            }
            _ => Effects::default(),
        }
    }

    pub(super) fn needs_discard(&self, buffers: Buffers) -> bool {
        match &self.kind {
            AbiKind::String => buffers == Buffers::Release,
            AbiKind::List(element) => buffers == Buffers::Release || element.needs_discard(buffers),
            AbiKind::Resource { owned: true, .. }
            | AbiKind::ByteStream
            | AbiKind::Future { .. } => true,
            AbiKind::Record(record) => record
                .fields
                .iter()
                .any(|(_, field)| field.ty.needs_discard(buffers)),
            AbiKind::Sum(sum) => sum
                .cases()
                .any(|(_, field)| field.is_some_and(|f| f.ty.needs_discard(buffers))),
            _ => false,
        }
    }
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
    let mut b = FunctionLowering::glue(state, ctx, &function);
    let (next, drop) = b.drain_loop(ctx, Runtime::ResourceDropNext, vec![]);
    let handle = b.num(ctx, NumOpcode::I32WrapI64, vec![drop]);
    let shift = b.i64_const(ctx, 32);
    let kind = b.num(ctx, NumOpcode::I64ShrU, vec![drop, shift]);
    let kind = b.num(ctx, NumOpcode::I32WrapI64, vec![kind]);
    let resources = b.state.resources;
    for (&key, resource) in resources {
        let key = b.i32_const(ctx, key as i32 + 1);
        let matches = b.num(ctx, NumOpcode::I32Eq, vec![kind, key]);
        let other = b.enter_if(ctx, matches);
        b.resource_drop(ctx, resource, handle);
        b.br(ctx, next, vec![]);
        b.block = other;
    }
    b.trap(ctx);
    b.attach(ctx);
    if state.uses_gc_poll {
        let poll = FuncOp::new(ctx, pliron::ident!("perry_gc_poll"), ty);
        let mut b = FunctionLowering::glue(state, ctx, &poll);
        b.runtime_void(ctx, Runtime::GcCheck, vec![]);
        b.drain_resources(ctx);
        b.finish(ctx, vec![]);
    }
}

impl<'e> FunctionLowering<'_, 'e> {
    /// Expire incoming call borrows at `task.return` without asserting that post-return async
    /// import transfer scopes have finished.
    pub(super) fn expire_call_borrows(&mut self, ctx: &mut Context) {
        if self.state.resources.is_empty() {
            return;
        }
        self.runtime_void(ctx, Runtime::ResourceTaskExpireBorrows, vec![]);
        self.drain_resources(ctx);
    }

    pub(super) fn return_resources(&mut self, ctx: &mut Context) {
        if self.state.resources.is_empty() {
            return;
        }
        self.runtime_void(ctx, Runtime::ResourceTaskReturn, vec![]);
        self.runtime_void(ctx, Runtime::GcBoundary, vec![]);
        self.drain_resources(ctx);
    }
    pub(crate) fn drain_resources(&mut self, ctx: &mut Context) {
        if self.state.resources.is_empty() {
            return;
        }
        // This is a generated function, not a runtime helper import.
        self.call_void(ctx, pliron::ident!("perry_resources_drain"), vec![]);
    }

    pub(super) fn resource(&self, key: u32) -> Result<&'e ResourceDefinition> {
        self.state
            .resources
            .get(&key)
            .copied()
            .ok_or_else(|| internal!("no reachable value has resource type {key}"))
    }

    /// Call `[resource-new]` or `[resource-rep]` of resource `key`.
    fn resource_value(
        &mut self,
        ctx: &mut Context,
        key: u32,
        operation: &str,
        argument: Value,
    ) -> Result<Value> {
        let builtin = resource_builtin(self.resource(key)?, operation);
        let host = ValueHost::Foreign(builtin, WasmType::I32);
        Ok(self.preserving_task(ctx, |b, ctx| b.host(ctx, host, vec![argument])))
    }

    /// Call `[resource-drop]` of `resource`.
    pub(super) fn resource_drop(
        &mut self,
        ctx: &mut Context,
        resource: &ResourceDefinition,
        handle: Value,
    ) {
        let host = EffectHost::Foreign(resource_builtin(resource, "drop"));
        self.preserving_task(ctx, |b, ctx| b.host_void(ctx, host, vec![handle]));
    }

    /// Open a non-nesting canonical lowering transaction recording rollback state for resources,
    /// GC root marks, and newly lowered outbound streams/futures.
    pub(super) fn begin_boundary(
        &mut self,
        ctx: &mut Context,
        tracked: Handles,
        roots: Option<Value>,
    ) -> Result<()> {
        ensure_internal!(
            self.boundary_tx.scope.is_none()
                && self.boundary_tx.stream_mark.is_none()
                && self.boundary_tx.future_mark.is_none(),
            "boundary transactions are not nested; the previous one must end first"
        );
        self.boundary_tx = crate::BoundaryRollback {
            scope: tracked
                .contains(Handles::RESOURCE)
                .then(|| self.runtime(ctx, Runtime::ResourceScopeNew, vec![])),
            roots,
            moved_owner: None,
            stream_mark: tracked
                .contains(Handles::STREAM)
                .then(|| self.runtime(ctx, Runtime::WebStreamLowerMark, vec![])),
            future_mark: tracked
                .contains(Handles::FUTURE)
                .then(|| self.runtime(ctx, Runtime::FutureWriteMark, vec![])),
        };
        Ok(())
    }
    pub(super) fn commit_resources(&mut self, ctx: &mut Context) {
        if let Some(scope) = self.boundary_tx.scope {
            self.runtime_void(ctx, Runtime::ResourceScopeCommit, vec![scope]);
        }
        if let Some(mark) = self.boundary_tx.stream_mark.take() {
            self.runtime_void(ctx, Runtime::WebStreamLowerCommit, vec![mark]);
        }
        self.boundary_tx.future_mark = None;
        self.boundary_tx.moved_owner = None;
    }
    pub(super) fn finish_resources(&mut self, ctx: &mut Context) {
        if let Some(scope) = self.boundary_tx.scope.take() {
            self.runtime_void(ctx, Runtime::ResourceScopeFinish, vec![scope]);
            self.drain_resources(ctx);
        }
        self.boundary_tx = crate::BoundaryRollback::default();
    }
    pub(super) fn rollback_boundary(&mut self, ctx: &mut Context) {
        if let Some(owner) = self.boundary_tx.moved_owner {
            self.runtime_void(ctx, Runtime::ResourceRestore, vec![owner]);
        }
        let had_scope = self.boundary_tx.scope.is_some();
        if let Some(scope) = self.boundary_tx.scope {
            self.runtime_void(ctx, Runtime::ResourceScopeFinish, vec![scope]);
        }
        if let Some(mark) = self.boundary_tx.stream_mark {
            self.runtime_void(ctx, Runtime::WebStreamLowerRollback, vec![mark]);
        }
        if let Some(mark) = self.boundary_tx.future_mark {
            self.call_void(ctx, WRITE_ROLLBACK, vec![mark]);
        }
        if let Some(roots) = self.boundary_tx.roots {
            self.reset_roots(ctx, roots);
        }
        if had_scope {
            self.drain_resources(ctx);
        }
    }
    pub(super) fn resource_status(&mut self, ctx: &mut Context) {
        let status = self.runtime(ctx, Runtime::Status, vec![]);
        let normal = self.enter_if(ctx, status);
        self.rollback_boundary(ctx);
        if self.throws {
            let (target, args) = self.throw_target(ctx, status);
            self.br(ctx, target, args);
        } else {
            self.task_free(ctx);
            self.trap(ctx);
        }
        self.block = normal;
    }
    fn check_resource_type(&self, ctx: &Context, ty: TypeHandle, key: u32) -> Result<()> {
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
        &mut self,
        ctx: &mut Context,
        key: u32,
        owned: bool,
        ty: TypeHandle,
        handle: Value,
    ) -> Result<Value> {
        self.check_resource_type(ctx, ty, key)?;
        let mode = if owned {
            HandleMode::Owned
        } else if self.resource(key)?.exported {
            HandleMode::BorrowedRepresentation
        } else {
            HandleMode::Borrowed
        };
        Ok(self.wrap_resource(ctx, key, mode, handle))
    }

    fn wrap_resource(
        &mut self,
        ctx: &mut Context,
        key: u32,
        mode: HandleMode,
        handle: Value,
    ) -> Value {
        let mode = self.i32_const(ctx, mode as i32);
        let key = self.i32_const(ctx, key as i32);
        self.runtime(ctx, Runtime::ResourceNew, vec![key, handle, mode])
    }

    pub(super) fn lower_resource(
        &mut self,
        ctx: &mut Context,
        key: u32,
        owned: bool,
        ty: TypeHandle,
        value: Value,
    ) -> Result<Value> {
        self.check_resource_type(ctx, ty, key)?;
        let handle = if let Some(scope) = self.boundary_tx.scope {
            let own = self.i32_const(ctx, i32::from(owned));
            self.runtime(ctx, Runtime::ResourceLower, vec![scope, value, own])
        } else if !owned {
            self.runtime(ctx, Runtime::ResourceBorrowEnter, vec![value])
        } else {
            self.runtime(ctx, Runtime::ResourceTake, vec![value])
        };
        self.resource_status(ctx);
        Ok(handle)
    }

    pub(crate) fn resource_helper(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        operation: perry_mir::ResourceAction,
    ) -> Result<()> {
        use perry_mir::ResourceAction;
        let value = self.operand(ctx, op, 0)?;
        let result = match operation {
            ResourceAction::New(key) | ResourceAction::Retain(key) => {
                let rep = if matches!(operation, ResourceAction::Retain(_)) {
                    let owner = self.resource_owner(ctx, key);
                    self.runtime(ctx, Runtime::ResourceRetain, vec![owner, value])
                } else {
                    self.num(ctx, NumOpcode::I32TruncSatF64U, vec![value])
                };
                let handle = self.resource_value(ctx, key, "new", rep)?;
                let ty = op.deref(ctx).get_result(0).get_type(ctx);
                self.check_resource_type(ctx, ty, key)?;
                self.wrap_resource(ctx, key, HandleMode::Owned, handle)
            }
            ResourceAction::Drop => {
                self.runtime_void(ctx, Runtime::ResourceDrop, vec![value]);
                self.resource_status(ctx);
                self.drain_resources(ctx);
                return Ok(());
            }
            ResourceAction::Representation(key) => {
                let rep = self.resource_representation(ctx, key, value)?;
                self.num(ctx, NumOpcode::F64ConvertI32U, vec![rep])
            }
            ResourceAction::Lookup(key) | ResourceAction::Release(key) => {
                let release = matches!(operation, ResourceAction::Release(_));
                let rep = if release {
                    self.num(ctx, NumOpcode::I32TruncSatF64U, vec![value])
                } else {
                    self.resource_representation(ctx, key, value)?
                };
                let owner = self.resource_owner(ctx, key);
                let release = self.i32_const(ctx, i32::from(release));
                let instance =
                    self.runtime(ctx, Runtime::ResourceInstance, vec![owner, rep, release]);
                self.resource_status(ctx);
                instance
            }
        };
        self.define(ctx, op, result);
        Ok(())
    }

    /// One stable, non-null pin owner per canonical kind, distinct from every heap task.
    fn resource_owner(&mut self, ctx: &mut Context, key: u32) -> Value {
        let marker = self.state.data.words([key]);
        self.i32_const(ctx, marker as i32)
    }

    fn resource_representation(
        &mut self,
        ctx: &mut Context,
        key: u32,
        value: Value,
    ) -> Result<Value> {
        let handle = self.runtime(ctx, Runtime::ResourceHandle, vec![value]);
        self.resource_status(ctx);
        let rep = self.runtime(ctx, Runtime::ResourceIsRep, vec![value]);
        let i32 = i32_type(ctx);
        let done = self.new_block(ctx, vec![i32]);
        self.br_if(ctx, rep, (done, vec![handle]));
        let representation = self.resource_value(ctx, key, "rep", handle)?;
        Ok(self.join_value(ctx, done, representation))
    }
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
            crate::aggregates::RecordLayouts::prepare(ctx, &[function])
                .unwrap()
                .resources,
            std::collections::HashSet::from([7])
        );
    }
}
