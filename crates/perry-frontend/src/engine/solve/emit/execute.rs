use super::{
    FramePlan, Idx, Symbols,
    registers::Registers,
    value::{self, Block, checked, pack},
};
use crate::engine::{
    relation::{OriginId, Place},
    solve::{
        agenda::Actual,
        body::{Branch, Effect},
        issue::{Allocation, Applied, CallWriter, FunctionReader, Instructions},
        property::Provenance,
        transfer::Emission,
    },
};
use perry_mir::{self as mir, PlironResultExt, site::Wire};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{builtin::op_interfaces::SymbolOpInterface, context::Context, op::Op, r#type::Typed};

impl FunctionReader for (super::scalar::Code<'_>, &mut Context, &Registers) {
    type Value = Result<pliron::value::Value>;

    fn read(&mut self, source: u32, optional: bool) -> Self::Value {
        let (code, ctx, regs) = self;
        let v = regs.read(code.block, ctx, source)?;
        if optional {
            Ok(value::put(
                code.block,
                mir::UnwrapOp::receiver(ctx, v, || None).to_diag(ctx)?,
                ctx,
            ))
        } else {
            Ok(v)
        }
    }

    fn require(self, value: Self::Value) -> Self::Value {
        let (code, ctx, _) = self;
        let value = value?;
        let callee = code.json(ctx, value);
        let construct = code.flag(ctx, false);
        code.service(
            ctx,
            mir::Intrinsic::JsonFunctionIndex,
            vec![callee, construct],
        );
        Ok(value)
    }
}

struct CallSite<'a> {
    block: Block,
    functions: &'a Symbols<'a>,
    args: Vec<pliron::value::Value>,
}

impl CallWriter for CallSite<'_> {
    type Value = Result<pliron::value::Value>;
    type Context = Context;

    fn call(
        self,
        ctx: &mut Context,
        target: super::InstanceId,
        ty: pliron::r#type::TypeHandle,
    ) -> Self::Value {
        let symbol = self.functions[target].op.get_symbol_name(ctx);
        let op = mir::CallOp::new(ctx, symbol, self.args, vec![ty]).get_operation();
        op.insert_at_back(self.block, ctx);
        Ok(op.deref(ctx).get_result(0))
    }

    fn start(
        self,
        ctx: &mut Context,
        target: super::InstanceId,
        ty: pliron::r#type::TypeHandle,
    ) -> Self::Value {
        let symbol = self.functions[target].op.get_symbol_name(ctx);
        let args = self.args;
        Ok(value::put(
            self.block,
            mir::AsyncCallOp::new(ctx, symbol, args, ty),
            ctx,
        ))
    }
}

fn invoke(
    block: Block,
    ctx: &mut Context,
    regs: &mut Registers,
    flow: &mut super::flow::Flow,
    call: Applied<'_>,
    functions: &Symbols,
) -> Result<()> {
    flow.check_handler(call.call.site.handler)?;
    let fixed = call.call.body.arity as usize;
    let rest = call.call.body.rest;
    let types = call.types.registers();
    let code = super::scalar::Code { block, types };
    let mut tail = None;
    let mut args = Vec::with_capacity(fixed + usize::from(rest.is_some()));
    let mut items = Vec::with_capacity(call.call.arity() - fixed);
    for i in 0..call.call.arity() {
        let a = call.argument(ctx, i);
        let x = match a.actual {
            Actual::Value(r) => {
                let v = regs.read(block, ctx, r)?;
                pack(block, ctx, v, a.target, a.packing)?
            }
            Actual::Omitted => value::absent(block, ctx, mir::Absent::Undefined, a.target),
            Actual::Spread(r, index) => {
                let seq = match tail {
                    Some(v) => v,
                    None => {
                        let raw = regs.read(block, ctx, r)?;
                        let v = code.json(ctx, raw);
                        tail = Some(v);
                        v
                    }
                };
                let k = code.literal(ctx, index as f64);
                let item = code.service(ctx, mir::Intrinsic::JsonIndex, vec![seq, k]);
                pack(block, ctx, item, a.target, a.packing)?
            }
        };
        if i < fixed {
            args.push(x);
        } else {
            items.push(x);
        }
    }
    if rest.is_some() {
        let storage = call.callee.registers[fixed].site.storage;
        let list = super::access::list(code, ctx, storage, items)?;
        if let Some(walk) = call.rest() {
            if let Some(item) = super::access::traverse(flow, ctx, types, regs, &walk)? {
                let body = flow
                    .code(types)
                    .ok_or_else(|| Diagnostic::internal("missing argument list"))?;
                super::access::append(body, ctx, list, item)?;
            }
            flow.transfer(ctx, Branch::End, types, |b, c, r| regs.read(b, c, r))?;
        }
        args.push(list);
    }
    let block = flow
        .code(types)
        .ok_or_else(|| Diagnostic::internal("missing continuation"))?
        .block;
    let (result, reply) = call.receive(
        CallSite {
            block,
            functions,
            args,
        },
        ctx,
    );
    let result = result?;
    let types = call.types.registers();
    let source = reply
        .as_ref()
        .map_or(types.never, |assignment| assignment.movement.source);
    let Some(result) = flow.resume(ctx, types, checked(ctx, result, source)?)? else {
        return Ok(());
    };
    let reply = reply.ok_or_else(|| Diagnostic::internal("missing call result"))?;
    let v = pack(block, ctx, result, reply.movement.target, reply.packing)?;
    let Place::Local(r) = reply.place else {
        return Err(Diagnostic::internal("nonlocal call result"));
    };
    regs.store(r, v);
    Ok(())
}

pub(super) fn body(
    ctx: &mut Context,
    dispatch: Emission<'_>,
    plan: &FramePlan,
    functions: &Symbols,
) -> Result<()> {
    let function = &functions[plan.owner];
    let summary = &dispatch.code[plan.template.index()];
    let block = function.op.get_entry_block(ctx);
    let mut flow = super::flow::Flow::new(ctx, &function.op);
    let mut regs = Registers::new(ctx, block, plan, summary)?;
    let mut boundary = super::boundary::Boundary::new(plan, dispatch.types);
    let adapter = function.adapter;
    let count = if adapter {
        summary.calls[0].arguments.len()
    } else {
        summary.arity as usize + usize::from(summary.rest.is_some())
    };
    for i in 0..count {
        let r = if adapter {
            summary.calls[0].arguments[i]
        } else {
            i as u32
        };
        let v = block.deref(ctx).get_argument(i);
        let param = if plan.boundary.is_some() {
            boundary.cross(block, ctx, v, Wire::Parameter(i))?
        } else {
            v
        };
        regs.store(
            r,
            checked(ctx, param, plan.registers[r as usize].site.storage)?,
        );
    }
    let mut steps = Instructions::new(dispatch, plan.owner);
    super::closures::open(block, ctx, &mut regs, plan, summary, &steps)?;
    if adapter || summary.rest.is_some() {
        boundary.prepare(block, ctx, steps.inputs(), |ctx, r| {
            regs.read(block, ctx, r)
        })?;
    }
    while let Some((pc, instruction)) = steps.next(ctx) {
        regs.enter(
            flow.code(dispatch.types.registers()).map(|c| c.block),
            ctx,
            plan,
            pc as usize,
        )?;
        if let Effect::Control(branch) = instruction {
            if matches!(branch, Branch::Loop(Some(_)))
                && let Some(code) = flow.code(dispatch.types.registers())
            {
                regs.carry(code.block, ctx, plan, branch)?;
            }
            let caught = if matches!(branch, Branch::Catch) {
                flow.handler()
            } else {
                None
            };
            flow.transfer(ctx, branch, dispatch.types.registers(), |b, c, r| {
                regs.read(b, c, r)
            })?;
            if let Some((r, _)) = caught
                && let Some(code) = flow.code(dispatch.types.registers())
            {
                let status = code.block.deref(ctx).get_argument(0);
                let error = value::put(code.block, mir::CatchOp::new(ctx, status), ctx);
                let value = code.json(ctx, error);
                regs.store(
                    r,
                    checked(ctx, value, plan.registers[r as usize].site.storage)?,
                );
            }
            if matches!(branch, Branch::Advance(Some(_)))
                && let Some(code) = flow.code(dispatch.types.registers())
            {
                regs.carry(code.block, ctx, plan, branch)?;
            }
            continue;
        }
        if let Effect::Access(ref m) = instruction
            && let Some(walk) = m.traversal()
        {
            let types = dispatch.types.registers();
            if let Some(item) = super::access::traverse(&mut flow, ctx, types, &regs, &walk)? {
                let code = flow
                    .code(types)
                    .ok_or_else(|| Diagnostic::internal("missing loop body"))?;
                super::access::store(code, ctx, plan, &mut regs, walk.destination.0.1, item)?;
            }
            continue;
        }
        let Some(code) = flow.code(dispatch.types.registers()) else {
            continue;
        };
        let block = code.block;
        match instruction {
            Effect::Invoke(call) => {
                invoke(block, ctx, &mut regs, &mut flow, call, functions)?;
            }
            Effect::Literal(r, val) => {
                let t = plan.registers[r as usize].site.storage;
                let v = value::literal(
                    block,
                    ctx,
                    dispatch.types.kind(val.ty),
                    val.origin == Provenance::Missing,
                    t,
                )?;
                regs.store(r, v);
            }
            Effect::Counter(x, _, r) => {
                let v = regs.read(block, ctx, x)?;
                regs.store(
                    r,
                    code.adapt(ctx, v, plan.registers[r as usize].site.storage)?,
                );
            }
            Effect::Copy(r, dest) => {
                let v = regs.read(block, ctx, r)?;
                let v = checked(ctx, v, dest.movement.source)?;
                let landing = dest
                    .deliver(value::Builder { ctx, block }, Ok(v))
                    .ok_or_else(|| {
                        Diagnostic::internal(format!(
                            "no lossless movement from {:?} to {:?}",
                            dest.movement.source.deref(ctx),
                            dest.movement.target.deref(ctx)
                        ))
                    })?;
                match landing {
                    (Place::Local(k), v) => regs.assign(
                        block,
                        ctx,
                        k,
                        checked(ctx, v?, dest.movement.target)?,
                        pc as usize,
                    )?,
                    (Place::Result, v) => {
                        let v = checked(ctx, v?, dest.movement.target)?;
                        let reply = if plan.boundary.is_some() {
                            boundary.cross(block, ctx, v, Wire::Result)?
                        } else if adapter {
                            let mov = plan.source_result(dispatch.types);
                            pack(
                                block,
                                ctx,
                                checked(ctx, v, mov.source)?,
                                mov.target,
                                mov.packing(ctx, dispatch.types.registers()),
                            )?
                        } else {
                            v
                        };
                        flow.reply(ctx, function.result.map(|_| reply))?;
                    }
                    (Place::Outside, _) => {
                        return Err(Diagnostic::internal("escape marker used as a destination"));
                    }
                    (Place::Exception(handler), v) => {
                        flow.check_handler(handler)?;
                        flow.raise(ctx, checked(ctx, v?, dest.movement.target)?)?
                    }
                }
            }
            Effect::Callable(check, r, _) => {
                let v = check.load((code, &mut *ctx, &regs))?;
                regs.store(r, checked(ctx, v, plan.registers[r as usize].site.storage)?);
            }
            Effect::Resume(src, step, r) => {
                use crate::engine::solve::body::Suspension;
                let v = regs.read(block, ctx, src)?;
                let target = plan.registers[r as usize].site.storage;
                let result = match step {
                    Suspension::Timer(d) => {
                        let delay = regs.read(block, ctx, d)?;
                        let delay = code.number(ctx, delay);
                        value::put(block, mir::TimerOp::new(ctx, delay, v, None), ctx)
                    }
                    Suspension::Reject => {
                        let reason = code.json(ctx, v);
                        let payload = mir::PromiseType::payload(ctx, target).to_diag(ctx)?;
                        value::put(
                            block,
                            mir::PromiseRejectedOp::new(ctx, reason, payload),
                            ctx,
                        )
                    }
                    Suspension::Resolve
                        if mir::typed::<mir::PromiseType>(ctx, v.get_type(ctx)).is_some() =>
                    {
                        v
                    }
                    Suspension::Resolve => {
                        value::put(block, mir::PromiseResolvedOp::new(ctx, v), ctx)
                    }
                    Suspension::Await(h) => {
                        flow.check_handler(h)?;
                        flow.settle(ctx, code.types, v, false)?
                    }
                    Suspension::Forward => flow.settle(ctx, code.types, v, true)?,
                };
                let here = flow
                    .code(code.types)
                    .ok_or_else(|| Diagnostic::internal("missing continuation"))?;
                if let Some(result) = flow.resume(ctx, code.types, result)? {
                    let movement = mir::movement::Movement {
                        source: result.get_type(ctx),
                        target,
                    };
                    let access = &plan.registers[r as usize].site.access;
                    let packing = movement.reading(ctx, code.types, access);
                    regs.store(r, pack(here.block, ctx, result, target, packing)?);
                }
            }
            Effect::CheckBinding(r) => regs.check(block, ctx, r)?,
            Effect::Control(..) => unreachable!(),
            Effect::Compute(calc, r) => {
                let (v, previous) = code.compute(ctx, calc, flow.position(), |ctx, k| {
                    regs.read(block, ctx, k)
                })?;
                if let Some((old, before)) = previous {
                    regs.store(
                        old,
                        checked(ctx, before, plan.registers[old as usize].site.storage)?,
                    );
                }
                regs.store(r, v);
            }
            Effect::Allocate(r, init) => {
                let t = plan.registers[r as usize].site.storage;
                let v = match init {
                    Allocation::Instance(..) => {
                        code.service(ctx, mir::Intrinsic::JsonObject, vec![])
                    }
                    Allocation::Record(p) => super::record::Literal {
                        object: plan.owner.local(r),
                        storage: t,
                        keys: dispatch.types.object_slice(p),
                        types: dispatch.types,
                    }
                    .allocate(code, ctx, &regs, &mut steps)?,
                    Allocation::Closure(function) => super::closures::allocate(
                        code,
                        ctx,
                        &regs,
                        &steps,
                        &dispatch,
                        OriginId((plan.owner.0, pc)),
                        function,
                    )?,
                    Allocation::Array => super::access::allocate(code, ctx, t)?,
                    Allocation::Witness(crate::engine::types::TyKind::Native(h))
                        if h == mir::HeadersType::get(ctx).into() =>
                    {
                        let v = code.service(ctx, mir::Intrinsic::HeadersNew, vec![]);
                        code.adapt(ctx, v, t)?
                    }
                    Allocation::Witness(crate::engine::types::TyKind::Native(h)) => {
                        let record = mir::typed::<mir::RecordType>(ctx, h)
                            .filter(|ty| {
                                matches!(
                                    ty.deref(ctx).kind(),
                                    mir::RecordKind::Iterable(
                                        mir::iteration::IterableRecord::Collection(_)
                                    )
                                )
                            })
                            .ok_or_else(|| {
                                Diagnostic::unsupported("unsupported native allocation")
                            })?;
                        let entries = record.deref(ctx).fields().to_diag(ctx)?[0].1;
                        let empty = super::access::allocate(code, ctx, entries)?;
                        let zero = code.literal(ctx, 0.0);
                        let v = value::put(
                            code.block,
                            mir::AllocOp::new(ctx, record, vec![empty, zero, zero, zero]),
                            ctx,
                        );
                        code.adapt(ctx, v, t)?
                    }
                    Allocation::Witness(kind) => {
                        return Err(Diagnostic::unsupported(format!("cannot allocate {kind:?}")));
                    }
                };
                regs.store(r, v);
            }
            Effect::Access(m) => {
                super::access::execute(&mut flow, code, ctx, dispatch.types, plan, &mut regs, m)?
            }
        }
    }
    flow.close()
}
