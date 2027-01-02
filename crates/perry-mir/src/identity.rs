//! Source identities and the calling convention before zero-sized values are erased.
use crate::{
    AllocOp, CallOp, RecordType, ReturnOp,
    attrs::{attribute, set_attribute},
};
use pliron::{
    attribute::Attribute,
    basic_block::BasicBlock,
    builtin::{
        attributes::TypeAttr, op_interfaces::OneResultInterface,
        type_interfaces::FunctionTypeInterface, types::FunctionType,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    derive::{pliron_attr, pliron_type},
    identifier::Identifier,
    irbuild::IRStatus,
    op::Op,
    operation::Operation,
    pass::{AnalysisManager, PassResult},
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
};
use pliron_control::op_schema;

#[pliron_attr(name = "perry.instance", format, verifier = "succ")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Instance {
    pub function: u32,
    pub specialization: u32,
}

#[pliron_attr(name = "perry.local", format, verifier = "succ")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Local(pub u32);

#[pliron::derive::format]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Argument {
    Environment,
    Parameter(u32),
}

#[pliron_attr(
    name = "perry.parameters",
    format = "`[` vec($0, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Parameters(pub Vec<Argument>);

pliron::dict_key!(INSTANCE, "perry_instance");
pliron::dict_key!(LOCAL, "perry_local");
pliron::dict_key!(PARAMETERS, "perry_parameters");

pub trait SourceAttribute: Attribute + Clone {
    fn key() -> &'static Identifier;

    fn attach(self, ctx: &Context, op: &impl Op) {
        set_attribute(ctx, op.get_operation(), Self::key(), self);
    }

    fn of(ctx: &Context, op: &impl Op) -> Option<Self> {
        attribute(ctx, op.get_operation(), Self::key())
    }
}

impl SourceAttribute for Instance {
    fn key() -> &'static Identifier {
        &INSTANCE
    }
}

impl SourceAttribute for Local {
    fn key() -> &'static Identifier {
        &LOCAL
    }
}

impl SourceAttribute for Parameters {
    fn key() -> &'static Identifier {
        &PARAMETERS
    }
}

/// A singleton type. All values of this type denote the same capture-free function.
#[pliron_type(
    name = "perry.func_ref",
    generate_get = true,
    format = "`<` $function `>`",
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct FuncRefType {
    function: u32,
}

impl FuncRefType {
    pub fn function(&self) -> u32 {
        self.function
    }
}

op_schema! {
    /// The unique inhabitant of a function reference type.
    pub FuncRefOp() -> fallible;
    name = "perry.func_ref";
    format = "` : ` type($0)";
    constructors {
        pub new(function: u32) -> infallible
            => explicit(FuncRefType::get(ctx, function).into());
    }
    prepare(this) { let ty = this.get_result(ctx).get_type(ctx); }
    result(ctx, ty: TypeHandle): TypeHandle = Ok(TypedHandle::<FuncRefType>::from_handle(ty, ctx)?.into());
}

fn reference(ctx: &Context, ty: TypeHandle) -> bool {
    ty.deref(ctx).is::<FuncRefType>()
}

/// Reference arguments and environment fields follow the run-time operands.
pub(crate) fn erase(
    root: Ptr<Operation>,
    ctx: &mut Context,
    _: &mut AnalysisManager,
) -> Result<PassResult> {
    let mut result = PassResult::default();
    let functions = crate::functions(root, ctx);
    // A closure type can be reachable through a parameter or a variant even
    // when the module has no allocation of that particular environment.
    let roots = functions.iter().flat_map(|f| {
        crate::function_values(ctx, f)
            .into_iter()
            .map(|value| value.get_type(ctx))
            .chain(f.get_type(ctx).deref(ctx).res_types())
    });
    for ty in crate::nested_types(ctx, roots) {
        if let Some(record) = crate::typed::<RecordType>(ctx, ty)
            && RecordType::erase_references(ctx, record)?
        {
            result.ir_changed = IRStatus::Changed;
        }
    }
    for f in functions {
        // Remove uses before deleting any definition, independently of block order.
        let mut definitions = Vec::new();
        for op in crate::operations(ctx, &f) {
            if Operation::is_op::<FuncRefOp>(op, ctx) {
                definitions.push(op);
                continue;
            }
            if !crate::is_any::<(CallOp, ReturnOp, AllocOp)>(ctx, op) {
                continue;
            }
            let width = op.deref(ctx).get_num_operands();
            let mut keep = width;
            while keep != 0 && reference(ctx, op.deref(ctx).get_operand(keep - 1).get_type(ctx)) {
                keep -= 1;
                Operation::remove_operand(op, ctx, keep);
            }
            if keep != width {
                if let Some(alloc) = Operation::get_op::<AllocOp>(op, ctx) {
                    let mut order = alloc
                        .get_attr_perry_field_order(ctx)
                        .map(|a| (*a).clone())
                        .ok_or_else(|| {
                            crate::diagnostics::internal("missing closure field order")
                        })?;
                    order.0.retain(|&slot| (slot as usize) < keep);
                    alloc.set_attr_perry_field_order(ctx, order);
                }
                result.ir_changed = IRStatus::Changed;
            }
            if op
                .deref(ctx)
                .results()
                .any(|v| reference(ctx, v.get_type(ctx)))
            {
                definitions.push(op);
            }
        }
        for op in definitions {
            if op.deref(ctx).has_use() {
                return Err(crate::diagnostics::internal(
                    "function reference has a runtime use",
                ));
            }
            if Operation::is_op::<FuncRefOp>(op, ctx) {
                Operation::erase(op, ctx);
            } else {
                Operation::remove_result(op, ctx, 0);
            }
            result.ir_changed = IRStatus::Changed;
        }
        let ty = f.get_type(ctx).deref(ctx);
        let (mut args, mut results) = (ty.arg_types(), ty.res_types());
        drop(ty);
        let before = (args.len(), results.len());
        while args.last().is_some_and(|&ty| reference(ctx, ty)) {
            BasicBlock::pop_argument(f.get_entry_block(ctx), ctx);
            args.pop();
        }
        results.retain(|&ty| !reference(ctx, ty));
        if before != (args.len(), results.len()) {
            let ty = FunctionType::get(ctx, args, results);
            f.set_attr_builtin_func_type(ctx, TypeAttr::new(ty.into()));
            f.get_operation()
                .deref_mut(ctx)
                .attributes
                .0
                .remove(&PARAMETERS);
            result.ir_changed = IRStatus::Changed;
        }
    }
    Ok(result)
}
