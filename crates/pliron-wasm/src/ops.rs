//! Value-level ops of the `wasm` dialect: numerics, memory, calls and imports.
use crate::{
    attrs::{Effect, MemKind, NumOpcode},
    types::{I32_BITS, integer_attr, pliron_type, val_type},
};
use pliron::{
    builtin::{
        attributes::{IdentifierAttr, IntegerAttr, StringAttr, TypeAttr, VecAttr},
        op_interfaces::{NOpdsInterface, NRegionsInterface, NResultsInterface, SymbolOpInterface},
        ops::FuncOp,
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    derive::{op_interface_impl, pliron_op},
    identifier::Identifier,
    op::Op,
    operation::Operation,
    opts::dce::SideEffects,
    result::Result,
    r#type::{TypeHandle, Typed, TypedHandle},
    utils::apint::APInt,
    value::Value,
    verify_err,
};
use pliron_control::{
    op_schema,
    schema::{OutputContract, ResultType, Signature},
};
use wasm_encoder::ValType;

#[derive(Clone, Copy)]
struct Val(ValType);

impl ResultType for Val {
    fn get(self, ctx: &Context) -> TypeHandle {
        pliron_type(ctx, self.0)
    }

    fn matches(self, ctx: &Context, ty: TypeHandle) -> bool {
        val_type(ctx, ty) == Some(self.0)
    }
}

fn holds(ctx: &Context, value: Value, ty: ValType) -> bool {
    Val(ty).matches(ctx, value.get_type(ctx))
}

op_schema! {
    /// A numeric instruction (`i32.add`, `f64.lt`, `i64.extend_i32_u`, …) on SSA operands.
    pub NumOp(.._operands) -> infallible;
    name = "wasm.num";
    format = "attr($wasm_num, $NumOpcode) ` ` operands(CharSpace(`,`)) ` : ` type($0)";
    constructors {
        pub new(opcode: NumOpcode, operands: Vec<Value>) operands(operands)
            => explicit(Val(opcode.signature().1).get(ctx));
    }
    attribute(opcode: NumOpcode, wasm_num: NumOpcode, get_attr_wasm_num, set_attr_wasm_num) = opcode;
    prepare(_this) { let opcode = *opcode; }
    result(ctx, opcode: NumOpcode): impl OutputContract = {
        let (inputs, output) = opcode.signature();
        Signature { inputs: inputs.iter().map(|&ty| Val(ty)), outputs: [Val(output)] }
    };
    error = format!("{opcode:?} operand or result types do not match its signature");
}

#[op_interface_impl]
impl SideEffects for NumOp {
    fn has_self_side_effects(&self, ctx: &Context) -> bool {
        self.opcode(ctx).effect() == Effect::Traps
    }
}

op_schema! {
    /// `select`: the first value if the `i32` condition is non-zero, else the second.
    pub SelectOp(then, otherwise, condition) -> infallible;
    name = "wasm.select";
    format = "$2 ` ? ` $0 ` : ` $1 ` : ` type($0)";
    constructors { pub new(condition: Value, then: Value, otherwise: Value) => infer(then); }
    result(ctx, then: Value): TypeHandle = then.get_type(ctx);
    check otherwise.get_type(ctx) == then.get_type(ctx) && val_type(ctx, then.get_type(ctx)).is_some()
        => "needs two values of one Wasm type";
    check holds(ctx, condition, ValType::I32) => "condition must be a signless i32";
}

#[op_interface_impl]
impl SideEffects for SelectOp {
    fn has_self_side_effects(&self, _: &Context) -> bool {
        false
    }
}

op_schema! {
    /// A linear-memory load from `address + offset` in memory 0, naturally aligned.
    pub LoadOp(address) -> infallible;
    name = "wasm.load";
    format = "attr($wasm_load_kind, $MemKind) ` ` $0 ` + ` attr($wasm_load_offset, $IntegerAttr) ` : ` type($0)";
    constructors { pub new(kind: MemKind, address: Value, offset: u32) => infer(kind); }
    attribute(kind: MemKind, wasm_load_kind: MemKind, get_attr_wasm_load_kind, set_attr_wasm_load_kind) = kind;
    attribute(offset: APInt, wasm_load_offset: IntegerAttr, get_attr_wasm_load_offset, set_attr_wasm_load_offset) = integer_attr(ctx, I32_BITS, offset.into());
    prepare(_this) { let kind = *kind; }
    result(ctx, kind: MemKind): Val = Val(kind.value());
    check holds(ctx, address, ValType::I32) => "address must be a signless i32";
}

op_schema! {
    /// A linear-memory store of `value` at `address + offset` in memory 0, naturally aligned.
    pub StoreOp(address, value) -> infallible;
    name = "wasm.store";
    format = "attr($wasm_store_kind, $MemKind) ` ` $0 ` + ` attr($wasm_store_offset, $IntegerAttr) ` = ` $1";
    constructors { pub new(kind: MemKind, address: Value, offset: u32, value: Value) => empty(); }
    attribute(kind: MemKind, wasm_store_kind: MemKind, get_attr_wasm_store_kind, set_attr_wasm_store_kind) = kind;
    attribute(offset: APInt, wasm_store_offset: IntegerAttr, get_attr_wasm_store_offset, set_attr_wasm_store_offset) = integer_attr(ctx, I32_BITS, offset.into());
    result(ctx): () = ();
    check holds(ctx, address, ValType::I32) => "address must be a signless i32";
    check holds(ctx, value, kind.value()) => "value type differs from the stored type";
}

/// A function imported from the host as `module`.`name` and callable with [CallOp].
#[pliron_op(
    name = "wasm.import_func",
    format = "`@` attr($builtin_sym_name, $IdentifierAttr) `: ` attr($wasm_import_type, $TypeAttr) ` from ` attr($wasm_import_module, $StringAttr) ` ` attr($wasm_import_name, $StringAttr)",
    interfaces = [SymbolOpInterface, NOpdsInterface<0>, NResultsInterface<0>, NRegionsInterface<0>],
    attributes = (wasm_import_type: TypeAttr, wasm_import_module: StringAttr, wasm_import_name: StringAttr)
)]
pub struct ImportFuncOp;

impl ImportFuncOp {
    pub fn new(
        ctx: &mut Context,
        symbol: Identifier,
        ty: TypedHandle<FunctionType>,
        module: &str,
        name: &str,
    ) -> Self {
        let op = Operation::new_op::<Self>(ctx, vec![], vec![], vec![], 0);
        op.set_symbol_name(ctx, symbol);
        op.set_attr_wasm_import_type(ctx, TypeAttr::new(ty.into()));
        op.set_attr_wasm_import_module(ctx, module.into());
        op.set_attr_wasm_import_name(ctx, name.into());
        op
    }
}

impl ImportFuncOp {
    pub(crate) fn signature(&self, ctx: &Context) -> Option<TypedHandle<FunctionType>> {
        TypedHandle::from_handle(self.get_attr_wasm_import_type(ctx)?.get_type(ctx), ctx).ok()
    }
}

impl Verify for ImportFuncOp {
    fn verify(&self, ctx: &Context) -> Result<()> {
        if self.signature(ctx).is_none() {
            verify_err!(self.loc(ctx), "wasm.import_func needs a function type")?
        }
        Ok(())
    }
}

/// The signature of callable `symbol` (a `builtin.func` or an [ImportFuncOp]).
fn callee_type(ctx: &Context, symbol: Ptr<Operation>) -> Option<TypedHandle<FunctionType>> {
    match Operation::get_op::<FuncOp>(symbol, ctx) {
        Some(function) => Some(function.get_type(ctx)),
        None => Operation::get_op::<ImportFuncOp>(symbol, ctx)?.signature(ctx),
    }
}

op_schema! {
    /// A direct call of a function or import of the enclosing module.
    pub CallOp(.._args) -> infallible;
    name = "wasm.call";
    format = "attr($wasm_callee, $IdentifierAttr) ` (` operands(CharSpace(`,`)) `) : ` types(CharSpace(`,`))";
    constructors {
        pub new(callee: Identifier, args: Vec<Value>, results: Vec<TypeHandle>) operands(args) => results(results);
    }
    attribute(callee: Identifier, wasm_callee: IdentifierAttr, get_attr_wasm_callee, set_attr_wasm_callee) = IdentifierAttr::new(callee);
    prepare(this, tables => get_attr_wasm_callee) {
        let callee = callee.as_ref();
        let Some(ty) = tables
            .lookup_symbol_in_nearest_table(ctx, this.get_operation(), callee)
            .and_then(|op| callee_type(ctx, op.get_operation()))
        else {
            return verify_err!(this.loc(ctx), "callee {callee} is neither a function nor an import of the enclosing module");
        };
    }
    result(ctx, ty: TypedHandle<FunctionType>): impl OutputContract = {
        let ty = ty.deref(ctx);
        Signature { inputs: ty.arg_types(), outputs: ty.res_types() }
    };
    error = format!("to {callee} does not match the callee's signature");
}

pliron::dict_key!(EXPORT_KEY, "wasm_export");

/// Add an export of `function` under `name`. Several exports may share one implementation.
pub fn set_export(ctx: &mut Context, function: &FuncOp, name: &str) {
    let mut op = function.get_operation().deref_mut(ctx);
    if let Some(names) = op.attributes.get_mut::<VecAttr>(&EXPORT_KEY) {
        if !names.0.iter().any(|attr| {
            attr.downcast_ref::<StringAttr>()
                .is_some_and(|existing| AsRef::<str>::as_ref(existing) == name)
        }) {
            names.0.push(Box::new(StringAttr::new(name.to_owned())));
        }
    } else {
        op.attributes.set(
            EXPORT_KEY.clone(),
            VecAttr::new(vec![Box::new(StringAttr::new(name.to_owned()))]),
        );
    }
}

/// The export names of `function` in declaration order.
pub(crate) fn export_names(ctx: &Context, function: &FuncOp) -> Vec<String> {
    function
        .get_operation()
        .deref(ctx)
        .attributes
        .get::<VecAttr>(&EXPORT_KEY)
        .map(|names| {
            names
                .0
                .iter()
                .map(|name| {
                    name.downcast_ref::<StringAttr>()
                        .expect("export name")
                        .clone()
                        .into()
                })
                .collect()
        })
        .unwrap_or_default()
}
