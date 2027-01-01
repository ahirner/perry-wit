//! Value-level ops of the `wasm` dialect: numerics, memory, calls and imports.
use crate::{
    attrs::{Effect, MemKind, NumOpcode},
    types::{I32_BITS, ValType, integer_attr, is_i32, val_type},
};
use pliron::{
    builtin::{
        attributes::{IdentifierAttr, IntegerAttr, StringAttr, TypeAttr},
        op_interfaces::{NOpdsInterface, NRegionsInterface, NResultsInterface, SymbolOpInterface},
        ops::FuncOp,
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    derive::{op_interface_impl, pliron_attr, pliron_op},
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

op_schema! {
    /// A numeric instruction (`i32.add`, `f64.lt`, `i64.extend_i32_u`, …) on SSA operands.
    pub NumOp(.._operands) -> infallible;
    name = "wasm.num";
    format = "attr($wasm_num, $NumOpcode) ` ` operands(CharSpace(`,`)) ` : ` type($0)";
    constructors {
        pub new(opcode: NumOpcode, operands: Vec<Value>) operands(operands)
            => explicit(opcode.signature().1.get(ctx));
    }
    attribute(opcode: NumOpcode, wasm_num: NumOpcode, get_attr_wasm_num, set_attr_wasm_num) = opcode;
    prepare(_this) { let opcode = *opcode; }
    result(ctx, opcode: NumOpcode): impl OutputContract = {
        let (inputs, output) = opcode.signature();
        Signature { inputs: inputs.iter().copied(), outputs: [output] }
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
    check is_i32(ctx, condition) => "condition must be a signless i32";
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
    result(ctx, kind: MemKind): ValType = kind.value();
    check is_i32(ctx, address) => "address must be a signless i32";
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
    check is_i32(ctx, address) => "address must be a signless i32";
    check val_type(ctx, value.get_type(ctx)) == Some(kind.value()) => "value type differs from the stored type";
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

#[pliron_attr(
    name = "wasm.export_names",
    format = "`[` vec($0, CharSpace(`,`)) `]`",
    verifier = "succ"
)]
#[derive(PartialEq, Eq, Clone, Debug, Hash)]
struct ExportNames(Vec<StringAttr>);

/// Add an export of `function` under `name`. Several exports may share one implementation.
pub fn set_export(ctx: &mut Context, function: &FuncOp, name: &str) {
    let name = StringAttr::new(name.to_owned());
    let mut op = function.get_operation().deref_mut(ctx);
    match op.attributes.get_mut::<ExportNames>(&EXPORT_KEY) {
        Some(ExportNames(names)) if names.contains(&name) => {}
        Some(ExportNames(names)) => names.push(name),
        None => op
            .attributes
            .set(EXPORT_KEY.clone(), ExportNames(vec![name])),
    }
}

/// The export names of `function` in declaration order.
pub(crate) fn export_names(ctx: &Context, function: &FuncOp) -> Vec<StringAttr> {
    let op = function.get_operation().deref(ctx);
    op.attributes
        .get::<ExportNames>(&EXPORT_KEY)
        .map_or_else(Vec::new, |names| names.0.clone())
}
