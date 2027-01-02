//! Eager MIR construction for specialized TypeScript functions.
mod aggregates;
mod arguments;
mod array_methods;
mod bindings;
mod builder;
mod builtins;
mod callable;
mod calls;
mod carriers;
mod classes;
mod coerce;
mod collections;
mod control_flow;
mod cursor;
mod expressions;
mod foreign;
mod frame;
mod host;
mod inline;
pub(crate) mod json;
mod operators;
pub(super) mod program;
mod promises;
mod reference;
mod resources;
mod shapes;
mod signature;
mod spread;
mod statements;
mod timers;
mod value_unions;
mod variants;
mod wrappers;

use crate::engine::BodyOwner;
use crate::engine::boundary::{ArgumentsUse, TemplateKind};
use crate::engine::program::InstanceFunction as Function;
use crate::engine::statics::Adoption;
use crate::hir_compat;
use crate::source::Arguments;
use cursor::Cursor;
use wrappers::{Definition, Wrapper, Wrappers};

use perry_hir::{
    ir::{BinaryOp, CompareOp, Expr, LogicalOp, Stmt, UnaryOp, UpdateOp},
    types::{FuncId, LocalId},
};
use perry_mir::{
    Absence, Absent, AllocOp, ArrayGetOp, ArrayLenOp, ArrayNewOp, ArrayPushOp, ArraySetOp,
    ArrayTruncateOp, ArrayType, AsyncCallOp, AwaitOp, BigIntType, BinaryKind,
    BinaryOp as MirBinary, BrOp, BytesType, CallOp, CatchOp, CompareKind, CompareOp as MirCompare,
    ConcatOp, CondBrOp, ErrorKind, ErrorNewOp, ExceptionType, ExitOp, FieldGetOp, FieldPresentOp,
    FieldSetOp, IsAbsentOp, JsonStringifyOp, JsonType, LoadOp, NegateOp, NeverType, NotOp,
    NumericCastOp, OmittedOp, OptionalCastOp, PlironResultExt as _, PromiseCombinatorOp,
    PromisePendingOp, PromiseRejectedOp, PromiseResolvedOp, PromiseSettleOp, PromiseType, RaiseOp,
    RecordKind, RecordType, RethrowOp, ReturnOp, StoreOp, StringLenOp, StringType, TimerOp,
    ToNumberOp, ToStringOp, TruthyOp, UndefOp, UndefinedOp, UnwrapOp, ValueIntrinsic as Intrinsic,
    VoidIntrinsic, WrapOp, absence, admits_undefined, may_throw, optional_parts, optional_value,
    present_type, property_flags::ENUMERABLE, set_async,
};
use perry_wit_diagnostics::{
    Diagnostic, Result, bail_diag, bail_internal, bail_unsupported, codes, diag, ensure_diag,
    ensure_unsupported, internal, unsupported,
};
use pliron::printable::Printable as _;
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::IntegerAttr,
        op_interfaces::{OneResultInterface, SingleBlockRegionInterface},
        ops::{ConstantOp, FuncOp, ModuleOp},
        types::{FP64Type, FunctionType, IntegerType, Signedness},
    },
    context::{Context, Ptr},
    identifier::{Identifier, Legaliser},
    irbuild::{
        inserter::{IRInserter, Inserter},
        listener::DummyListener,
    },
    op::Op,
    operation::Operation,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
};
use shapes::{BindingType, CellLayout, Shapes, identifier};
use std::collections::{HashMap, HashSet};

use crate::shapes::Imported;
use bindings::LocalBinding;
use builder::EXIT_STATUS;
use carriers::{Kind, Side, is_integer64, kind};
use frame::{
    ComputedMember, Control, DynamicInput, Handler, Heritage, Jump, LiveCursor, RuntimeIterator,
    StaticField, This,
};
use perry_mir::void_type;
use signature::{Body, Definitions, Invocation, Signature};

/// `wasi:cli/run` runs top-level statements for commands and awaits initialization for exports.
pub const MAIN: &str = "perry_main";

/// Name the HIR variant that lowering does not support; a variant without fields prints whole.
fn unsupported_expression(expr: &Expr) -> Diagnostic {
    let text = format!("{expr:?}");
    let name = text
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next();
    unsupported!("unsupported HIR expression {}", name.unwrap_or(&text))
}

fn missing_type_annotation() -> Diagnostic {
    Diagnostic::new(
        codes::MISSING_TYPE_ANNOTATION,
        "the value type cannot be inferred",
    )
    .with_help("Add a concrete type annotation to this binding, parameter, or function return.")
}

struct FunctionBuilder<'s, 'm> {
    ctx: &'m mut Context,
    mir: Cursor,
    frame: frame::Frame<'s>,
    unbound: bindings::Scope,
    inline_functions: Vec<FuncId>,
    definitions: &'s Definitions<'s>,
    shapes: &'m mut Shapes<'s>,
    wrappers: &'m mut Wrappers<'s>,
    bindings: &'m mut bindings::Bindings<'s>,
    result: Option<BindingType>,
    is_async: bool,
    /// The built-in or guest arm currently selected by dynamic dispatch.
    runtime_arm: Option<crate::engine::types::InstanceId>,
    runtime_site: Option<crate::engine::types::ExprIdx>,
}

pub enum ExportTarget<'r> {
    Destructor(FuncOp, String),
    Function(
        FuncOp,
        Option<perry_contract::WorldFunction<'r>>,
        Vec<Option<perry_wit_diagnostics::SourceSpan>>,
        Option<String>,
    ),
    Command(FuncOp, perry_contract::WorldFunction<'r>),
}

/// The source function that a MIR function specializes.
pub struct Declaration {
    pub id: FuncId,
    /// What each MIR argument holds. Lowering omits unused parameters.
    pub arguments: Vec<Argument>,
    /// The parameters that MIR omits because each can only hold one capture-free function.
    pub functions: HashMap<usize, FuncId>,
    /// The function that MIR does not return for the same reason.
    pub result: Option<FuncId>,
}

#[derive(PartialEq, Eq)]
pub enum Argument {
    Environment,
    /// The source parameter at this position.
    Parameter(usize),
}

/// The source closure whose captured values an environment record holds.
pub struct Closure {
    pub id: FuncId,
    /// The captured variable in each field. A record without one has an unused field.
    pub captures: Vec<Option<LocalId>>,
    /// The captured variables without a field because each can only hold one capture-free function.
    pub functions: HashMap<LocalId, FuncId>,
}

pub struct LoweredProgram<'r> {
    pub module: ModuleOp,
    pub exports: Vec<ExportTarget<'r>>,
    /// MIR symbols are display names, so only this map tells which function a call reaches.
    pub declarations: HashMap<Identifier, Declaration>,
    /// Every closure has its own environment type.
    pub closures: HashMap<TypeHandle, Closure>,
    /// The module variables that MIR omits because each can only hold one capture-free function.
    pub functions: HashMap<LocalId, FuncId>,
}

#[cfg(test)]
mod tests;
