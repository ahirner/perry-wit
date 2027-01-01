//! Compiler-generated synthetic calls recognized during HIR lowering.
use crate::names::has_source_offset;
use crate::services::Runtime;
use perry_hir::{ir::Expr, types::LocalId};

pub fn parses_json(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::JsonParse(_) | Expr::JsonParseTyped { .. } | Expr::JsonParseWithReviver(..)
    )
}

pub fn stringify_options(expr: &Expr) -> [Option<&Expr>; 2] {
    match expr {
        Expr::JsonStringifyFull(_, replacer, space) => [replacer, space]
            .map(|arg| (!matches!(**arg, Expr::Null | Expr::Undefined)).then_some(arg.as_ref())),
        _ => [None, None],
    }
}

/// The operand of `util.types.isUint8Array(value)`.
pub fn is_uint8_array(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::NativeMethodCall {
            module,
            object: None,
            method,
            args,
            ..
        } if module == "util/types" && method == "isUint8Array" => match args.as_slice() {
            [value] => Some(value),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn web_constructor(class: &str, args: &[Expr]) -> Option<&'static str> {
    Some(match class {
        "Headers" => "headersNew",
        "Request" => "requestNew",
        "Response" => "responseNew",
        "ReadableStream" if args.is_empty() => "readableNew",
        _ => return None,
    })
}

/// The fields that `function` reads from its last argument.
pub fn web_init_fields(function: &str) -> Option<&'static [&'static str]> {
    Some(match function {
        "requestNew" => &["method", "headers", "body"],
        "responseNew" | "responseStatic" => &["status", "statusText", "headers"],
        _ => return None,
    })
}

pub(crate) fn is_response_json(expr: &Expr) -> bool {
    matches!(expr, Expr::NativeMethodCall {
        module, class_name: Some(class), object: None, method, ..
    } if module == "fetch" && class == "Response" && method == "static_json")
}

pub fn is_source_extern(name: &str, offset: u32) -> bool {
    has_source_offset(offset) && !name.starts_with("js_") && !name.starts_with("__")
}

pub fn global_receiver(expr: &Expr) -> bool {
    matches!(expr, Expr::GlobalGet(0) | Expr::GlobalThisExpr)
        || global_name(expr) == Some("globalThis")
}

/// The name of a global binding that `expr` reads: a named property of the global object, which
/// HIR reads from `GlobalGet(0)` for a bare name and from `globalThis` otherwise.
pub fn global_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::PropertyGet {
            object, property, ..
        } if global_receiver(object) => Some(property),
        _ => None,
    }
}

/// A realm lookup that HIR leaves to the guest. A bare binding throws on absence,
/// while the lookup HIR emits for `typeof` returns undefined.
pub struct GlobalLookup<'a> {
    pub name: &'a str,
    pub required: bool,
}

impl<'a> GlobalLookup<'a> {
    pub fn of(expr: &'a Expr) -> Option<Self> {
        match expr {
            Expr::PropertyGet {
                object, property, ..
            } if matches!(object.as_ref(), Expr::GlobalGet(0))
                && property != "globalThis"
                && perry_mir::BuiltinHome::namespace(property).is_none() =>
            {
                Some(Self {
                    name: property,
                    required: true,
                })
            }
            Expr::Call { callee, args, .. }
                if matches!(callee.as_ref(), Expr::ExternFuncRef { name, .. } if name == "js_global_get_optional")
                    && let [Expr::String(name)] = args.as_slice() =>
            {
                Some(Self {
                    name,
                    required: false,
                })
            }
            _ => None,
        }
    }
}

/// The class that `instanceof` tests: a global binding by its name, or HIR's name of the class
/// and the expression that holds its value.
pub fn instance_class<'h>(ty: &'h str, binding: Option<&'h Expr>) -> (&'h str, Option<&'h Expr>) {
    match binding.map(|binding| (binding, global_name(binding))) {
        Some((_, Some(name))) => (name, None),
        Some((binding, None)) => (ty, Some(binding)),
        None => (ty, None),
    }
}

pub fn is_array_insertion(method: &str) -> bool {
    matches!(method, "push" | "push_single" | "unshift")
}

pub fn class_receiver(object: &Expr) -> Option<&str> {
    match object {
        Expr::ClassRef(name) | Expr::ExternFuncRef { name, .. } => Some(name),
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub enum MemberKey<'h> {
    Named(&'h str, u32),
    Computed(&'h Expr, u32),
}

impl<'h> MemberKey<'h> {
    pub fn computed(expr: &'h Expr, offset: u32) -> Self {
        match expr {
            Expr::String(name) if perry_mir::array_index(name.as_bytes()).is_none() => {
                Self::Named(name, offset)
            }
            _ => Self::Computed(expr, offset),
        }
    }

    pub fn offset(self) -> u32 {
        match self {
            Self::Named(_, offset) | Self::Computed(_, offset) => offset,
        }
    }
    pub fn expression(self) -> Option<&'h Expr> {
        match self {
            Self::Computed(index, _) => Some(index),
            Self::Named(..) => None,
        }
    }

    pub fn name(self) -> Option<&'h str> {
        match self {
            Self::Named(name, _) => Some(name),
            Self::Computed(..) => None,
        }
    }
}

pub fn member(callee: &Expr) -> Option<(&Expr, MemberKey<'_>)> {
    match callee {
        Expr::TextDecoderEncoding(value) => Some((value, MemberKey::Named("encoding", 0))),
        Expr::UrlGetSearchParams(value) => Some((value, MemberKey::Named("searchParams", 0))),
        Expr::TextDecoderFatal(value) => Some((value, MemberKey::Named("fatal", 0))),
        Expr::TextDecoderIgnoreBom(value) => Some((value, MemberKey::Named("ignoreBOM", 0))),
        Expr::PropertyGet {
            object,
            property,
            byte_offset,
            ..
        } => Some((object, MemberKey::Named(property, *byte_offset))),
        Expr::IndexGet {
            object,
            index,
            byte_offset,
            ..
        } => Some((object, MemberKey::computed(index, *byte_offset))),
        Expr::Uint8ArrayGet {
            array,
            index,
            element_offset,
        } => Some((array, MemberKey::computed(index, *element_offset))),
        _ => None,
    }
}

pub fn declared_source(mut read: &Expr) -> Option<&Expr> {
    loop {
        read = match read {
            Expr::LocalGet(_) | Expr::FuncRef(_) => return Some(read),
            Expr::Call { callee, .. } => callee,
            _ => member(read).map(|(object, _)| object)?,
        };
    }
}

#[derive(Clone, Copy)]
pub enum Access<'h> {
    Read,
    Assign(&'h Expr),
    Update {
        op: &'h perry_hir::ir::BinaryOp,
        prefix: bool,
        strict: bool,
    },
    Delete,
}

#[derive(Clone, Copy)]
pub struct Reference<'h> {
    pub object: &'h Expr,
    pub key: MemberKey<'h>,
    pub access: Access<'h>,
}

impl<'h> Reference<'h> {
    pub fn of(expr: &'h Expr) -> Option<Self> {
        use Access::*;
        use MemberKey::*;
        let (object, key, access): (&Expr, _, _) = match expr {
            Expr::UrlSetPathname { url, value } => (url, Named("pathname", 0), Assign(value)),
            Expr::PropertySet {
                object,
                property,
                value,
                byte_offset,
                ..
            } => (object, Named(property, *byte_offset), Assign(value)),
            Expr::IndexSet {
                object,
                index,
                value,
                byte_offset,
                ..
            } => (
                object,
                MemberKey::computed(index, *byte_offset),
                Assign(value),
            ),
            Expr::PutValueSet {
                target,
                key,
                value,
                byte_offset,
                ..
            } => (
                target,
                MemberKey::computed(key, *byte_offset),
                Assign(value),
            ),
            Expr::Uint8ArraySet {
                array,
                index,
                value,
                element_offset,
            } => (
                array,
                MemberKey::computed(index, *element_offset),
                Assign(value),
            ),
            Expr::PropertyUpdate {
                object,
                property,
                byte_offset,
                op,
                prefix,
                strict,
                ..
            } => (
                object,
                Named(property, *byte_offset),
                Update {
                    op,
                    prefix: *prefix,
                    strict: *strict,
                },
            ),
            Expr::IndexUpdate {
                object,
                index,
                byte_offset,
                op,
                prefix,
                strict,
                ..
            } => (
                object,
                MemberKey::computed(index, *byte_offset),
                Update {
                    op,
                    prefix: *prefix,
                    strict: *strict,
                },
            ),
            Expr::Delete(target) => {
                let (object, key) = member(target)?;
                (object, key, Delete)
            }
            _ => {
                let (object, key) = member(expr)?;
                (object, key, Read)
            }
        };
        Some(Self {
            object,
            key,
            access,
        })
    }

    pub fn writes(self) -> bool {
        !matches!(self.access, Access::Read)
    }

    pub fn operands(self) -> impl Iterator<Item = &'h Expr> {
        let rhs = match self.access {
            Access::Assign(value) => Some(value),
            _ => None,
        };
        std::iter::once(self.object)
            .chain(self.key.expression())
            .chain(rhs)
    }
}

pub fn clone_source(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::StructuredClone { value, options } if matches!(**options, Expr::Undefined) => {
            Some(value)
        }
        Expr::Call { callee, args, .. }
            if args.len() == 1
                && matches!(&**callee, Expr::ExternFuncRef { name, .. } if name == "structuredClone") =>
        {
            args.first()
        }
        _ => None,
    }
}

pub fn call_arguments(expr: &Expr) -> Option<&[Expr]> {
    match expr {
        Expr::New { args, .. } | Expr::Call { args, .. } | Expr::StaticMethodCall { args, .. } => {
            Some(args)
        }
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LiteralOp {
    Key,
    Data,
    Accessor,
    Spread,
    Prototype,
    InferName,
}

impl LiteralOp {
    pub(crate) fn of(name: &str) -> Option<Self> {
        Some(match name {
            "js_to_property_key" | "js_object_literal_to_property_key" => Self::Key,
            "js_object_literal_define" | "js_object_literal_set_computed" => Self::Data,
            "js_object_define_accessor" => Self::Accessor,
            "js_object_literal_spread" => Self::Spread,
            "js_object_literal_set_prototype" => Self::Prototype,
            "js_object_literal_infer_computed_function_name" => Self::InferName,
            _ => return None,
        })
    }
}

pub const THIS_BEFORE_SUPER: &str = "Must call super constructor in derived class before accessing 'this' or returning from derived constructor";

pub enum RuntimeCall<'a> {
    ToNumeric(&'a Expr),
    MapStorage(&'a Expr),
    Literal(LiteralOp, &'a [Expr]),
    Unresolved(&'a str, Runtime),
    Throw(perry_mir::ErrorKind, std::borrow::Cow<'a, str>),
    Iterator(&'a Expr, perry_mir::iteration::IteratorView),
    ExitCode(&'a [Expr]),
    /// A call of an intrinsic that the runtime module declares as an ambient function.
    Intrinsic(perry_mir::Intrinsic, &'a [Expr]),
    /// `instanceOf(value, "Class")` of the runtime module, which the solver folds.
    Is(&'a str),
    CaptureFree,
    /// Whether a value already uses the representation of the supplied type argument.
    RepresentedAs,
    NativeTypedArray,
    NativeArrayIterator,
    MatchingArrays,
    BufferViews,
    AppendArraySlot(&'a Expr, &'a Expr),
    CopyArraySlots(&'a Expr, &'a [Expr]),
    TextFields,
    AppendTextFields(&'a Expr, &'a Expr),
}

/// A constant field of the private collection storage used by the runtime module.
pub fn collection_slot(op: perry_mir::Intrinsic, args: &[Expr]) -> Option<usize> {
    if !matches!(
        op,
        perry_mir::Intrinsic::CollectionSlot | perry_mir::Intrinsic::SetCollectionSlot
    ) {
        return None;
    }
    let slot = literal_count(args.get(1)?)?;
    (slot < 4).then_some(slot as usize)
}

pub fn literal_index(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::String(name) => perry_mir::array_index(name.as_bytes()),
        _ => literal_count(expr).filter(|&n| n < u32::MAX),
    }
}

pub fn literal_count(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Number(n) => perry_mir::numeric_index(*n),
        Expr::Integer(n) => u32::try_from(*n).ok(),
        _ => None,
    }
}

pub fn checked_local(expr: &Expr) -> Option<(LocalId, &str, Option<&Expr>)> {
    let local = perry_hir::tdz_check::checked_binding(expr)?;
    let [_, Expr::String(name), value @ ..] = call_arguments(expr)? else {
        return None;
    };
    Some((
        local,
        crate::names::strip_module_prefix(name),
        value.first(),
    ))
}

pub fn runtime_call<'a>(callee: &'a Expr, args: &'a [Expr]) -> Option<RuntimeCall<'a>> {
    use RuntimeCall::Throw;
    use perry_hir::tdz_check::TDZ_THROW;
    use perry_mir::ErrorKind::{ReferenceError, SyntaxError, TypeError};
    let Expr::ExternFuncRef { name, .. } = callee else {
        return None;
    };
    let member = crate::names::runtime_member(name);
    if let (TDZ_THROW, [Expr::String(name)]) = (member.unwrap_or(name), args) {
        return Some(Throw(ReferenceError, tdz_message(name).into()));
    }
    if let Some(member) = member {
        return Some(match (member, args) {
            ("mapWithStorage", [rows]) => RuntimeCall::MapStorage(rows),
            ("makeIterator", [source, Expr::String(view)]) => {
                RuntimeCall::Iterator(source, perry_mir::iteration::IteratorView::from_name(view)?)
            }
            ("appendArraySlot", [array, value]) => RuntimeCall::AppendArraySlot(array, value),
            ("nativeTypedArray", [_]) => RuntimeCall::NativeTypedArray,
            ("nativeArrayIterator", [_]) => RuntimeCall::NativeArrayIterator,
            ("matchingArrayLayouts", [_, ..]) => RuntimeCall::MatchingArrays,
            ("bufferViews", []) => RuntimeCall::BufferViews,
            ("copyArraySlots", [first, rest @ ..]) => RuntimeCall::CopyArraySlots(first, rest),
            ("captureFree", [_]) => RuntimeCall::CaptureFree,
            ("textFields", [_]) => RuntimeCall::TextFields,
            ("appendTextFields", [headers, source]) => {
                RuntimeCall::AppendTextFields(headers, source)
            }
            ("representedAs", [_]) => RuntimeCall::RepresentedAs,
            ("instanceOf", [_, Expr::String(class)]) => RuntimeCall::Is(class),
            _ => RuntimeCall::Intrinsic(perry_mir::Intrinsic::named(member)?, args),
        });
    }
    if let Some(op) = LiteralOp::of(name) {
        return Some(RuntimeCall::Literal(op, args));
    }
    Some(match (name.as_str(), args) {
        ("js_to_numeric", [value]) => RuntimeCall::ToNumeric(value),
        ("js_global_get_or_throw_unresolved", [Expr::String(name)]) => {
            RuntimeCall::Unresolved(name, Runtime::GlobalBinding)
        }
        ("js_global_assign_existing_or_throw", [Expr::String(name), _]) => {
            RuntimeCall::Unresolved(name, Runtime::AssignGlobal)
        }
        ("js_global_update", [Expr::String(name), _, _]) => {
            RuntimeCall::Unresolved(name, Runtime::UpdateGlobal)
        }
        // HIR folds both references of an unbound x = x into this call.
        ("js_throw_reference_error_unresolvable_assignment", [Expr::String(name)]) => {
            RuntimeCall::Unresolved(name, Runtime::ReassignGlobal)
        }
        ("js_throw_reference_error_this_before_super", []) => {
            Throw(ReferenceError, THIS_BEFORE_SUPER.into())
        }
        (
            "js_throw_reference_error_unresolved_get"
            | "js_throw_reference_error_unresolved_assignment",
            [],
        ) => Throw(
            ReferenceError,
            "Cannot access uninitialized binding before initialization".into(),
        ),
        ("js_throw_reference_error_super_delete", []) => {
            Throw(ReferenceError, "Unsupported reference to 'super'".into())
        }
        ("js_throw_eval_syntax_error", [Expr::String(message)]) => {
            Throw(SyntaxError, message.as_str().into())
        }
        ("js_throw_strict_eval_arguments_syntax_error", []) => Throw(
            SyntaxError,
            "Unexpected eval or arguments in strict mode".into(),
        ),
        ("js_throw_type_error_const_assignment", [Expr::String(_)]) => {
            Throw(TypeError, "Assignment to constant variable.".into())
        }
        ("js_throw_restricted_function_property_assignment", []) => {
            Throw(TypeError, "Restricted function property assignment".into())
        }
        ("js_throw_symbol_constructor_type_error", []) => {
            Throw(TypeError, "Symbol is not a constructor".into())
        }
        ("js_throw_bigint_constructor_type_error", []) => {
            Throw(TypeError, "BigInt is not a constructor".into())
        }
        ("js_throw_json_constructor_type_error", []) => {
            Throw(TypeError, "JSON is not a constructor".into())
        }
        ("js_throw_math_constructor_type_error", []) => {
            Throw(TypeError, "Math is not a constructor".into())
        }
        ("js_throw_not_a_constructor", []) => Throw(TypeError, "value is not a constructor".into()),
        ("js_process_exit_code_set", args) => RuntimeCall::ExitCode(args),
        _ => return None,
    })
}

#[derive(Clone, Copy)]
pub enum Arguments<'s> {
    Plain(&'s [Expr]),
    Pair(&'s Expr, &'s Expr),
    Triple(&'s Expr, &'s Expr, &'s Expr),
    Spread(&'s [perry_hir::CallArg]),
    OneSpread(&'s Expr),
    /// Read by index. Boxed calls receive the result of CreateListFromArrayLike.
    Packed(&'s Expr),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ArgumentMode {
    Single,
    Spread,
    Indexed,
}

impl<'s> Arguments<'s> {
    pub fn inputs(self) -> impl Iterator<Item = (&'s Expr, ArgumentMode)> {
        let expanded = match self {
            Self::Packed(_) => ArgumentMode::Indexed,
            _ => ArgumentMode::Spread,
        };
        Self::expand(self).map(move |(arg, spread)| {
            (
                arg,
                if spread {
                    expanded
                } else {
                    ArgumentMode::Single
                },
            )
        })
    }

    pub(crate) fn list(args: &'s Expr) -> Self {
        match args {
            Expr::Array(items, _) => Self::Plain(items),
            _ => Self::Packed(args),
        }
    }

    /// A literal spread contributes individual arguments, including on an abrupt path.
    pub fn expand(
        args: impl IntoIterator<Item = (&'s Expr, bool)>,
    ) -> impl Iterator<Item = (&'s Expr, bool)> {
        args.into_iter()
            .flat_map(|(expr, spread)| match (expr, spread) {
                (Expr::Array(items, _), true) => Self::Plain(items),
                (_, true) => Self::OneSpread(expr),
                (_, false) => Self::Plain(std::slice::from_ref(expr)),
            })
    }

    pub fn plain(self) -> Option<&'s [Expr]> {
        match self {
            Self::Plain(args) => Some(args),
            _ => None,
        }
    }
}

impl<'s> Iterator for Arguments<'s> {
    type Item = (&'s Expr, bool);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Plain(args) => Some((args.split_off_first()?, false)),
            Self::Spread(args) => Some(match args.split_off_first()? {
                perry_hir::CallArg::Expr(expr) => (expr, false),
                perry_hir::CallArg::Spread(expr) => (expr, true),
            }),
            Self::Triple(first, second, third) => {
                let item = *first;
                *self = Self::Pair(second, third);
                Some((item, false))
            }
            Self::Pair(first, second) => {
                let item = *first;
                *self = Self::Plain(std::slice::from_ref(*second));
                Some((item, false))
            }
            Self::OneSpread(expr) | Self::Packed(expr) => {
                let arg = (*expr, true);
                *self = Self::Plain(&[]);
                Some(arg)
            }
        }
    }
}

pub fn tdz_message(name: &str) -> String {
    format!("Cannot access '{name}' before initialization")
}
