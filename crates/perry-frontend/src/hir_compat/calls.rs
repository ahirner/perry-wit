//! Compiler-generated synthetic calls recognized during HIR lowering.
use super::*;

/// The operand of `util.types.isUint8Array(value)`.
pub(crate) fn is_uint8_array(expr: &Expr) -> Option<&Expr> {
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

pub(crate) fn is_response_json(expr: &Expr) -> bool {
    matches!(expr, Expr::NativeMethodCall {
        module, class_name: Some(class), object: None, method, ..
    } if module == "fetch" && class == "Response" && method == "static_json")
}

pub(crate) fn is_source_extern(name: &str, offset: u32) -> bool {
    has_source_offset(offset) && !name.starts_with("js_") && !name.starts_with("__")
}

pub(crate) fn global_receiver(expr: &Expr) -> bool {
    matches!(expr, Expr::GlobalGet(0)) || global_name(expr) == Some("globalThis")
}

/// The name of a global binding that `expr` reads: a named property of the global object, which
/// HIR reads from `GlobalGet(0)` for a bare name and from `globalThis` otherwise.
pub(crate) fn global_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::PropertyGet {
            object, property, ..
        } if global_receiver(object) => Some(property),
        _ => None,
    }
}

/// The class that `instanceof` tests: a global binding by its name, or HIR's name of the class
/// and the expression that holds its value.
pub(crate) fn instance_class<'h>(
    ty: &'h str,
    binding: Option<&'h Expr>,
) -> (&'h str, Option<&'h Expr>) {
    match binding.map(|binding| (binding, global_name(binding))) {
        Some((_, Some(name))) => (name, None),
        Some((binding, None)) => (ty, Some(binding)),
        None => (ty, None),
    }
}

pub(crate) fn is_array_insertion(method: &str) -> bool {
    matches!(method, "push" | "push_single" | "unshift")
}

pub(crate) fn class_receiver(object: &Expr) -> Option<&str> {
    match object {
        Expr::ClassRef(name) | Expr::ExternFuncRef { name, .. } => Some(name),
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum MemberKey<'h> {
    Named(&'h str, u32),
    Computed(&'h Expr, u32),
}

impl<'h> MemberKey<'h> {
    pub(crate) fn offset(self) -> u32 {
        match self {
            Self::Named(_, offset) | Self::Computed(_, offset) => offset,
        }
    }
    pub(crate) fn name(self) -> Option<&'h str> {
        match self {
            Self::Named(name, _) => Some(name),
            Self::Computed(..) => None,
        }
    }
}

pub(crate) fn member(callee: &Expr) -> Option<(&Expr, MemberKey<'_>)> {
    match callee {
        Expr::TextDecoderEncoding(value) => Some((value, MemberKey::Named("encoding", 0))),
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
        } => Some((object, MemberKey::Computed(index, *byte_offset))),
        Expr::Uint8ArrayGet { array, index } => Some((array, MemberKey::Computed(index, 0))),
        _ => None,
    }
}

pub(crate) fn member_assignment(expr: &Expr) -> Option<(&Expr, MemberKey<'_>, &Expr)> {
    use MemberKey::{Computed, Named};
    match expr {
        Expr::PropertySet {
            object,
            property,
            value,
            byte_offset,
            ..
        } => Some((object, Named(property, *byte_offset), value)),
        Expr::IndexSet {
            object,
            index,
            value,
            byte_offset,
            ..
        } => Some((object, Computed(index, *byte_offset), value)),
        Expr::PutValueSet {
            target,
            key,
            value,
            byte_offset,
            ..
        } => {
            let key = match key.as_ref() {
                Expr::String(name) => Named(name, *byte_offset),
                expr => Computed(expr, *byte_offset),
            };
            Some((target, key, value))
        }
        _ => None,
    }
}

pub(crate) fn map_group_by(expr: &Expr) -> Result<Option<(&Expr, &Expr)>> {
    match expr {
        Expr::MapGroupBy { items, key_fn } => Ok(Some((items, key_fn))),
        Expr::Call { callee, args, .. }
            if let Some((class, MemberKey::Named(name, _))) = member(callee)
                && name == "groupBy"
                && let Some((global, MemberKey::Named("Map", _))) = member(class)
                && matches!(global, Expr::GlobalGet(_)) =>
        {
            let [items, key_fn] = args.as_slice() else {
                perry_wit_diagnostics::bail_diag!(
                    codes::TYPE_MISMATCH,
                    "Map.groupBy requires (items, callbackFn)"
                );
            };
            Ok(Some((items, key_fn)))
        }
        _ => Ok(None),
    }
}

pub(crate) fn call_arguments(expr: &Expr) -> Option<(&[Expr], u32)> {
    let args = match expr {
        Expr::New { args, .. } | Expr::Call { args, .. } | Expr::StaticMethodCall { args, .. } => {
            args
        }
        _ => return None,
    };
    Some((args, expr.byte_offset()?))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LiteralOp {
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

#[derive(Clone, Copy)]
pub(crate) enum Delegate<'a> {
    Step(&'a Expr, &'a Expr),
    Kind(&'a Expr),
    Return(&'a Expr),
    Throw(&'a Expr),
}

pub(crate) enum RuntimeCall<'a> {
    Delegate(&'a Expr, Delegate<'a>),
    Literal(LiteralOp, &'a [Expr]),
    Unresolved(&'a str),
    CheckInitialized {
        local: LocalId,
        value: Option<&'a Expr>,
    },
    Iterator(&'a Expr, crate::collections::IteratorMethod, bool),
    CollectionEpoch,
    CollectionCursor {
        collection: &'a Expr,
        index: &'a Expr,
    },
    ExitCode(&'a [Expr]),
    /// A call of an intrinsic that the runtime module declares as an ambient function.
    Intrinsic(perry_mir::Intrinsic, &'a [Expr]),
    /// `instanceOf(value, "Class")` of the runtime module, which the solver folds.
    Is(&'a str),
    CaptureFree,
    /// Whether a value already uses the representation of the supplied type argument.
    RepresentedAs,
    MatchingArrays,
    AppendArraySlot(&'a Expr, &'a Expr),
    CopyArraySlots(&'a Expr, &'a [Expr]),
}

/// A constant field of the private collection storage used by the runtime module.
pub(crate) fn collection_slot(op: perry_mir::Intrinsic, args: &[Expr]) -> Option<usize> {
    if !matches!(
        op,
        perry_mir::Intrinsic::CollectionSlot | perry_mir::Intrinsic::SetCollectionSlot
    ) {
        return None;
    }
    let slot = match args.get(1)? {
        Expr::Number(n) => *n,
        Expr::Integer(n) => *n as f64,
        _ => return None,
    };
    (slot == slot.trunc() && (0.0..4.0).contains(&slot)).then_some(slot as usize)
}

pub(crate) fn runtime_call<'a>(callee: &'a Expr, args: &'a [Expr]) -> Option<RuntimeCall<'a>> {
    use perry_hir::tdz_check::{TDZ_CHECK, TDZ_CHECK_THEN};
    let Expr::ExternFuncRef { name, .. } = callee else {
        return None;
    };
    if let (Some("makeIterator"), [source, Expr::String(method), Expr::Bool(array)]) =
        (crate::modules::runtime_native(name), args)
    {
        return Some(RuntimeCall::Iterator(
            source,
            crate::collections::IteratorMethod::named(method)?,
            *array,
        ));
    }
    if let [first, rest @ ..] = args {
        match crate::modules::runtime_native(name) {
            Some("appendArraySlot") if let [value] = rest => {
                return Some(RuntimeCall::AppendArraySlot(first, value));
            }
            Some("matchingArrayLayouts") => return Some(RuntimeCall::MatchingArrays),
            Some("copyArraySlots") => return Some(RuntimeCall::CopyArraySlots(first, rest)),
            _ => {}
        }
    }
    if let Some(op) = LiteralOp::of(name) {
        return Some(RuntimeCall::Literal(op, args));
    }
    if let Some(op) = crate::modules::runtime_intrinsic(name) {
        return Some(RuntimeCall::Intrinsic(op, args));
    }
    if crate::modules::runtime_native(name) == Some("captureFree") && args.len() == 1 {
        return Some(RuntimeCall::CaptureFree);
    }
    if crate::modules::runtime_native(name) == Some("representedAs") && args.len() == 1 {
        return Some(RuntimeCall::RepresentedAs);
    }
    if let (Some("instanceOf"), [_, Expr::String(class)]) =
        (crate::modules::runtime_native(name), args)
    {
        return Some(RuntimeCall::Is(class));
    }
    Some(match (name.as_str(), args) {
        ("js_iterator_delegate_kind", [iter, kind]) => {
            RuntimeCall::Delegate(iter, Delegate::Kind(kind))
        }
        ("js_iterator_delegate_step", [iter, method, value]) => {
            RuntimeCall::Delegate(iter, Delegate::Step(method, value))
        }
        ("js_iterator_delegate_return", [iter, value]) => {
            RuntimeCall::Delegate(iter, Delegate::Return(value))
        }
        ("js_iterator_delegate_throw", [iter, value]) => {
            RuntimeCall::Delegate(iter, Delegate::Throw(value))
        }
        (
            "js_global_get_or_throw_unresolved"
            | "js_global_assign_existing_or_throw"
            | "js_global_update",
            [Expr::String(name), ..],
        ) => RuntimeCall::Unresolved(name),
        (TDZ_CHECK, [Expr::LocalGet(local), Expr::String(_)]) => RuntimeCall::CheckInitialized {
            local: *local,
            value: None,
        },
        (TDZ_CHECK_THEN, [Expr::LocalGet(local), Expr::String(_), value]) => {
            RuntimeCall::CheckInitialized {
                local: *local,
                value: Some(value),
            }
        }
        ("js_map_compaction_epoch" | "js_set_compaction_epoch", _) => RuntimeCall::CollectionEpoch,
        ("js_map_cursor_next" | "js_set_cursor_next", [collection, index, _]) => {
            RuntimeCall::CollectionCursor { collection, index }
        }
        ("js_process_exit_code_set", args) => RuntimeCall::ExitCode(args),
        _ => return None,
    })
}
