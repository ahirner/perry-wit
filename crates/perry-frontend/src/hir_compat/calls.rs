//! Compiler-generated synthetic calls recognized during HIR lowering.
use super::*;
use crate::engine::solve::Runtime;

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

/// A realm lookup that HIR leaves to the guest. A bare binding throws on absence,
/// while the lookup HIR emits for `typeof` returns undefined.
pub(crate) enum GlobalLookup<'a> {
    Required(&'a str),
    Optional(&'a str),
}

impl<'a> GlobalLookup<'a> {
    pub(crate) fn of(expr: &'a Expr) -> Option<Self> {
        match expr {
            Expr::PropertyGet {
                object, property, ..
            } if matches!(object.as_ref(), Expr::GlobalGet(0))
                && !perry_hir::analysis::is_global_intrinsic_value_name(property) =>
            {
                Some(Self::Required(property))
            }
            Expr::Call { callee, args, .. }
                if matches!(callee.as_ref(), Expr::ExternFuncRef { name, .. } if name == "js_global_get_optional")
                    && let [Expr::String(name)] = args.as_slice() =>
            {
                Some(Self::Optional(name))
            }
            _ => None,
        }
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
    pub(crate) fn computed(expr: &'h Expr, offset: u32) -> Self {
        match expr {
            Expr::String(name) if perry_mir::array_index(name.as_bytes()).is_none() => {
                Self::Named(name, offset)
            }
            _ => Self::Computed(expr, offset),
        }
    }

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
        } => Some((object, MemberKey::computed(index, *byte_offset))),
        Expr::Uint8ArrayGet { array, index } => Some((array, MemberKey::computed(index, 0))),
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Access<'h> {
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
pub(crate) struct Reference<'h> {
    pub(crate) object: &'h Expr,
    pub(crate) key: MemberKey<'h>,
    pub(crate) access: Access<'h>,
}

impl<'h> Reference<'h> {
    pub(crate) fn of(expr: &'h Expr) -> Option<Self> {
        use Access::*;
        use MemberKey::*;
        let (object, key, access): (&Expr, _, _) = match expr {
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
            } => (array, MemberKey::computed(index, 0), Assign(value)),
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

    pub(crate) fn writes(self) -> bool {
        !matches!(self.access, Access::Read)
    }

    pub(crate) fn operands(self) -> impl Iterator<Item = &'h Expr> {
        let index = match self.key {
            MemberKey::Computed(index, _) => Some(index),
            MemberKey::Named(..) => None,
        };
        let rhs = match self.access {
            Access::Assign(value) => Some(value),
            _ => None,
        };
        std::iter::once(self.object).chain(index).chain(rhs)
    }
}

pub(crate) fn call_arguments(expr: &Expr) -> Option<&[Expr]> {
    match expr {
        Expr::New { args, .. } | Expr::Call { args, .. } | Expr::StaticMethodCall { args, .. } => {
            Some(args)
        }
        _ => None,
    }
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
    MapStorage(&'a Expr),
    Literal(LiteralOp, &'a [Expr]),
    Unresolved(&'a str, Runtime),
    Uninitialized(&'a str),
    ThisBeforeSuper,
    Iterator(&'a Expr, perry_mir::iteration::IteratorView),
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
    NativeTypedArray {
        iterator: bool,
    },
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

pub(crate) fn checked_local<'a>(
    callee: &Expr,
    args: &'a [Expr],
) -> Option<(LocalId, Option<&'a Expr>)> {
    use perry_hir::tdz_check::{TDZ_CHECK, TDZ_CHECK_THEN};
    let Expr::ExternFuncRef { name, .. } = callee else {
        return None;
    };
    match (name.as_str(), args) {
        (TDZ_CHECK, [Expr::LocalGet(id), Expr::String(_)]) => Some((*id, None)),
        (TDZ_CHECK_THEN, [Expr::LocalGet(id), Expr::String(_), value]) => Some((*id, Some(value))),
        _ => None,
    }
}

pub(crate) fn runtime_call<'a>(callee: &'a Expr, args: &'a [Expr]) -> Option<RuntimeCall<'a>> {
    use perry_hir::tdz_check::TDZ_THROW;
    let Expr::ExternFuncRef { name, .. } = callee else {
        return None;
    };
    if let Some(member) = crate::modules::runtime_member(name) {
        return Some(match (member, args) {
            ("mapWithStorage", [rows]) => RuntimeCall::MapStorage(rows),
            ("makeIterator", [source, Expr::String(view)]) => {
                RuntimeCall::Iterator(source, perry_mir::iteration::IteratorView::from_name(view)?)
            }
            ("appendArraySlot", [array, value]) => RuntimeCall::AppendArraySlot(array, value),
            ("nativeTypedArray", [_]) => RuntimeCall::NativeTypedArray { iterator: false },
            ("nativeTypedArrayIterator", [_]) => RuntimeCall::NativeTypedArray { iterator: true },
            ("matchingArrayLayouts", [_, ..]) => RuntimeCall::MatchingArrays,
            ("copyArraySlots", [first, rest @ ..]) => RuntimeCall::CopyArraySlots(first, rest),
            ("captureFree", [_]) => RuntimeCall::CaptureFree,
            ("representedAs", [_]) => RuntimeCall::RepresentedAs,
            ("instanceOf", [_, Expr::String(class)]) => RuntimeCall::Is(class),
            _ => RuntimeCall::Intrinsic(perry_mir::Intrinsic::named(member)?, args),
        });
    }
    if let Some(op) = LiteralOp::of(name) {
        return Some(RuntimeCall::Literal(op, args));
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
        ("js_global_get_or_throw_unresolved", [Expr::String(name)]) => {
            RuntimeCall::Unresolved(name, Runtime::GlobalBinding)
        }
        ("js_global_assign_existing_or_throw", [Expr::String(name), _]) => {
            RuntimeCall::Unresolved(name, Runtime::AssignGlobal)
        }
        ("js_global_update", [Expr::String(name), _, _]) => {
            RuntimeCall::Unresolved(name, Runtime::UpdateGlobal)
        }
        ("js_throw_reference_error_this_before_super", []) => RuntimeCall::ThisBeforeSuper,
        (TDZ_THROW, [Expr::String(name)]) => RuntimeCall::Uninitialized(name),
        ("js_map_compaction_epoch" | "js_set_compaction_epoch", _) => RuntimeCall::CollectionEpoch,
        ("js_map_cursor_next" | "js_set_cursor_next", [collection, index, _]) => {
            RuntimeCall::CollectionCursor { collection, index }
        }
        ("js_process_exit_code_set", args) => RuntimeCall::ExitCode(args),
        _ => return None,
    })
}
