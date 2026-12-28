//! Decisions consumed by MIR emission.
use super::super::types::{
    ArmsId, ClassId, ClassInstId, DispatcherId, FuncIdentity, Idx, InstanceId, Interned, LocId,
    TemplateId, TimerId, Ty, TyKind, TypeListId, TypeTable,
};
use super::BitSet;
#[derive(Clone, Copy, Default)]
pub(crate) enum ClassMode {
    #[default]
    Native,
    Constructor(super::BoxedId),
    Reflective(super::BoxedId),
}

impl ClassMode {
    pub(crate) fn arm(self) -> Option<super::BoxedId> {
        match self {
            Self::Native => None,
            Self::Constructor(id) | Self::Reflective(id) => Some(id),
        }
    }

    pub(crate) fn reflective(self) -> bool {
        matches!(self, Self::Reflective(_))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum FunctionTarget {
    Direct(InstanceId),
    Closure(InstanceId),
    Dispatcher(DispatcherId),
    Boxed,
}

impl FunctionTarget {
    pub(super) fn call(self, receiver: bool) -> CallTarget {
        if receiver {
            CallTarget::Method(self)
        } else {
            CallTarget::Function(self)
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum CallTarget {
    Function(FunctionTarget),
    Method(FunctionTarget),
    /// The built-in method `original` through its instance `direct`, or what guest code
    /// replaced it with.
    Builtin {
        direct: InstanceId,
        original: super::BoxedId,
    },
    Construct,
    ThrowTypeError,
}

impl CallTarget {
    pub(crate) fn callee(self) -> Option<FunctionTarget> {
        match self {
            Self::Function(f) | Self::Method(f) => Some(f),
            Self::Builtin { direct, .. } => Some(FunctionTarget::Direct(direct)),
            Self::Construct => Some(FunctionTarget::Boxed),
            Self::ThrowTypeError => None,
        }
    }

    pub(crate) fn needs_receiver(self) -> bool {
        matches!(self, Self::Method(_) | Self::Builtin { .. })
    }

    pub(crate) fn needs_value(self) -> bool {
        matches!(self, Self::Builtin { .. })
            || matches!(
                self.callee(),
                Some(
                    FunctionTarget::Closure(_)
                        | FunctionTarget::Dispatcher(_)
                        | FunctionTarget::Boxed
                )
            )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ArmLink {
    End,
    Capture(super::BoxedId),
    /// A constructor such as Date has one identity but a separate body for calls without `new`.
    Call(super::BoxedId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct DispatchArm {
    pub(crate) link: ArmLink,
    pub(crate) identity: FuncIdentity,
    pub(crate) target: InstanceId,
    pub(crate) receiver: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Settler {
    Resolve(crate::source::Settlement),
    Reject(Option<Ty>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum HelperId {
    Boxed,
    Resume,
    Dispatcher(DispatcherId),
    Timer(TimerId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Dispatcher {
    pub(in crate::engine) result: Ty,
    pub(in crate::engine) callee_ty: Ty,
    pub(crate) arms: ArmsId,
    pub(crate) arg_tys: Ty,
    pub(crate) recv_ty: Option<Ty>,
    /// The last argument after a spread packs the remaining elements.
    pub(in crate::engine) spread: Option<usize>,
}

pub(crate) type DispatchArms = Interned<ArmsId, Box<[DispatchArm]>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueCoercion {
    Tag(FuncIdentity, Ty),
    Widen {
        from: Ty,
        to: Ty,
    },
    /// A tuple read as the array `Ty` of its elements, which lowering copies it into.
    Elements(Ty),
}

impl ValueCoercion {
    pub(crate) fn into_union(
        types: &TypeTable,
        from: Ty,
        to: Ty,
        capture_free: &BitSet,
        escaping: &BitSet,
    ) -> Option<Self> {
        if from == to || !types.is_tagged_func_union(to, capture_free, escaping) {
            return None;
        }
        match types.kind(from) {
            TyKind::Func(id) if id.zero_sized(capture_free) => Some(Self::Tag(id, to)),
            TyKind::Func(id) if escaping.contains(id.template.index()) => {
                Some(Self::Widen { from, to })
            }
            TyKind::Union(_)
                if types.is_tagged_func_union(from, capture_free, escaping)
                    && types.func_members(&from).ne(types.func_members(&to)) =>
            {
                Some(Self::Widen { from, to })
            }
            _ => None,
        }
    }

    pub(crate) fn reads_operand(self) -> bool {
        matches!(self, Self::Widen { .. } | Self::Elements(_))
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum FunctionValue {
    Typed(FuncIdentity),
    Boxed(super::BoxedId),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct PromiseExecutor {
    pub(crate) call: CallTarget,
    pub(crate) handles: [Option<FunctionValue>; 2],
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum CollectionStorage {
    Entries(Ty),
    Weak(crate::source::CollectionKind),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum CollectionInit {
    Contextual,
    Empty,
    Populate(InstanceId),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum SuperPlan {
    Construct,
    Captured,
    Static(ClassInstId),
    Instance(Option<ClassId>),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum MemberCall {
    Get(InstanceId),
    Set(InstanceId),
    Update { get: InstanceId, set: InstanceId },
}

impl MemberCall {
    pub(crate) fn getter(self) -> Option<InstanceId> {
        match self {
            Self::Get(get) | Self::Update { get, .. } => Some(get),
            Self::Set(_) => None,
        }
    }

    pub(crate) fn setter(self) -> Option<InstanceId> {
        match self {
            Self::Set(set) | Self::Update { set, .. } => Some(set),
            Self::Get(_) => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum SiteResolution {
    Selected(usize),
    /// Evaluation of the source call stops at this argument.
    DivergingArgument(usize),
    Call(CallTarget),
    /// `f.call(receiver, ...)` or `f.apply(receiver, list)` calling the known functions `f`.
    Forward {
        target: CallTarget,
        apply: bool,
    },
    FixedTypeOf(perry_mir::TypeOf),
    /// Strict equality between function sets: both operands as callables of the joined set
    /// `ty`, equal when they hold the same function with the same environment. `shared` is the
    /// set of functions both operands can hold.
    FunctionEquality {
        ty: Ty,
        shared: Ty,
    },
    Import(crate::wit::MemberId, crate::wit::ImportKind),
    Static(crate::source::StaticMethod),
    Regex(Option<perry_mir::RegexLiteral>),
    Accessor(MemberCall),
    DisplayException {
        cases: super::super::types::ExceptionSpan,
        symbol: bool,
    },
    /// ToPrimitive calls in operand order and the operator's JavaScript result.
    Primitive {
        conversions: [Option<InstanceId>; 2],
        result: Ty,
    },
    ClassValue(ClassInstId, Option<super::BoxedId>),
    ClassNew(ClassInstId),
    Closure(FuncIdentity),
    Environment(super::super::ClosureValue),
    /// A dynamic `FUNCTION` value created at this site; planning fills its environment.
    Boxed {
        arm: crate::engine::types::BoxedId,
        env: Option<super::super::ClosureValue>,
    },
    ResultType(Ty),
    VariantTags(TypeListId),
    /// A property lookup may fall through to a known built-in.
    DynamicMember(Option<super::BoxedId>),
    Super(SuperPlan),
    TypedArray(Ty),
    NullishReceiver,
    MissingProperty,
    ZeroSizedFieldSet,
    Literal(&'static perry_hir::ir::Expr),
    Local(perry_hir::types::LocalId),
    UsingCheck,
    CollectionNew(CollectionStorage, CollectionInit),
    ReadFile {
        text: bool,
    },
    Cell(LocId),
    Generator {
        driver: Option<InstanceId>,
    },
    FoldBool(bool),
    ResolvedIntrinsic(perry_mir::Intrinsic),
    /// The receiver's native element or private field slot answers the presence check.
    NativeSlot,
    Promise {
        value_loc: LocId,
        executor: PromiseExecutor,
    },
    Settle(Settler),
    DynamicAwait(InstanceId),
    TimerStart {
        helper: TimerId,
    },
    TimerClear {
        arg_ty: Option<Ty>,
    },
}

impl SiteResolution {
    pub(crate) fn requires_member_read(self) -> bool {
        matches!(self, Self::Accessor(_) | Self::DynamicMember(_))
    }

    pub(crate) fn source_call(
        self,
        expr: &perry_hir::ir::Expr,
    ) -> Option<crate::source::SourceCall<'_>> {
        let call = crate::source::SourceCall::of(expr)?;
        match self {
            Self::Forward { apply, .. } => call.forwarded(apply),
            _ => Some(call),
        }
    }

    /// Calls made while evaluating this expression, excluding class construction and async callbacks.
    pub(super) fn immediate_calls(self) -> impl Iterator<Item = CallTarget> {
        let direct = |id| CallTarget::Function(FunctionTarget::Direct(id));
        let calls = match self {
            Self::Call(call @ CallTarget::Builtin { .. }) => {
                [Some(call), Some(CallTarget::Method(FunctionTarget::Boxed))]
            }
            Self::Call(call) | Self::Forward { target: call, .. } => [Some(call), None],
            Self::Generator {
                driver: Some(target),
            }
            | Self::DynamicAwait(target)
            | Self::Settle(Settler::Resolve(crate::source::Settlement::Thenable(target)))
            | Self::Static(crate::source::StaticMethod::Resolve(
                crate::source::Settlement::Thenable(target),
            )) => [Some(direct(target)), None],
            Self::CollectionNew(_, CollectionInit::Populate(target)) => [
                Some(CallTarget::Method(FunctionTarget::Direct(target))),
                None,
            ],
            Self::Accessor(call) => [call.getter().map(direct), call.setter().map(direct)],
            Self::Primitive { conversions, .. } => conversions.map(|id| id.map(direct)),
            Self::Super(_) => [Some(CallTarget::Method(FunctionTarget::Boxed)), None],
            _ => [None, None],
        };
        calls.into_iter().flatten()
    }
}

#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct SiteEntry {
    pub(crate) narrowed: Option<Ty>,
    pub(crate) throw_payload: Option<Ty>,
    pub(crate) erased: bool,
    pub(crate) resolution: Option<SiteResolution>,
    pub(crate) conversion: Option<ValueCoercion>,
}

impl SiteEntry {
    pub(crate) fn environment(self) -> Option<super::super::ClosureValue> {
        match self.resolution {
            Some(SiteResolution::Environment(value)) => Some(value),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct ExceptionDisplay {
    pub(crate) receiver: Ty,
    pub(crate) method: Option<CallTarget>,
}
