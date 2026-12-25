//! Solved inference tables, call-site resolutions, and synthesized helper specs.
use super::super::BitSet;
use super::super::plans::ExprIdx;
use super::super::types::{
    ArmsId, CaptureOwner, ClassId, ClassInstId, DispatcherId, FuncIdentity, Idx, IdxVec,
    InstanceId, Interned, LocId, LocationSpan, TemplateId, TimerId, Ty, TyKind, TypeListId,
    TypeTable,
};
use super::super::types::{LocalInfo, LocalStorage};
use super::Invocation;
use crate::hir_compat;
use perry_wit_diagnostics::{Diagnostic, Result};

pub(crate) use super::super::types::Receiver;

impl CaptureOwner {
    pub(in crate::engine) fn location(
        mut self,
        instances: &IdxVec<InstanceId, Instance>,
        local: LocalInfo,
        collapsed: Option<LocId>,
    ) -> Option<LocId> {
        let slot = match local.storage {
            LocalStorage::Module(loc) => return Some(loc),
            LocalStorage::Activation(slot) => slot,
        };
        loop {
            match self {
                Self::Instance(id) => {
                    let inst = &instances[id];
                    if inst.template == local.owner {
                        return inst.activation.locations().nth(slot as usize);
                    }
                    self = inst.capture_owner;
                }
                Self::Template(..) => return collapsed,
                Self::None => return None,
            }
        }
    }

    pub(in crate::engine) fn receiver(
        self,
        instances: &IdxVec<InstanceId, Instance>,
    ) -> Option<Receiver> {
        match self {
            Self::Instance(id) => instances[id].receiver,
            Self::Template(_, receiver) => receiver,
            Self::None => None,
        }
    }
}

impl Receiver {
    pub(crate) fn class(self) -> Option<ClassInstId> {
        match self {
            Self::Class(id) => Some(id),
            Self::Object(_) => None,
        }
    }
}

pub(crate) struct Instance {
    pub(in crate::engine) activation: LocationSpan,
    pub(crate) is_witness: bool,
    /// Some request for this instance had no caller, as those of exports do.
    pub(crate) hosted: bool,
    pub(crate) list_result: Option<Ty>,
    pub(crate) template: TemplateId,
    pub(crate) receiver: Option<Receiver>,
    pub(crate) capture_owner: CaptureOwner,
    pub(crate) args: Ty,
    pub(crate) return_loc: LocId,
    pub(crate) throw_loc: LocId,
    pub(crate) partial_record_result: Option<Ty>,
    /// Source result annotation. Callable fields take their storage from reachable returns.
    pub(crate) declared_result: Option<Ty>,
    pub(crate) caller: Option<InstanceId>,
    pub(crate) call_byte_offset: u32,
    pub(crate) invocation: Invocation,
    pub(crate) emitted_func_id: u32,
    pub(crate) emitted_name: String,
}

impl Instance {
    pub(crate) fn identity(&self) -> FuncIdentity {
        FuncIdentity {
            template: self.template,
            capture_owner: self.capture_owner,
        }
    }
}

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

pub(crate) struct ClassInst {
    pub(crate) ty: Ty,
    pub(crate) class: ClassId,
    pub(crate) args: Ty,
    pub(crate) field_locs: LocationSpan,
    pub(crate) initializer: Option<InstanceId>,
    pub(crate) parent: Option<ClassInstId>,
    pub(crate) mode: ClassMode,
    pub(crate) ctor_inst: Option<InstanceId>,
    pub(crate) emitted_name: String,
}

impl ClassInst {
    pub(super) fn constructor_calls(&self) -> impl Iterator<Item = FunctionTarget> + use<> {
        [
            self.mode.reflective().then_some(FunctionTarget::Boxed),
            self.initializer.map(FunctionTarget::Direct),
            self.ctor_inst.map(FunctionTarget::Direct),
        ]
        .into_iter()
        .flatten()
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

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::engine) struct TimerRunner {
    pub(in crate::engine) schedule: crate::engine::TimerSchedule,
    pub(in crate::engine) cb_call: CallTarget,
    pub(in crate::engine) inputs: Ty,
}

#[derive(Default)]
pub(in crate::engine) struct Helpers {
    pub(in crate::engine) dispatchers: Interned<DispatcherId, Dispatcher>,
    pub(in crate::engine) timers: Interned<TimerId, TimerRunner>,
    pub(in crate::engine) offsets: std::collections::BTreeMap<DispatcherId, u32>,
}

pub(crate) type DispatchArms = Interned<ArmsId, Box<[DispatchArm]>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueCoercion {
    Tag(FuncIdentity, Ty),
    Widen { from: Ty, to: Ty },
}

impl ValueCoercion {
    pub(crate) fn into_union(
        types: &TypeTable,
        from: Ty,
        to: Ty,
        capture_free: &BitSet,
        escaping: &BitSet,
    ) -> Option<Self> {
        let tagged = types.is_tagged_func_union(to, capture_free, escaping);
        match types.kind(from) {
            TyKind::Func(id) if id.zero_sized(capture_free) && (tagged || from == to) => {
                Some(Self::Tag(id, to))
            }
            _ if from == to || !tagged => None,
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
        matches!(self, Self::Widen { .. })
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
    pub(in crate::engine) layout: Option<LocId>,
    pub(crate) conversion: Option<ValueCoercion>,
}

pub(in crate::engine) type InstanceSites = super::super::plans::SiteRows<SiteEntry>;

impl SiteEntry {
    pub(in crate::engine) fn settler(&self) -> Option<Settler> {
        match self.resolution {
            Some(SiteResolution::Settle(body)) => Some(body),
            _ => None,
        }
    }

    pub(crate) fn environment(self) -> Option<super::super::ClosureValue> {
        match self.resolution {
            Some(SiteResolution::Environment(value)) => Some(value),
            _ => None,
        }
    }

    pub(in crate::engine) fn promise(
        sites: &IdxVec<InstanceId, InstanceSites>,
        owner: CaptureOwner,
        site: ExprIdx,
    ) -> Result<LocId> {
        let entry = owner.instance().and_then(|inst| sites[inst].get(site));
        match entry.and_then(|e| e.resolution.as_ref()) {
            Some(SiteResolution::Promise { value_loc, .. } | SiteResolution::Cell(value_loc)) => {
                Ok(*value_loc)
            }
            _ => Err(Diagnostic::internal(
                "missing promise constructor for settlement handle",
            )),
        }
    }
}

pub(crate) enum ExportRoot {
    Function(InstanceId),
    Adapter {
        target: hir_compat::Target<InstanceId>,
        params: super::super::types::TypeListId,
        result: Ty,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct ExceptionDisplay {
    pub(crate) receiver: Ty,
    pub(crate) method: Option<CallTarget>,
}

pub(crate) struct Solved {
    pub(in crate::engine) last_func_id: perry_hir::types::FuncId,
    pub(crate) exception_displays: super::ExceptionDisplays,
    pub(crate) resources: crate::hir_compat::ResourceClasses<ClassInstId>,
    pub(crate) init_inst: InstanceId,
    pub(crate) instances: IdxVec<InstanceId, Instance>,
    pub(crate) class_insts: IdxVec<ClassInstId, ClassInst>,
    pub(crate) locations: IdxVec<LocId, Ty>,
    pub(in crate::engine) dispatch_arms: DispatchArms,
    pub(crate) boxed: IdxVec<super::BoxedId, DispatchArm>,
    pub(in crate::engine) template_uses: IdxVec<TemplateId, super::TemplateUse>,
    pub(in crate::engine) helpers: Helpers,
    pub(in crate::engine) collapsed_locals: IdxVec<super::LocalIdx, Option<LocId>>,
    pub(in crate::engine) inst_sites: IdxVec<InstanceId, InstanceSites>,
    pub(crate) live_instances: BitSet,
    pub(in crate::engine) live_helpers: std::collections::BTreeSet<HelperId>,
    pub(crate) escaping_env_templates: BitSet,

    pub(crate) objects: BitSet,
    pub(crate) declared: IdxVec<Ty, Option<LocId>>,
    pub(crate) self_nested_locs: BitSet,
    pub(crate) flags: super::ProgramFlags,
    pub(in crate::engine) builtins: Vec<super::super::InstalledBuiltin>,
    /// Per instance, the [super::Runtime] functions its code calls, a bit each.
    pub(crate) generated_calls: super::GeneratedCalls,
}
