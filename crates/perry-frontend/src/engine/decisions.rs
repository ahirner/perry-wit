//! Call targets and expression decisions shared by indexing, solving and lowering.
use super::types::{
    ArmsId, BoxedId, CaptureOwner, ClassId, ClassInstId, DispatcherId, ExceptionSpan, ExprIdx,
    FuncIdentity, IdxVec, InstanceId, Interned, LocId, LocationSpan, Pool, Receiver, TemplateId,
    TimerId, Ty, TypeListId,
};
use perry_input::services::Runtime;
use perry_wit_diagnostics::{Diagnostic, Result};

pub(super) type SiteRows<V> = std::collections::BTreeMap<ExprIdx, V>;

#[derive(Clone, Copy, Default)]
pub(crate) enum ClassMode {
    #[default]
    Native,
    Constructor(BoxedId),
    Reflective(BoxedId),
}

impl ClassMode {
    pub(crate) fn arm(self) -> Option<BoxedId> {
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
    pub(crate) constructed: bool,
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
        original: BoxedId,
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
    Capture(BoxedId),
    /// A constructor such as Date has one identity but a separate body for calls without `new`.
    Call(BoxedId),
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
    Resolve(crate::engine::statics::Settlement),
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
    pub(super) result: Ty,
    pub(super) callee_ty: Ty,
    pub(crate) arms: ArmsId,
    pub(crate) arg_tys: Ty,
    pub(crate) recv_ty: Option<Ty>,
    /// The last argument after a spread packs the remaining elements.
    pub(super) spread: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct TimerRunner {
    pub(super) schedule: crate::engine::TimerSchedule,
    pub(super) cb_call: CallTarget,
    pub(super) inputs: Ty,
}

#[derive(Default)]
pub(super) struct Helpers {
    pub(super) dispatchers: Interned<DispatcherId, Dispatcher>,
    pub(super) timers: Interned<TimerId, TimerRunner>,
    pub(super) offsets: std::collections::BTreeMap<DispatcherId, u32>,
}

pub(crate) type DispatchArms = Interned<ArmsId, Box<[DispatchArm]>>;

#[derive(Clone, Copy, Debug)]
pub(crate) enum FunctionValue {
    Typed(FuncIdentity),
    Boxed(BoxedId),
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
    Instance,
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
    Static(crate::engine::statics::StaticMethod),
    Regex(Option<perry_mir::RegexLiteral>),
    Accessor(MemberCall),
    DisplayException {
        cases: ExceptionSpan,
        symbol: bool,
    },
    /// ToPrimitive calls in operand order and the operator's JavaScript result.
    Primitive {
        conversions: [Option<InstanceId>; 2],
        result: Ty,
    },
    ClassValue(ClassInstId, Option<BoxedId>),
    ClassNew(ClassInstId),
    Closure(FuncIdentity),
    Environment(FuncIdentity),
    /// A dynamic `FUNCTION` value created at this site; planning fills its environment.
    Boxed {
        arm: crate::engine::types::BoxedId,
        env: Option<FuncIdentity>,
    },
    ResultType(Ty),
    DynamicData,
    VariantTags(TypeListId),
    /// A property lookup may fall through to a known built-in.
    DynamicMember,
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
    Generator {
        driver: Option<InstanceId>,
    },
    FoldBool(bool),
    ResolvedIntrinsic(perry_mir::Intrinsic),
    /// The receiver's native element or private field slot answers the presence check.
    NativeSlot,
    Promise {
        promise: Ty,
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
        matches!(self, Self::Accessor(_) | Self::DynamicMember)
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
            | Self::Settle(Settler::Resolve(crate::engine::statics::Settlement::Thenable(
                target,
            )))
            | Self::Static(crate::engine::statics::StaticMethod::Resolve(
                crate::engine::statics::Settlement::Thenable(target),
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
    pub(crate) function: Option<FuncIdentity>,
    pub(crate) protocol: bool,
    pub(crate) resolution: Option<SiteResolution>,
    pub(crate) object: Option<Ty>,
}

pub(super) type InstanceSites = SiteRows<SiteEntry>;

impl SiteEntry {
    pub(super) fn settler(&self) -> Option<Settler> {
        match self.resolution {
            Some(SiteResolution::Settle(body)) => Some(body),
            _ => None,
        }
    }

    pub(super) fn promise(
        sites: &IdxVec<InstanceId, InstanceSites>,
        owner: CaptureOwner,
        site: ExprIdx,
    ) -> Result<Ty> {
        let entry = owner.instance().and_then(|inst| sites[inst].get(&site));
        entry.and_then(|entry| entry.object).ok_or_else(|| {
            Diagnostic::internal("missing promise constructor for settlement handle")
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Invocation {
    Boxed,
    /// A `runtime.ts` function boxed as a built-in member, whose body runs as source code does:
    /// it calls guest hooks, and its reflective reads are observed.
    Builtin,
    /// A directly called built-in member specialized to its source arguments.
    Member,
    Function,
}

impl Invocation {
    pub(super) fn runs_natively(self, runtime: bool) -> bool {
        runtime && !matches!(self, Self::Builtin | Self::Member)
    }

    /// Whether the instance is called through the boxed dispatcher, with dynamic arguments.
    pub(crate) fn boxed(self) -> bool {
        matches!(self, Self::Boxed | Self::Builtin)
    }
}

pub(crate) struct Instance {
    pub(super) activation: LocationSpan,
    pub(crate) is_witness: bool,
    pub(crate) detached: bool,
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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct ExceptionDisplay {
    pub(crate) receiver: Ty,
    pub(crate) method: Option<CallTarget>,
}

pub(crate) type ExceptionDisplays = Pool<ExceptionSpan, ExceptionDisplay>;

use std::collections::BTreeMap;

/// A guest iterator always has all four methods.
#[derive(Clone, Copy)]
pub(crate) struct IteratorTargets {
    pub(crate) open: InstanceId,
    pub(crate) step: InstanceId,
    pub(crate) value: InstanceId,
    pub(crate) close: InstanceId,
}

type Sites<K, V> = BTreeMap<(Option<ExprIdx>, K), V>;

fn at<K: Copy + Ord, V: Copy>(map: &Sites<K, V>, site: Option<ExprIdx>, key: K) -> Option<V> {
    map.get(&(site, key))
        .or_else(|| map.get(&(None, key)))
        .copied()
}

#[derive(Default)]
pub(crate) struct GeneratedCalls {
    pub(super) by_body: IdxVec<InstanceId, Sites<Runtime, InstanceId>>,
    pub(super) iterations: Sites<InstanceId, IteratorTargets>,
    pub(super) shared: BTreeMap<Runtime, InstanceId>,
    pub(crate) gained: std::collections::BTreeSet<String>,
}

impl GeneratedCalls {
    pub(super) fn register_body(&mut self) {
        self.by_body.push(BTreeMap::new());
    }

    pub(crate) fn iteration(
        &self,
        caller: InstanceId,
        site: Option<ExprIdx>,
    ) -> Option<IteratorTargets> {
        at(&self.iterations, site, caller)
    }

    pub(crate) fn target(
        &self,
        caller: Option<InstanceId>,
        site: Option<ExprIdx>,
        function: Runtime,
    ) -> Option<InstanceId> {
        if let Some(&target) = self.shared.get(&function) {
            return Some(target);
        }
        at(&self.by_body[caller?], site, function)
    }
}
