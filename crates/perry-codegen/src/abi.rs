//! Signatures, layouts and binding identifiers for the component ABI.
use crate::{
    records::{RecordField, RecordLayout},
    repr::i32_type,
};
use perry_contract::types::Scalar;
use perry_mir::RecordType;
use perry_wit_diagnostics::{Result, internal};
use pliron::{
    builtin::types::{FP32Type, FP64Type, IntegerType, Signedness},
    context::Context,
    r#type::{TypeHandle, TypedHandle},
};
use pliron_wasm::attrs::MemKind;
use std::sync::Arc;
use wit_parser::abi::{WasmSignature, WasmType};
/// WIT function and position supplying a future or stream's canonical intrinsics.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonicalAnchor {
    pub module: String,
    pub function: String,
    pub index: u32,
}

impl CanonicalAnchor {
    pub fn builtin_name(&self, operation: &str, async_lower: bool) -> String {
        let prefix = if async_lower { "[async-lower]" } else { "" };
        format!("{prefix}[{operation}-{}]{}", self.index, self.function)
    }
}

/// A WIT value type as the canonical ABI sees it.
#[derive(Clone, Debug, PartialEq)]
pub struct AbiType {
    pub align: usize,
    pub kind: AbiKind,
    pub flat: Option<Box<[WasmType]>>,
    pub size: u32,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AbiField {
    pub ty: Arc<AbiType>,
    pub offset: u32,
}

#[derive(Clone, Debug, PartialEq)]
pub enum AbiKind {
    Scalar(Scalar),
    String,
    List(Arc<AbiType>),
    /// Fields in WIT order, named as the TypeScript record fields.
    Record(AbiRecord),
    Flags(AbiFlags),
    Sum(SumLayout),
    /// `stream<u8>`: the readable end's handle, a `ReadableStream<Uint8Array>` in TypeScript.
    ByteStream,
    /// `future<T>`: the readable end's handle, a `Promise<T>` in TypeScript.
    Future {
        payload: Option<Arc<AbiType>>,
        anchor: CanonicalAnchor,
    },
    Resource {
        key: u32,
        owned: bool,
    },
}

#[derive(Clone, Debug)]
pub struct AbiRecord {
    wit: wit_parser::Type,
    pub(crate) fields: Vec<(String, AbiField)>,
}

impl AbiKind {
    pub fn record(wit: wit_parser::Type, fields: impl Iterator<Item = (String, AbiField)>) -> Self {
        Self::Record(AbiRecord {
            wit,
            fields: fields.collect(),
        })
    }
}

// Equal structural signatures can share numeric constraints across named WIT types.
impl PartialEq for AbiRecord {
    fn eq(&self, other: &Self) -> bool {
        self.fields == other.fields
    }
}

#[derive(Default)]
pub(crate) struct WitSlots {
    records: std::collections::HashMap<
        (TypedHandle<RecordType>, wit_parser::Type),
        std::ops::Range<usize>,
    >,
    fields: Vec<RecordField>,
}

impl std::ops::Index<usize> for WitSlots {
    type Output = RecordField;
    fn index(&self, slot: usize) -> &RecordField {
        &self.fields[slot]
    }
}

impl WitSlots {
    pub(crate) fn bind(
        &mut self,
        ctx: &Context,
        layout: &RecordLayout,
        record: &AbiRecord,
    ) -> Result<std::ops::Range<usize>> {
        let span = match self.records.entry((layout.record, record.wit)) {
            std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let start = self.fields.len();
                for (name, _) in &record.fields {
                    match layout.field(ctx, name) {
                        Ok(field) => self.fields.push(field),
                        Err(error) => {
                            self.fields.truncate(start);
                            return Err(error);
                        }
                    }
                }
                entry.insert(start..self.fields.len())
            }
        };
        Ok(span.clone())
    }
}

/// A statically typed host import from the selected WIT world.
#[derive(Clone, Debug)]
pub struct Import {
    pub signature: WasmSignature,
    pub binding: String,
    pub module: String,
    pub name: String,
    pub params: Vec<AbiField>,
    pub indirect_size: Option<u32>,
    pub result: Option<Arc<AbiType>>,
    pub asynchronous: bool,
}

/// Synchronous vs. callback-lifted async export mode.
#[derive(Clone, Debug)]
pub enum ExportKind {
    Sync,
    Async {
        /// The import module and WIT function name of `task.return`.
        task_return: (String, String),
        completion: AsyncCompletion,
    },
}

#[derive(Clone, Copy, Debug)]
pub enum AsyncCompletion {
    Function,
    Command,
}

/// One component export bound to a TypeScript function.
#[derive(Clone, Debug)]
pub struct Export {
    pub source_name: Option<String>,
    /// Parameter annotation spans followed by the return annotation.
    pub annotations: Vec<Option<perry_wit_diagnostics::SourceSpan>>,
    /// Core export name: the WIT function name, or `interface#function`.
    pub core_name: String,
    pub signature: WasmSignature,
    /// The MIR function implementing it.
    pub function: String,
    pub params: Vec<AbiField>,
    pub indirect_size: Option<u32>,
    pub result: Option<Arc<AbiType>>,
    pub kind: ExportKind,
}

impl Export {
    pub fn declaration(&self) -> &str {
        self.source_name.as_deref().unwrap_or(&self.function)
    }
    pub fn annotation(&self, i: usize) -> Option<perry_wit_diagnostics::SourceSpan> {
        self.annotations.get(i).cloned().flatten()
    }
    pub(crate) fn is_async(&self) -> bool {
        matches!(self.kind, ExportKind::Async { .. })
    }

    pub(crate) fn exception_result(&self) -> Option<&AbiType> {
        let result = self.result.as_deref()?;
        result.accepts_exception().then_some(result)
    }

    pub fn is_command(&self) -> bool {
        matches!(
            self.kind,
            ExportKind::Async {
                completion: AsyncCompletion::Command,
                ..
            }
        )
    }
}

impl AbiType {
    /// Whether this type is one of the 11 Canonical ABI scalars.
    pub(crate) fn is_scalar(&self) -> bool {
        matches!(self.kind, AbiKind::Scalar(_))
    }

    pub(crate) fn direct(&self) -> Result<&[WasmType]> {
        self.flat
            .as_deref()
            .ok_or_else(|| internal!("indirect WIT type in a flat signature"))
    }
}

pub(crate) fn flat_type(ctx: &Context, ty: WasmType) -> TypeHandle {
    match ty {
        WasmType::I32 | WasmType::Pointer | WasmType::Length => i32_type(ctx),
        WasmType::I64 | WasmType::PointerOrI64 => {
            IntegerType::get(ctx, 64, Signedness::Signless).into()
        }
        WasmType::F32 => FP32Type::get(ctx).into(),
        WasmType::F64 => FP64Type::get(ctx).into(),
    }
}

pub(crate) fn core_types(ctx: &Context, types: &[WasmType]) -> Vec<TypeHandle> {
    types.iter().map(|&ty| flat_type(ctx, ty)).collect()
}

impl AbiType {
    pub(crate) fn has_stream(&self) -> bool {
        match &self.kind {
            AbiKind::ByteStream => true,
            AbiKind::List(value) => value.has_stream(),
            AbiKind::Record(record) => record.fields.iter().any(|(_, ty)| ty.ty.has_stream()),
            AbiKind::Sum(sum) => sum
                .cases()
                .any(|(_, ty)| ty.is_some_and(|field| field.ty.has_stream())),
            AbiKind::Future { payload, .. } => payload.as_deref().is_some_and(Self::has_stream),
            _ => false,
        }
    }

    pub(crate) fn has_future(&self) -> bool {
        self.lowering_effects().handles.contains(Handles::FUTURE)
    }
}

type AbiCase = (String, Option<AbiField>);
pub(crate) type IndexedCase<'a> = (usize, (&'a str, Option<&'a AbiField>));

#[derive(Clone, Debug, PartialEq)]
pub enum SumLayout {
    Option(AbiField),
    Result([Option<AbiField>; 2]),
    Enum(wit_parser::Int, Box<[String]>),
    Variant(wit_parser::Int, Box<[AbiCase]>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SumRead {
    Lift(TypeHandle),
    Discard { release_buffers: bool },
}

impl SumLayout {
    pub(crate) fn case_count(&self) -> usize {
        match self {
            Self::Option(_) | Self::Result(_) => 2,
            Self::Enum(_, names) => names.len(),
            Self::Variant(_, cases) => cases.len(),
        }
    }

    pub(crate) fn cases(&self) -> impl Iterator<Item = (&str, Option<&AbiField>)> {
        (0..).map_while(move |index| match (self, index) {
            (Self::Option(_), 0) => Some(("none", None)),
            (Self::Option(ty), 1) => Some(("some", Some(ty))),
            (Self::Result([ok, _]), 0) => Some(("ok", ok.as_ref())),
            (Self::Result([_, err]), 1) => Some(("err", err.as_ref())),
            (Self::Enum(_, names), i) => names.get(i).map(|name| (name.as_str(), None)),
            (Self::Variant(_, cases), i) => {
                cases.get(i).map(|(name, ty)| (name.as_str(), ty.as_ref()))
            }
            _ => None,
        })
    }

    pub(crate) fn named_case(&self, name: &str) -> Option<IndexedCase<'_>> {
        self.cases()
            .enumerate()
            .find(|(_, (case, _))| *case == name)
    }

    pub(crate) fn discriminant(&self) -> Result<MemKind> {
        use wit_parser::Int;
        let tag = match self {
            Self::Option(_) | Self::Result(_) => Int::U8,
            Self::Variant(tag, _) | Self::Enum(tag, _) => *tag,
        };
        Ok(match tag {
            Int::U8 => MemKind::I32U8,
            Int::U16 => MemKind::I32U16,
            Int::U32 => MemKind::I32,
            Int::U64 => return Err(internal!("WIT discriminant exceeds 32 bits")),
        })
    }
}

impl AbiType {
    pub(crate) fn is_error_record(&self) -> bool {
        let AbiKind::Record(record) = &self.kind else {
            return false;
        };
        let fields = &record.fields;
        fields.len() == 2
            && ["name", "message"].iter().all(|name| {
                fields
                    .iter()
                    .any(|(field, ty)| field == name && ty.ty.kind == AbiKind::String)
            })
    }

    pub(crate) fn result_payloads(&self) -> Option<[Option<&Self>; 2]> {
        let AbiKind::Sum(SumLayout::Result(cases)) = &self.kind else {
            return None;
        };
        Some(
            cases
                .each_ref()
                .map(|case| case.as_ref().map(|field| field.ty.as_ref())),
        )
    }

    pub(crate) fn accepts_exception(&self) -> bool {
        self.result_payloads().is_some_and(|[_, err]| {
            err.is_none_or(|err| {
                err.is_scalar()
                    || matches!(
                        err.kind,
                        AbiKind::String | AbiKind::Sum(SumLayout::Enum(..))
                    )
                    || err.is_error_record()
            })
        })
    }
    pub(crate) fn payload_slots(&self) -> Result<&[WasmType]> {
        self.direct()?
            .get(1..)
            .ok_or_else(|| internal!("sum layout has no discriminant"))
    }
}

/// The TypeScript field of each flag in bit order, and the width of their canonical word.
#[derive(Clone, Debug, PartialEq)]
pub struct AbiFlags {
    pub(crate) names: Box<[String]>,
    pub(crate) word: MemKind,
}

impl AbiKind {
    /// Flags held in one canonical word, or `None` for more than 32 flags.
    pub fn flags(names: impl Iterator<Item = String>, repr: wit_parser::FlagsRepr) -> Option<Self> {
        let word = match repr {
            wit_parser::FlagsRepr::U8 => MemKind::I32U8,
            wit_parser::FlagsRepr::U16 => MemKind::I32U16,
            wit_parser::FlagsRepr::U32(1) => MemKind::I32,
            wit_parser::FlagsRepr::U32(_) => return None,
        };
        Some(Self::Flags(AbiFlags {
            names: names.collect(),
            word,
        }))
    }
}

#[derive(Clone, PartialEq)]
pub(crate) struct FutureSpec<S = TypeHandle> {
    pub(crate) anchor: CanonicalAnchor,
    pub(crate) payload: Option<Arc<AbiType>>,
    pub(crate) source: S,
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum FutureSource {
    Promise(TypeHandle),
    Fulfilled(TypeHandle),
    Canonical,
}

impl FutureSource {
    pub(crate) fn observes_promise(self) -> bool {
        matches!(self, Self::Promise(_))
    }
}

impl<S: PartialEq> FutureSpec<S> {
    pub(crate) fn intern(
        specs: &mut Vec<Self>,
        anchor: &CanonicalAnchor,
        payload: &Option<Arc<AbiType>>,
        source: S,
    ) -> usize {
        if let Some(id) = specs.iter().position(|spec| {
            &spec.anchor == anchor && &spec.payload == payload && spec.source == source
        }) {
            return id;
        }
        let id = specs.len();
        specs.push(Self {
            anchor: anchor.clone(),
            payload: payload.clone(),
            source,
        });
        id
    }
}

bitflags::bitflags! {
    #[derive(Clone, Copy, Default)]
    pub(crate) struct Handles: u8 {
        const RESOURCE = 1;
        const STREAM = 2;
        const FUTURE = 4;
    }
}

/// Future payloads are prepared in a separate transaction when their promise settles.
#[derive(Clone, Copy, Default)]
pub(crate) struct LoweringEffects {
    pub(crate) handles: Handles,
    pub(crate) tracked: Handles,
}

impl LoweringEffects {
    fn either(self, other: Self) -> Self {
        Self {
            handles: self.handles.union(other.handles),
            tracked: self.tracked.union(other.tracked),
        }
    }

    pub(crate) fn with_later_failure(mut self, can_fail: bool) -> Self {
        if can_fail {
            self.tracked = self.tracked.union(self.handles);
        }
        self
    }

    pub(crate) fn then(self, next: Self) -> Self {
        self.with_later_failure(next.handles.intersects(Handles::RESOURCE | Handles::STREAM))
            .either(next)
    }
}

impl AbiType {
    pub(crate) fn has_handles(&self) -> bool {
        !self.lowering_effects().handles.is_empty()
    }

    pub(crate) fn lowering_effects(&self) -> LoweringEffects {
        use LoweringEffects as Effects;
        match &self.kind {
            AbiKind::Resource { owned, .. } => Effects {
                handles: Handles::RESOURCE,
                tracked: if *owned {
                    Handles::empty()
                } else {
                    Handles::RESOURCE
                },
            },
            AbiKind::ByteStream => Effects {
                handles: Handles::STREAM,
                ..Effects::default()
            },
            AbiKind::Future { .. } => Effects {
                handles: Handles::FUTURE,
                ..Effects::default()
            },
            AbiKind::Record(record) => record
                .fields
                .iter()
                .map(|(_, f)| f.ty.lowering_effects())
                .fold(Effects::default(), Effects::then),
            AbiKind::Sum(sum) => sum
                .cases()
                .filter_map(|(_, f)| f)
                .map(|f| f.ty.lowering_effects())
                .fold(Effects::default(), Effects::either),
            AbiKind::List(element) => {
                let item = element.lowering_effects();
                item.then(item)
            }
            _ => Effects::default(),
        }
    }

    pub(crate) fn needs_discard(&self, release_buffers: bool) -> bool {
        match &self.kind {
            AbiKind::String => release_buffers,
            AbiKind::List(element) => release_buffers || element.needs_discard(release_buffers),
            AbiKind::Resource { owned: true, .. }
            | AbiKind::ByteStream
            | AbiKind::Future { .. } => true,
            AbiKind::Record(record) => record
                .fields
                .iter()
                .any(|(_, field)| field.ty.needs_discard(release_buffers)),
            AbiKind::Sum(sum) => sum
                .cases()
                .any(|(_, field)| field.is_some_and(|f| f.ty.needs_discard(release_buffers))),
            _ => false,
        }
    }
}
