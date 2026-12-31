//! Canonical discriminants and payloads for closed WIT sums.
use super::*;
use crate::{builder::exactly, variants::Tag};
use perry_mir::{Absence, Absent, optional_parts, present_type};

type AbiCase = (String, Option<AbiField>);
type IndexedCase<'a> = (usize, (&'a str, Option<&'a AbiField>));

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
    Discard(Buffers),
}

impl SumLayout {
    pub(super) fn case_count(&self) -> usize {
        match self {
            Self::Option(_) | Self::Result(_) => 2,
            Self::Enum(_, names) => names.len(),
            Self::Variant(_, cases) => cases.len(),
        }
    }

    pub(super) fn cases(&self) -> impl Iterator<Item = (&str, Option<&AbiField>)> {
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

    pub(super) fn named_case(&self, name: &str) -> Option<IndexedCase<'_>> {
        self.cases()
            .enumerate()
            .find(|(_, (case, _))| *case == name)
    }

    pub(super) fn discriminant(&self) -> Result<MemKind> {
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
    fn is_error_record(&self) -> bool {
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

    pub(super) fn result_payloads(&self) -> Option<[Option<&Self>; 2]> {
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
    pub(super) fn payload_slots(&self) -> Result<&[WasmType]> {
        self.direct()?
            .get(1..)
            .ok_or_else(|| internal!("sum layout has no discriminant"))
    }
}

type CompletionPayload = Option<(TypeHandle, Value)>;

#[derive(Clone, Copy)]
pub(super) enum BoundaryValue<T = TypeHandle> {
    Native(T, Value),
    Returned(CompletionPayload),
    Thrown(CompletionPayload),
}

impl BoundaryValue {
    pub(super) fn returned(completion: bool, payload: CompletionPayload) -> Option<Self> {
        if completion {
            Some(Self::Returned(payload))
        } else {
            payload.map(|(mir, value)| Self::Native(mir, value))
        }
    }
}

struct NativePayload {
    mir: TypeHandle,
    slot: Option<(u32, TypeHandle)>,
}

pub(super) struct TaggedRecord<'a> {
    pub(super) layout: &'a RecordLayout,
    tag: RecordField,
    payloads: &'static [&'static str],
}

impl<'a> TaggedRecord<'a> {
    pub(super) fn result(ctx: &Context, layout: &'a RecordLayout) -> Option<Self> {
        let tag = *layout.fields.get(perry_mir::RESULT_TAG)?;
        (repr(ctx, tag.ty).ok()? == Repr::Bool).then_some(Self {
            layout,
            tag,
            payloads: &perry_mir::RESULT_PAYLOADS,
        })
    }

    fn only_case(ctx: &Context, layout: &'a RecordLayout) -> Option<Self> {
        let tag = *layout.fields.get(perry_mir::VARIANT_TAG)?;
        tag.ty
            .deref(ctx)
            .is::<perry_mir::StringType>()
            .then_some(Self {
                layout,
                tag,
                payloads: &[perry_mir::VARIANT_PAYLOAD],
            })
    }

    fn payload(&self, case: usize) -> Option<&RecordField> {
        self.layout.fields.get(*self.payloads.get(case)?)
    }
}

enum NativeSum<'a> {
    Optional {
        mir: TypeHandle,
        inner: TypeHandle,
        missing: Absent,
    },
    Enum,
    Variant(TypedHandle<perry_mir::VariantType>),
    Tagged(TaggedRecord<'a>),
}

impl NativeSum<'_> {
    fn payload(
        &self,
        ctx: &Context,
        case: usize,
        name: &str,
        abi: &AbiType,
    ) -> Result<NativePayload> {
        let (mir, slot) = match self {
            Self::Optional { inner, .. } => (*inner, None),
            Self::Tagged(record) => {
                let field = record
                    .payload(case)
                    .ok_or_else(|| diag!(codes::CONTRACT_MISMATCH, "result payload is missing"))?;
                let mir = if matches!(abi.kind, AbiKind::Sum(SumLayout::Option(_))) {
                    field.ty
                } else {
                    present_type(ctx, field.ty)
                };
                (mir, Some((field.offset, field.ty)))
            }
            Self::Variant(variant) => {
                let field =
                    variant.deref(ctx).case(name).flatten().ok_or_else(|| {
                        diag!(codes::CONTRACT_MISMATCH, "variant payload is missing")
                    })?;
                (field, Some((perry_abi::layout::variant::VALUE, field)))
            }
            Self::Enum => bail_internal!("enum has no payload"),
        };
        Ok(NativePayload { mir, slot })
    }
}

impl<'e> FunctionLowering<'_, 'e> {
    /// Thrown scalars are checked against the declared WIT error payload before lowering.
    pub(super) fn completion_error(
        &mut self,
        ctx: &mut Context,
        result: &AbiType,
        exception: Value,
    ) -> Result<Option<(TypeHandle, Value)>> {
        use perry_abi::layout::exception as exception_layout;
        let Some([_, err]) = result.result_payloads() else {
            bail_internal!("completion requires a WIT result");
        };
        let Some(err) = err else {
            return Ok(None);
        };
        if matches!(err.kind, AbiKind::Record(_)) {
            ensure_diag!(
                err.is_error_record(),
                codes::CONTRACT_MISMATCH,
                "completion-style Error objects require a {{name: string, message: string}} WIT error; return an explicit tagged result for {err:?}"
            );
            let statuses = self.i32_const(ctx, exception_layout::ERRORS as i32);
            let matches = self.exception_in(ctx, exception, statuses);
            self.free_task_and_trap_unless(ctx, matches);
            let record = self.state.record_layouts.completion_error;
            let (name, message) = if self.state.error_views {
                let name = self.runtime(ctx, Runtime::StdExceptionName, vec![exception]);
                let message = self.runtime(ctx, Runtime::StdExceptionMessage, vec![exception]);
                // A name or message that reflection made another value than a string fails here.
                let status = self.runtime(ctx, Runtime::Status, vec![]);
                let read = self.num(ctx, NumOpcode::I32Eqz, vec![status]);
                self.free_task_and_trap_unless(ctx, read);
                (name, message)
            } else {
                let name = self.runtime(ctx, Runtime::StdExceptionNamePlain, vec![exception]);
                let message = self.runtime(ctx, Runtime::ExceptionMessageOf, vec![exception]);
                (name, message)
            };
            let layout = self.state.record_layouts.get(ctx, record)?;
            let fields = [("name", name), ("message", message)]
                .into_iter()
                .map(|(key, value)| Ok((layout.field(ctx, key)?, value)))
                .collect::<Result<_>>()?;
            let value = self.build_record(ctx, layout, fields)?;
            return Ok(Some((record.into(), value)));
        }
        let (expected, mir, kind) = match &err.kind {
            AbiKind::String | AbiKind::Sum(SumLayout::Enum(..)) => (
                exception_layout::TAG_STRING,
                perry_mir::StringType::get(ctx).into(),
                MemKind::I32,
            ),
            AbiKind::Scalar(Scalar::Integer(Integer::I64 | Integer::U64)) => (
                exception_layout::TAG_BIGINT,
                perry_mir::BigIntType::get(ctx).into(),
                MemKind::I32,
            ),
            AbiKind::Scalar(Scalar::Bool) => (
                exception_layout::TAG_BOOLEAN,
                IntegerType::get(ctx, 1, Signedness::Signless).into(),
                MemKind::I32,
            ),
            _ if err.is_scalar() => (
                exception_layout::TAG_NUMBER,
                FP64Type::get(ctx).into(),
                MemKind::F64,
            ),
            _ => bail_diag!(
                codes::CONTRACT_MISMATCH,
                "completion-style throws require a scalar WIT error; return an explicit tagged result for {err:?}"
            ),
        };
        let tag = self.load(ctx, MemKind::I32, exception, exception_layout::TAG);
        let expected = self.i32_const(ctx, expected as i32);
        let matches = self.num(ctx, NumOpcode::I32Eq, vec![tag, expected]);
        self.free_task_and_trap_unless(ctx, matches);
        let value = self.load(ctx, kind, exception, exception_layout::VALUE);
        Ok(Some((mir, value)))
    }
    pub(super) fn sum_switch<'a>(
        &mut self,
        ctx: &mut Context,
        tag: Value,
        cases: impl Iterator<Item = IndexedCase<'a>>,
        results: Vec<TypeHandle>,
        mut case: impl FnMut(
            &mut Self,
            &mut Context,
            usize,
            (&'a str, Option<&'a AbiField>),
        ) -> Result<Vec<Value>>,
    ) -> Result<Vec<Value>> {
        let join = self.new_block(ctx, results);
        for (index, payload) in cases {
            let discriminant = self.i32_const(ctx, index as i32);
            let matches = self.num(ctx, NumOpcode::I32Eq, vec![tag, discriminant]);
            let next = self.enter_if(ctx, matches);
            let values = case(self, ctx, index, payload)?;
            self.br(ctx, join, values);
            self.block = next;
        }
        self.trap(ctx);
        self.block = join;
        Ok(join.deref(ctx).arguments().collect())
    }

    fn native_sum(
        &mut self,
        ctx: &Context,
        wit: &SumLayout,
        mir: TypeHandle,
    ) -> Result<NativeSum<'e>> {
        Ok(match wit {
            SumLayout::Option(_) => {
                let (inner, states) = optional_parts(ctx, mir).ok_or_else(|| {
                    diag!(
                        codes::CONTRACT_MISMATCH,
                        "WIT option needs a nullable TypeScript value"
                    )
                })?;
                NativeSum::Optional {
                    mir,
                    inner,
                    missing: states.prefer_null(),
                }
            }
            SumLayout::Enum(..) => {
                ensure_diag!(
                    mir.deref(ctx).is::<perry_mir::StringType>(),
                    codes::CONTRACT_MISMATCH,
                    "WIT enum needs a string literal union"
                );
                NativeSum::Enum
            }
            SumLayout::Result(_) if mir.deref(ctx).is::<RecordType>() => NativeSum::Tagged(
                TaggedRecord::result(ctx, self.boundary_record(ctx, mir, "record needs")?)
                    .ok_or_else(|| {
                        diag!(codes::CONTRACT_MISMATCH, "result ok field must be boolean")
                    })?,
            ),
            SumLayout::Variant(..)
                if mir.deref(ctx).is::<RecordType>()
                    && wit.cases().count() == 1
                    && let layout = self.boundary_record(ctx, mir, "record needs")?
                    && let Some(record) = TaggedRecord::only_case(ctx, layout) =>
            {
                NativeSum::Tagged(record)
            }
            SumLayout::Variant(..) | SumLayout::Result(_) => {
                NativeSum::Variant(perry_mir::typed(ctx, mir).ok_or_else(|| {
                    diag!(
                        codes::CONTRACT_MISMATCH,
                        "variant needs a closed tagged union"
                    )
                })?)
            }
        })
    }

    pub(super) fn tag_slot(&mut self, ctx: &mut Context, wit: &SumLayout, tag: Value) -> Value {
        let texts: Vec<_> = wit
            .cases()
            .map(|(name, _)| self.state.data.string(name))
            .collect();
        let count = self.i32_const(ctx, texts.len() as i32);
        let valid = self.num(ctx, NumOpcode::I32LtU, vec![tag, count]);
        self.trap_unless(ctx, valid);
        let table = self.state.data.words(texts);
        let table = self.i32_const(ctx, table as i32);
        let two = self.i32_const(ctx, 2);
        let index = self.num(ctx, NumOpcode::I32Shl, vec![tag, two]);
        self.num(ctx, NumOpcode::I32Add, vec![table, index])
    }

    fn lift_case(
        &mut self,
        ctx: &mut Context,
        sum: &NativeSum<'_>,
        (case, tag): (usize, &str),
        payload: Option<(TypeHandle, Value)>,
    ) -> Result<Value> {
        match sum {
            NativeSum::Variant(_) => self.variant_new(ctx, tag, payload),
            NativeSum::Enum => bail_internal!("enums lift directly from the tag table"),
            NativeSum::Optional { mir, missing, .. } => match payload {
                Some((_, value)) => Ok(value),
                None => self.absent_value(ctx, *mir, *missing),
            },
            NativeSum::Tagged(record) => {
                let layout = record.layout;
                let mut values = Vec::with_capacity(layout.fields.len());
                for (name, field) in &layout.fields {
                    let value = if field.index == record.tag.index {
                        let tag = match repr(ctx, field.ty)? {
                            Repr::Bool => i32::from(case == 0),
                            _ => self.state.data.string(tag) as i32,
                        };
                        self.i32_const(ctx, tag)
                    } else if record.payloads.get(case) == Some(&name.as_str()) {
                        payload
                            .ok_or_else(|| {
                                diag!(
                                    codes::CONTRACT_MISMATCH,
                                    "payload-free result has an unexpected {name} field"
                                )
                            })?
                            .1
                    } else {
                        ensure_diag!(
                            perry_mir::admits_undefined(ctx, field.ty),
                            codes::CONTRACT_MISMATCH,
                            "inactive result field {name} must admit undefined"
                        );
                        self.undefined(ctx, field.ty)?
                    };
                    values.push((*field, value));
                }
                self.build_record(ctx, layout, values)
            }
        }
    }

    pub(super) fn coerce_slots(
        &mut self,
        ctx: &mut Context,
        values: &mut [Value],
        to: &[WasmType],
    ) -> Result<()> {
        ensure_internal!(values.len() <= to.len(), "invalid joined payload layout");
        for (value, &ty) in values.iter_mut().zip(to) {
            *value = self.repack_bits(ctx, *value, flat_type(ctx, ty));
        }
        Ok(())
    }

    pub(super) fn lift_sum(
        &mut self,
        ctx: &mut Context,
        ty: &AbiType,
        wit: &SumLayout,
        mir: TypeHandle,
        source: Canonical<&mut &[Value]>,
    ) -> Result<Value> {
        if let Some(call) = self.shared_sum_read(ctx, ty, wit, &source, SumRead::Lift(mir))? {
            return Ok(self.result(ctx, call.get_operation()));
        }
        self.lift_sum_inline(ctx, ty, wit, mir, source)
    }

    pub(super) fn shared_sum_read(
        &mut self,
        ctx: &mut Context,
        abi: &AbiType,
        sum: &SumLayout,
        source: &Canonical<&mut &[Value]>,
        read: SumRead,
    ) -> Result<Option<CallOp>> {
        let Canonical::Memory(base, offset) = *source else {
            return Ok(None);
        };
        if sum.case_count() <= 4 {
            return Ok(None);
        }
        let (action, result) = match read {
            SumRead::Lift(mir) => ("lift", vec![wasm_type(ctx, mir)?]),
            SumRead::Discard(_) => ("discard", vec![]),
        };
        let readers = &mut self.state.sum_readers;
        let existing = readers
            .iter()
            .position(|(ty, use_)| ty == abi && *use_ == read);
        let id = existing.unwrap_or(readers.len());
        let name = identifier(&format!("perry_{action}_sum_{id}"));
        if existing.is_none() {
            readers.push((abi.clone(), read));
            let ty = FunctionType::get(ctx, vec![i32_type(ctx)], result.clone());
            let function = FuncOp::new(ctx, name.clone(), ty);
            let addr = function.get_entry_block(ctx).deref(ctx).get_argument(0);
            let mut sub = FunctionLowering::glue(self.state, ctx, &function);
            let source = Canonical::Memory(addr, 0);
            let output = match read {
                SumRead::Lift(mir) => vec![sub.lift_sum_inline(ctx, abi, sum, mir, source)?],
                SumRead::Discard(buffers) => {
                    sub.discard_inline(ctx, abi, source, buffers)?;
                    vec![]
                }
            };
            sub.finish(ctx, output);
        }
        let addr = if offset == 0 {
            base
        } else {
            let off = self.i32_const(ctx, offset as i32);
            self.num(ctx, NumOpcode::I32Add, vec![base, off])
        };
        Ok(Some(CallOp::new(ctx, name, vec![addr], result)))
    }

    fn lift_sum_inline(
        &mut self,
        ctx: &mut Context,
        ty: &AbiType,
        wit: &SumLayout,
        mir: TypeHandle,
        mut source: Canonical<&mut &[Value]>,
    ) -> Result<Value> {
        let sum = self.native_sum(ctx, wit, mir)?;
        let tag = source.read(self, ctx, wit.discriminant()?, 0)?;
        if matches!(sum, NativeSum::Enum) {
            let slot = self.tag_slot(ctx, wit, tag);
            return Ok(self.load(ctx, MemKind::I32, slot, 0));
        }
        let source = source.sum_payload(ty)?;
        let mut slots = Vec::new();
        let result = wasm_type(ctx, mir)?;
        let [value] = exactly(self.sum_switch(
            ctx,
            tag,
            wit.cases().enumerate(),
            vec![result],
            |b, ctx, case, (name, abi)| {
                let payload = if let Some(abi) = abi {
                    let lift_mir = sum.payload(ctx, case, name, &abi.ty)?.mir;
                    let dead_payload = !b.state.opaque_records.contains(&mir)
                        && !abi.ty.has_handles()
                        && matches!(&sum, NativeSum::Tagged(record) if record.payloads.get(case).is_some_and(|field| {
                            !b.state
                                .read_record_fields
                                .contains(&(mir, (*field).to_owned()))
                        }));
                    let mut payload = source.case(b, ctx, abi, &mut slots)?;
                    let payload_source = payload.cursor();
                    let value = if dead_payload {
                        b.discard_imported(ctx, &abi.ty, payload_source)?;
                        b.zero(ctx, wasm_type(ctx, lift_mir)?)
                    } else {
                        b.lift_abi(ctx, &abi.ty, lift_mir, payload_source)?
                    };
                    Some((lift_mir, value))
                } else {
                    None
                };
                Ok(vec![b.lift_case(ctx, &sum, (case, name), payload)?])
            },
        )?)?;
        Ok(value)
    }

    fn sum_tag(
        &mut self,
        ctx: &mut Context,
        wit: &SumLayout,
        sum: &NativeSum<'_>,
        value: Value,
    ) -> Result<Value> {
        Ok(match sum {
            NativeSum::Optional { mir, .. } => {
                let absent = self.absence_test(ctx, value, *mir, Absence::Both)?;
                self.num(ctx, NumOpcode::I32Eqz, vec![absent])
            }
            NativeSum::Tagged(TaggedRecord { payloads: [_], .. }) => self.i32_const(ctx, 0),
            NativeSum::Tagged(record) => {
                let ok = self.load(ctx, MemKind::I32, value, record.tag.offset);
                self.num(ctx, NumOpcode::I32Eqz, vec![ok])
            }
            NativeSum::Variant(_) | NativeSum::Enum => {
                let names = wit.cases().map(|(name, _)| name).enumerate();
                if let NativeSum::Variant(variant) = sum {
                    let live: Vec<_> = names
                        .filter(|(_, name)| variant.deref(ctx).case(name).is_some())
                        .collect();
                    let tag = self.load(ctx, MemKind::I32, value, perry_abi::layout::variant::TAG);
                    self.case_index(ctx, live.into_iter(), Tag::Interned(tag))
                } else {
                    self.case_index(ctx, names, Tag::Text(value))
                }
            }
        })
    }

    fn read_native_payload(
        &mut self,
        ctx: &mut Context,
        payload: NativePayload,
        value: Value,
    ) -> Result<(TypeHandle, Value)> {
        let Some((offset, field)) = payload.slot else {
            return Ok((payload.mir, value));
        };
        let value = self.load_slot_value(ctx, value, offset, field)?;
        if payload.mir != field {
            let absent = self.absence_test(ctx, value, field, Absence::Both)?;
            self.trap_if(ctx, absent);
        }
        Ok((payload.mir, value))
    }

    pub(super) fn lower_sum(
        &mut self,
        ctx: &mut Context,
        ty: &AbiType,
        wit: &SumLayout,
        source: BoundaryValue,
        target: Canonical<&mut Vec<Value>>,
    ) -> Result<()> {
        let layout = if matches!(target, Canonical::Memory(..)) {
            &[][..]
        } else {
            ty.direct()?
        };
        let source = match source {
            BoundaryValue::Native(mir, value) => {
                BoundaryValue::Native(self.native_sum(ctx, wit, mir)?, value)
            }
            BoundaryValue::Returned(payload) => BoundaryValue::Returned(payload),
            BoundaryValue::Thrown(payload) => BoundaryValue::Thrown(payload),
        };
        let write_case = |b: &mut Self,
                          ctx: &mut Context,
                          case,
                          (name, payload_abi): (&str, Option<&AbiField>)| {
            let mut out = Vec::new();
            let mut destination = match target {
                Canonical::Memory(address, offset) => Canonical::Memory(address, offset),
                _ => Canonical::Flat(&mut out),
            };
            let tag = b.i32_const(ctx, case as i32);
            destination.write(b, ctx, wit.discriminant()?, 0, tag);
            if let Some(payload_abi) = payload_abi {
                let (mir, value) = match source {
                    BoundaryValue::Returned(payload) | BoundaryValue::Thrown(payload) => payload
                        .ok_or_else(|| {
                            diag!(
                                codes::CONTRACT_MISMATCH,
                                "WIT result payload requires a return value"
                            )
                        })?,
                    BoundaryValue::Native(ref sum, value) => {
                        let payload = sum.payload(ctx, case, name, &payload_abi.ty)?;
                        b.read_native_payload(ctx, payload, value)?
                    }
                };
                if !mir.deref(ctx).is::<perry_mir::NeverType>() {
                    b.lower_abi(
                        ctx,
                        &payload_abi.ty,
                        BoundaryValue::Native(mir, value),
                        destination.at(payload_abi.offset),
                    )?;
                    if let Canonical::Flat(values) = destination {
                        let payload = values
                            .get_mut(1..)
                            .ok_or_else(|| internal!("sum value has no discriminant"))?;
                        b.coerce_slots(ctx, payload, ty.payload_slots()?)?;
                    }
                }
            }
            for slot in layout
                .get(out.len()..)
                .ok_or_else(|| internal!("sum exceeds flat layout"))?
            {
                out.push(b.zero(ctx, flat_type(ctx, *slot)));
            }
            Ok(out)
        };
        let out = match (&source, wit) {
            (BoundaryValue::Returned(_), SumLayout::Result([ok, _])) => {
                write_case(self, ctx, 0, ("ok", ok.as_ref()))?
            }
            (BoundaryValue::Thrown(_), SumLayout::Result([_, err])) => {
                write_case(self, ctx, 1, ("err", err.as_ref()))?
            }
            (BoundaryValue::Returned(_) | BoundaryValue::Thrown(_), _) => {
                bail_internal!("completion requires a WIT result")
            }
            (BoundaryValue::Native(sum, value), _) => {
                let tag = self.sum_tag(ctx, wit, sum, *value)?;
                let results = layout.iter().map(|ty| flat_type(ctx, *ty)).collect();
                let live_cases: Vec<IndexedCase> = wit
                    .cases()
                    .enumerate()
                    .filter(|(index, (name, abi))| match sum {
                        NativeSum::Variant(variant) => variant.deref(ctx).case(name).is_some(),
                        NativeSum::Tagged(record) => {
                            abi.is_none() || record.payload(*index).is_some()
                        }
                        NativeSum::Optional { .. } | NativeSum::Enum => true,
                    })
                    .collect();
                self.sum_switch(ctx, tag, live_cases.into_iter(), results, write_case)?
            }
        };
        if let Canonical::Flat(values) = target {
            values.extend(out);
        }
        Ok(())
    }
}
