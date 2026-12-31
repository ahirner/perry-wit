//! Canonical discriminants and payloads for closed WIT sums.
use super::*;
use crate::value::{exceptions, sentinel, slots, variants, variants::Tag};
use perry_mir::{Absence, Absent, optional_parts, present_type};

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

pub(super) struct NativePayload {
    pub(super) mir: TypeHandle,
    pub(super) slot: Option<(u32, TypeHandle)>,
}

pub(super) struct TaggedRecord<'a> {
    pub(super) layout: &'a RecordLayout,
    pub(super) tag: RecordField,
    pub(super) payloads: &'static [&'static str],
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

    pub(super) fn payload(&self, case: usize) -> Option<&RecordField> {
        self.layout.fields.get(*self.payloads.get(case)?)
    }
}

pub(super) enum NativeSum<'a> {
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
    pub(super) fn payload(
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

/// Thrown scalars are checked against the declared WIT error payload before lowering.
pub(super) fn completion_error(
    body: &mut Body<'_, '_>,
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
        let statuses = body.i32_const(exception_layout::ERRORS as i32);
        let matches = exceptions::exception_in(body, exception, statuses);
        free_task_and_trap_unless(body, matches);
        let record = body.state.record_layouts.completion_error;
        let (name, message) = if body.state.error_views {
            let name = body.runtime(Runtime::StdExceptionName, vec![exception]);
            let message = body.runtime(Runtime::StdExceptionMessage, vec![exception]);
            // A name or message that reflection made another value than a string fails here.
            let status = body.runtime(Runtime::Status, vec![]);
            let read = body.num(NumOpcode::I32Eqz, vec![status]);
            free_task_and_trap_unless(body, read);
            (name, message)
        } else {
            let name = body.runtime(Runtime::StdExceptionNamePlain, vec![exception]);
            let message = body.runtime(Runtime::ExceptionMessage, vec![exception]);
            (name, message)
        };
        let layout = body.state.record_layouts.get(body.ctx, record)?;
        let fields = [("name", name), ("message", message)]
            .into_iter()
            .map(|(key, value)| Ok((layout.field(body.ctx, key)?, value)))
            .collect::<Result<_>>()?;
        let value = build_record(body, layout, fields)?;
        return Ok(Some((record.into(), value)));
    }
    let (expected, mir, kind) = match &err.kind {
        AbiKind::String | AbiKind::Sum(SumLayout::Enum(..)) => (
            exception_layout::TAG_STRING,
            perry_mir::StringType::get(body.ctx).into(),
            MemKind::I32,
        ),
        AbiKind::Scalar(Scalar::Integer(Integer::I64 | Integer::U64)) => (
            exception_layout::TAG_BIGINT,
            perry_mir::BigIntType::get(body.ctx).into(),
            MemKind::I32,
        ),
        AbiKind::Scalar(Scalar::Bool) => (
            exception_layout::TAG_BOOLEAN,
            IntegerType::get(body.ctx, 1, Signedness::Signless).into(),
            MemKind::I32,
        ),
        _ if err.is_scalar() => (
            exception_layout::TAG_NUMBER,
            FP64Type::get(body.ctx).into(),
            MemKind::F64,
        ),
        _ => bail_diag!(
            codes::CONTRACT_MISMATCH,
            "completion-style throws require a scalar WIT error; return an explicit tagged result for {err:?}"
        ),
    };
    let tag = body.load(MemKind::I32, exception, exception_layout::TAG);
    let expected = body.i32_const(expected as i32);
    let matches = body.num(NumOpcode::I32Eq, vec![tag, expected]);
    free_task_and_trap_unless(body, matches);
    let value = body.load(kind, exception, exception_layout::VALUE);
    Ok(Some((mir, value)))
}

pub(super) fn sum_switch<'s, 'e, 'a>(
    body: &mut Body<'s, 'e>,
    tag: Value,
    cases: impl Iterator<Item = IndexedCase<'a>>,
    results: Vec<TypeHandle>,
    mut case: impl FnMut(
        &mut Body<'s, 'e>,
        usize,
        (&'a str, Option<&'a AbiField>),
    ) -> Result<Vec<Value>>,
) -> Result<Vec<Value>> {
    let join = body.new_block(results);
    for (index, payload) in cases {
        let discriminant = body.i32_const(index as i32);
        let matches = body.num(NumOpcode::I32Eq, vec![tag, discriminant]);
        let next = body.enter_if(matches);
        let values = case(body, index, payload)?;
        body.br(join, values);
        body.block = next;
    }
    body.trap();
    body.block = join;
    Ok(join.deref(body.ctx).arguments().collect())
}

pub(super) fn native_sum<'e>(
    body: &mut Body<'_, 'e>,
    wit: &SumLayout,
    mir: TypeHandle,
) -> Result<NativeSum<'e>> {
    Ok(match wit {
        SumLayout::Option(_) => {
            let (inner, states) = optional_parts(body.ctx, mir).ok_or_else(|| {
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
                mir.deref(body.ctx).is::<perry_mir::StringType>(),
                codes::CONTRACT_MISMATCH,
                "WIT enum needs a string literal union"
            );
            NativeSum::Enum
        }
        SumLayout::Result(_) if mir.deref(body.ctx).is::<RecordType>() => NativeSum::Tagged(
            TaggedRecord::result(body.ctx, boundary_record(body, mir, "record needs")?)
                .ok_or_else(|| {
                    diag!(codes::CONTRACT_MISMATCH, "result ok field must be boolean")
                })?,
        ),
        SumLayout::Variant(..)
            if mir.deref(body.ctx).is::<RecordType>()
                && wit.cases().count() == 1
                && let layout = boundary_record(body, mir, "record needs")?
                && let Some(record) = TaggedRecord::only_case(body.ctx, layout) =>
        {
            NativeSum::Tagged(record)
        }
        SumLayout::Variant(..) | SumLayout::Result(_) => {
            NativeSum::Variant(perry_mir::typed(body.ctx, mir).ok_or_else(|| {
                diag!(
                    codes::CONTRACT_MISMATCH,
                    "variant needs a closed tagged union"
                )
            })?)
        }
    })
}

pub(super) fn tag_slot(body: &mut Body<'_, '_>, wit: &SumLayout, tag: Value) -> Value {
    let texts: Vec<_> = wit
        .cases()
        .map(|(name, _)| body.state.data.string(name))
        .collect();
    let count = body.i32_const(texts.len() as i32);
    let valid = body.num(NumOpcode::I32LtU, vec![tag, count]);
    trap_unless(body, valid);
    let table = body.state.data.words(texts);
    let table = body.i32_const(table as i32);
    let two = body.i32_const(2);
    let index = body.num(NumOpcode::I32Shl, vec![tag, two]);
    body.num(NumOpcode::I32Add, vec![table, index])
}

pub(super) fn sum_tag(
    body: &mut Body<'_, '_>,
    wit: &SumLayout,
    sum: &NativeSum<'_>,
    value: Value,
) -> Result<Value> {
    Ok(match sum {
        NativeSum::Optional { mir, .. } => {
            let absent = sentinel::absence_test(body, value, *mir, Absence::Both)?;
            body.num(NumOpcode::I32Eqz, vec![absent])
        }
        NativeSum::Tagged(TaggedRecord { payloads: [_], .. }) => body.i32_const(0),
        NativeSum::Tagged(record) => {
            let ok = body.load(MemKind::I32, value, record.tag.offset);
            body.num(NumOpcode::I32Eqz, vec![ok])
        }
        NativeSum::Variant(_) | NativeSum::Enum => {
            let names = wit.cases().map(|(name, _)| name).enumerate();
            if let NativeSum::Variant(variant) = sum {
                let live: Vec<_> = names
                    .filter(|(_, name)| variant.deref(body.ctx).case(name).is_some())
                    .collect();
                let tag = body.load(MemKind::I32, value, perry_abi::layout::variant::TAG);
                variants::case_index(body, live.into_iter(), Tag::Interned(tag))
            } else {
                variants::case_index(body, names, Tag::Text(value))
            }
        }
    })
}

pub(super) fn read_native_payload(
    body: &mut Body<'_, '_>,
    payload: NativePayload,
    value: Value,
) -> Result<(TypeHandle, Value)> {
    let Some((offset, field)) = payload.slot else {
        return Ok((payload.mir, value));
    };
    let value = slots::load_slot_value(body, value, offset, field)?;
    if payload.mir != field {
        let absent = sentinel::absence_test(body, value, field, Absence::Both)?;
        integers::trap_if(body, absent);
    }
    Ok((payload.mir, value))
}
