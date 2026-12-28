//! Canonical discriminants and payloads for closed WIT sums.
use super::*;
use crate::builder::Cursor;
use crate::variants::Tag;
use perry_mir::{Absence, Absent, optional_parts, present_type};

type CompletionPayload = Option<(TypeHandle, Carriers<Value>)>;

#[derive(Clone, Copy)]
pub(super) enum BoundaryValue<T = TypeHandle> {
    Native(T, Carriers<Value>),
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
    slot: Option<(u32, TypeHandle)>,
}

pub(super) struct TaggedResult<'a> {
    pub(super) layout: &'a RecordLayout,
    tag: RecordField,
}

impl<'a> TaggedResult<'a> {
    pub(super) fn of(ctx: &Context, layout: &'a RecordLayout) -> Option<Self> {
        let tag = *layout.fields.get(perry_mir::RESULT_TAG)?;
        (repr(ctx, tag.ty).ok()? == Repr::Bool).then_some(Self { tag, layout })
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
    Result(TaggedResult<'a>),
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
            Self::Result(layout) => {
                let field = perry_mir::RESULT_PAYLOADS
                    .get(case)
                    .and_then(|key| layout.layout.fields.get(*key))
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
pub(crate) fn completion_error(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    result: &AbiType,
    exception: Value,
) -> Result<Option<(TypeHandle, Carriers<Value>)>> {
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
        let statuses = body.cursor.i32_const(ctx, exception_layout::ERRORS as i32);
        let matches = crate::exceptions::exception_in(&mut body.cursor, ctx, exception, statuses);
        crate::boundary::trap_unless(body, ctx, matches, true);
        let record = body.state.record_layouts.completion_error;
        let (name, message) = if body.state.error_views {
            let name = body.runtime(ctx, Runtime::StdExceptionName, vec![exception]);
            let message = body.runtime(ctx, Runtime::StdExceptionMessage, vec![exception]);
            // A name or message that reflection made another value than a string fails here.
            let status = body.runtime(ctx, Runtime::Status, vec![]);
            let read = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![status]);
            crate::boundary::trap_unless(body, ctx, read, true);
            (name, message)
        } else {
            let name = body.runtime(ctx, Runtime::StdExceptionNamePlain, vec![exception]);
            let message = body.runtime(ctx, Runtime::ExceptionMessageOf, vec![exception]);
            (name, message)
        };
        let layout = body.state.record_layouts.get(ctx, record)?;
        let fields = [("name", name), ("message", message)]
            .into_iter()
            .map(|(key, value)| Ok((layout.field(ctx, key)?, value)))
            .collect::<Result<_>>()?;
        let value = crate::boundary::build_record(body, ctx, layout, fields)?;
        return Ok(Some((record.into(), Carriers::Scalar(value))));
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
    let tag = body
        .cursor
        .load(ctx, MemKind::I32, exception, exception_layout::TAG);
    let expected = body.cursor.i32_const(ctx, expected as i32);
    let matches = body.cursor.num(ctx, NumOpcode::I32Eq, vec![tag, expected]);
    crate::boundary::trap_unless(body, ctx, matches, true);
    let value = body
        .cursor
        .load(ctx, kind, exception, exception_layout::VALUE);
    Ok(Some((mir, Carriers::Scalar(value))))
}

pub(super) fn sum_switch<T>(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    tag: Value,
    cases: impl Iterator<Item = (usize, T)>,
    results: Vec<TypeHandle>,
    mut case: impl FnMut(&mut Body<'_, '_>, &mut Context, usize, T) -> Result<Vec<Value>>,
) -> Result<Vec<Value>> {
    let join = body.cursor.new_block(ctx, results);
    for (index, payload) in cases {
        let discriminant = body.cursor.i32_const(ctx, index as i32);
        let matches = body
            .cursor
            .num(ctx, NumOpcode::I32Eq, vec![tag, discriminant]);
        let next = body.cursor.enter_if(ctx, matches);
        let values = case(body, ctx, index, payload)?;
        body.cursor.br(ctx, join, values);
        body.cursor.block = next;
    }
    body.cursor.trap(ctx);
    body.cursor.block = join;
    Ok(join.deref(ctx).arguments().collect())
}

pub(super) fn native_sum<'e>(
    body: &mut Body<'_, 'e>,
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
        SumLayout::Result(_) if mir.deref(ctx).is::<RecordType>() => NativeSum::Result(
            TaggedResult::of(ctx, body.state.record_layouts.boundary_record(ctx, mir)?)
                .ok_or_else(|| {
                    diag!(codes::CONTRACT_MISMATCH, "result ok field must be boolean")
                })?,
        ),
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

pub(super) fn tag_slot(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    wit: &SumLayout,
    tag: Value,
) -> Value {
    let texts: Vec<_> = wit
        .cases()
        .map(|(name, _)| body.state.data.string(name))
        .collect();
    let count = body.cursor.i32_const(ctx, texts.len() as i32);
    let valid = body.cursor.num(ctx, NumOpcode::I32LtU, vec![tag, count]);
    crate::boundary::trap_unless(body, ctx, valid, false);
    let table = body.state.data.words(texts);
    let table = body.cursor.i32_const(ctx, table as i32);
    let two = body.cursor.i32_const(ctx, 2);
    let index = body.cursor.num(ctx, NumOpcode::I32Shl, vec![tag, two]);
    body.cursor.num(ctx, NumOpcode::I32Add, vec![table, index])
}

pub(super) fn lift_case(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    sum: &NativeSum<'_>,
    (case, name): (usize, &str),
    payload: Option<(TypeHandle, Value)>,
) -> Result<Value> {
    match sum {
        NativeSum::Variant(_) => crate::variants::variant_new(body, ctx, name, payload),
        NativeSum::Enum => unreachable!("enums lift directly from the tag table"),
        NativeSum::Optional { mir, missing, .. } => match payload {
            Some((_, value)) => Ok(value),
            None => crate::sentinel::absent_value(&mut body.cursor, ctx, *mir, *missing)?.scalar(),
        },
        NativeSum::Result(fields) => {
            let layout = fields.layout;
            let mut values = Vec::with_capacity(layout.fields.len());
            for (name, field) in &layout.fields {
                let value = if field.index == fields.tag.index {
                    body.cursor.i32_const(ctx, i32::from(case == 0))
                } else if perry_mir::RESULT_PAYLOADS.get(case) == Some(&name.as_str()) {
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
                    let field_lift = scalar_mir_type(ctx, field.ty);
                    crate::sentinel::undefined(&mut body.cursor, ctx, field_lift)?
                };
                values.push((*field, value));
            }
            crate::boundary::build_record(body, ctx, layout, values)
        }
    }
}

pub(super) fn sum_tag(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    wit: &SumLayout,
    sum: &NativeSum<'_>,
    value: Carriers<Value>,
) -> Result<Value> {
    Ok(match sum {
        NativeSum::Optional { mir, .. } => {
            let absent =
                crate::sentinel::absence_test(&mut body.cursor, ctx, value, *mir, Absence::Both)?;
            body.cursor.num(ctx, NumOpcode::I32Eqz, vec![absent])
        }
        NativeSum::Result(layout) => {
            let field = layout.tag;
            let ok = body
                .cursor
                .load(ctx, MemKind::I32, value.scalar()?, field.offset);
            body.cursor.num(ctx, NumOpcode::I32Eqz, vec![ok])
        }
        NativeSum::Variant(_) | NativeSum::Enum => {
            let names = wit.cases().map(|(name, _)| name).enumerate();
            let value = value.scalar()?;
            if let NativeSum::Variant(variant) = sum {
                let live: Vec<_> = names
                    .filter(|(_, name)| variant.deref(ctx).case(name).is_some())
                    .collect();
                let tag =
                    body.cursor
                        .load(ctx, MemKind::I32, value, perry_abi::layout::variant::TAG);
                crate::variants::case_index(body, ctx, live.into_iter(), Tag::Interned(tag))
            } else {
                crate::variants::case_index(body, ctx, names, Tag::Text(value))
            }
        }
    })
}

pub(super) fn read_native_payload(
    cursor: &mut Cursor,
    ctx: &mut Context,
    payload: NativePayload,
    value: Carriers<Value>,
) -> Result<(TypeHandle, Carriers<Value>)> {
    let Some((offset, field)) = payload.slot else {
        return Ok((payload.mir, value));
    };
    let value = crate::slots::load_slot_value(cursor, ctx, value.scalar()?, offset, field)?;
    if payload.mir != field {
        let absent = crate::sentinel::absence_test(cursor, ctx, value, field, Absence::Both)?;
        crate::boundary::integers::trap_if(cursor, ctx, absent);
    }
    Ok((payload.mir, value))
}
