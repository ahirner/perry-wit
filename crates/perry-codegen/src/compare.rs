//! Equality and ordering by the active payload.
use crate::{
    body::Body,
    repr::{Repr, i32_type, repr, slot_kind},
    runtime::Runtime,
};
use perry_abi::layout::variant;
use perry_mir::{Absence, CompareKind, PlironResultExt as _, StringType};
use perry_wit_diagnostics::{Diagnostic, Result, bail_unsupported, ensure_internal};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::TypeHandle,
    value::Value,
};
use pliron_wasm::attrs::{MemKind, NumOpcode};

pub(crate) fn compare_payload(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    kind: CompareKind,
    [a, b]: [Value; 2],
    op: Option<Ptr<Operation>>,
) -> Result<Value> {
    let inner = perry_mir::present_type(ctx, ty);
    let string = inner.deref(ctx).is::<StringType>();
    let union = inner.deref(ctx).is::<perry_mir::ValueUnionType>();
    if string
        && inner == ty
        && let Some(op) = op
        && let Some(literal) =
            crate::strings::string_literal_comparison(&mut body.cursor, ctx, op, &[a, b], kind)
    {
        return Ok(literal);
    }
    let equal = if string && inner == ty && kind.is_equality() && op.is_some() {
        crate::strings::string_equality(body, ctx, a, b)
    } else if inner != ty && repr(ctx, inner)? == Repr::F64 {
        ensure_internal!(
            kind.is_equality(),
            "ordered comparison {kind:?} on optional number"
        );
        // Only sentinel NaNs compare equal to themselves.
        let bits_a = body.cursor.num(ctx, NumOpcode::I64ReinterpretF64, vec![a]);
        let bits_b = body.cursor.num(ctx, NumOpcode::I64ReinterpretF64, vec![b]);
        let same = body.cursor.num(ctx, NumOpcode::I64Eq, vec![bits_a, bits_b]);
        let absent = crate::sentinel::absence_test(&mut body.cursor, ctx, a, ty, Absence::Both)?;
        let sentinel = body.cursor.num(ctx, NumOpcode::I32And, vec![same, absent]);
        let numeric = body.cursor.num(ctx, NumOpcode::F64Eq, vec![a, b]);
        body.cursor
            .num(ctx, NumOpcode::I32Or, vec![sentinel, numeric])
    } else if union || string || inner.deref(ctx).is::<perry_mir::BigIntType>() {
        let join = if inner != ty {
            ensure_internal!(
                kind.is_equality(),
                "ordered comparison {kind:?} on optional reference"
            );
            let left = crate::sentinel::absence_test(&mut body.cursor, ctx, a, ty, Absence::Both)?;
            let right = crate::sentinel::absence_test(&mut body.cursor, ctx, b, ty, Absence::Both)?;
            let either = body.cursor.num(ctx, NumOpcode::I32Or, vec![left, right]);
            let same = body.cursor.num(ctx, NumOpcode::I32Eq, vec![a, b]);
            let i32 = i32_type(ctx);
            let join = body.cursor.new_block(ctx, vec![i32]);
            body.cursor.br_if(ctx, either, (join, vec![same]));
            Some(join)
        } else {
            None
        };
        let equal = if union {
            if !kind.is_equality() {
                bail_unsupported!("narrow the value union before ordered comparisons");
            }
            value_union_equal(body, ctx, inner, a, b)?
        } else {
            let runtime = if string {
                Runtime::StringCompare
            } else {
                Runtime::StdBigintCompare
            };
            let order = body.runtime(ctx, runtime, vec![a, b]);
            if !kind.is_equality() {
                return Ok(crate::numeric::compare_order(
                    &mut body.cursor,
                    ctx,
                    kind,
                    order,
                    false,
                ));
            }
            body.cursor.num(ctx, NumOpcode::I32Eqz, vec![order])
        };
        join.map_or(equal, |join| body.cursor.join_value(ctx, join, equal))
    } else {
        return crate::numeric::scalar_comparison(&mut body.cursor, ctx, kind, ty, a, b);
    };
    Ok(if kind == CompareKind::Ne {
        body.cursor.num(ctx, NumOpcode::I32Eqz, vec![equal])
    } else {
        equal
    })
}

fn value_union_equal(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    ty: TypeHandle,
    a: Value,
    b: Value,
) -> Result<Value> {
    let result_type = i32_type(ctx);
    let done = body.cursor.new_block(ctx, vec![result_type]);
    let tag_a = body.cursor.load(ctx, MemKind::I32, a, variant::TAG);
    let tag_b = body.cursor.load(ctx, MemKind::I32, b, variant::TAG);
    let same_tag = body.cursor.num(ctx, NumOpcode::I32Eq, vec![tag_a, tag_b]);
    let no = body.cursor.i32_const(ctx, 0);
    body.cursor.br_unless(ctx, same_tag, (done, vec![no]));
    let cases = perry_mir::variant_cases(ctx, ty).to_diag(ctx)?;
    for (index, (tag, payload)) in cases.iter().enumerate() {
        let payload =
            payload.ok_or_else(|| Diagnostic::internal("value union without a payload"))?;
        let next = (index + 1 < cases.len()).then(|| {
            let tag = body.state.data.string(tag);
            let tag = body.cursor.i32_const(ctx, tag as i32);
            let matches = body.cursor.num(ctx, NumOpcode::I32Eq, vec![tag_a, tag]);
            body.cursor.enter_if(ctx, matches)
        });
        let kind = slot_kind(ctx, payload)?;
        let values = [a, b].map(|v| body.cursor.load(ctx, kind, v, variant::VALUE));
        let equal = compare_payload(body, ctx, payload, CompareKind::Eq, values, None)?;
        body.cursor.br(ctx, done, vec![equal]);
        if let Some(next) = next {
            body.cursor.block = next;
        }
    }
    body.cursor.block = done;
    Ok(done.deref(ctx).get_argument(0))
}
