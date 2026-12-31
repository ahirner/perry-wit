//! Equality across union carriers.
use crate::{
    emit::{Body, runtime::Runtime},
    repr::{Repr, i32_type, repr},
    value::{numeric, sentinel, strings, variants, variants::member_head},
};
use perry_abi::layout::descriptor;
use perry_mir::{Absence, CompareKind, PlironResultExt as _, StringType};
use perry_wit_diagnostics::{Diagnostic, Result, bail_unsupported, ensure_internal};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::TypeHandle,
    value::Value,
};
use pliron_wasm::attrs::NumOpcode;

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
        && let Some(literal) = strings::string_literal_comparison(body, ctx, op, [a, b], kind)
    {
        return Ok(literal);
    }
    let equal = if string && inner == ty && kind.is_equality() && op.is_some() {
        strings::string_equality(body, ctx, a, b)
    } else if inner != ty && repr(ctx, inner)? == Repr::F64 {
        ensure_internal!(
            kind.is_equality(),
            "ordered comparison {kind:?} on optional number"
        );
        // Only sentinel NaNs compare equal to themselves.
        let bits_a = body.cursor.num(ctx, NumOpcode::I64ReinterpretF64, vec![a]);
        let bits_b = body.cursor.num(ctx, NumOpcode::I64ReinterpretF64, vec![b]);
        let same = body.cursor.num(ctx, NumOpcode::I64Eq, vec![bits_a, bits_b]);
        let absent = sentinel::absence_test(body, ctx, a, ty, Absence::Both)?;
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
            let left = sentinel::absence_test(body, ctx, a, ty, Absence::Both)?;
            let right = sentinel::absence_test(body, ctx, b, ty, Absence::Both)?;
            let either = body.cursor.num(ctx, NumOpcode::I32Or, vec![left, right]);
            let bits = [a, b].map(|value| body.cursor.slot_bits(ctx, value));
            let same = body.cursor.num(ctx, NumOpcode::I64Eq, bits.to_vec());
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
            value_union_equal(body, ctx, inner, [a, b])?
        } else {
            let runtime = if string {
                Runtime::StringCompare
            } else {
                Runtime::StdBigintCompare
            };
            let order = body.runtime(ctx, runtime, vec![a, b]);
            if !kind.is_equality() {
                let zero = body.cursor.i32_const(ctx, 0);
                return Ok(numeric::compare_orders(body, ctx, kind, [order, zero]));
            }
            body.cursor.num(ctx, NumOpcode::I32Eqz, vec![order])
        };
        join.map_or(equal, |join| body.cursor.join_value(ctx, join, equal))
    } else {
        return numeric::scalar_comparison(body, ctx, kind, ty, a, b);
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
    unions: [Value; 2],
) -> Result<Value> {
    let i32 = i32_type(ctx);
    let done = body.cursor.new_block(ctx, vec![i32]);
    let heads = unions.map(|union| variants::union_head(body, ctx, union));
    let words = unions.map(|union| body.cursor.slot_bits(ctx, union));
    let mut identical = body.cursor.num(ctx, NumOpcode::I64Eq, words.to_vec());
    for (_, member) in perry_mir::variant_cases(ctx, ty).to_diag(ctx)? {
        let member = member.ok_or_else(|| Diagnostic::internal("union member without a type"))?;
        let head = member_head(ctx, member)?;
        if head == descriptor::NUMBER_HEAD {
            let boxed = variants::holds_member(body, ctx, heads[0], head);
            let boxed = body.cursor.num(ctx, NumOpcode::I32Eqz, vec![boxed]);
            let same = body
                .cursor
                .num(ctx, NumOpcode::I32And, vec![identical, boxed]);
            let numeric = body.cursor.num(ctx, NumOpcode::F64Eq, unions.to_vec());
            identical = body.cursor.num(ctx, NumOpcode::I32Or, vec![same, numeric]);
        } else if member.deref(ctx).is::<perry_mir::StringType>()
            || member.deref(ctx).is::<perry_mir::BigIntType>()
        {
            let [left, right] = heads.map(|value| variants::holds_member(body, ctx, value, head));
            let both = body.cursor.num(ctx, NumOpcode::I32And, vec![left, right]);
            let next = body.cursor.enter_if(ctx, both);
            let values = unions.map(|union| body.traced_reference(ctx, union));
            let equal = compare_payload(body, ctx, member, CompareKind::Eq, values, None)?;
            body.cursor.br(ctx, done, vec![equal]);
            body.cursor.block = next;
        }
    }
    Ok(body.cursor.join_value(ctx, done, identical))
}
