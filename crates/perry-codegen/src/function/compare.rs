//! Equality across union carriers.
use crate::{
    emit::{Body, runtime::Runtime},
    repr::{Repr, i32_type, repr},
    value::{numeric, sentinel, strings, variants, variants::member_head},
};
use perry_abi::layout::descriptor;
use perry_mir::{Absence, CompareKind, PlironResultExt as _, StringType};
use perry_wit_diagnostics::{Diagnostic, Result, bail_unsupported, ensure_internal};
use pliron::{context::Ptr, operation::Operation, r#type::TypeHandle, value::Value};
use pliron_wasm::attrs::NumOpcode;

pub(crate) fn compare_payload(
    body: &mut Body<'_, '_>,
    ty: TypeHandle,
    kind: CompareKind,
    [a, b]: [Value; 2],
    op: Option<Ptr<Operation>>,
) -> Result<Value> {
    let inner = perry_mir::present_type(body.ctx, ty);
    let string = inner.deref(body.ctx).is::<StringType>();
    let union = inner.deref(body.ctx).is::<perry_mir::ValueUnionType>();
    if string
        && inner == ty
        && let Some(op) = op
        && let Some(literal) = strings::string_literal_comparison(body, op, [a, b], kind)
    {
        return Ok(literal);
    }
    let equal = if string && inner == ty && kind.is_equality() && op.is_some() {
        strings::string_equality(body, a, b)
    } else if inner != ty && repr(body.ctx, inner)? == Repr::F64 {
        ensure_internal!(
            kind.is_equality(),
            "ordered comparison {kind:?} on optional number"
        );
        // Only sentinel NaNs compare equal to themselves.
        let bits_a = body.num(NumOpcode::I64ReinterpretF64, vec![a]);
        let bits_b = body.num(NumOpcode::I64ReinterpretF64, vec![b]);
        let same = body.num(NumOpcode::I64Eq, vec![bits_a, bits_b]);
        let absent = sentinel::absence_test(body, a, ty, Absence::Both)?;
        let sentinel = body.num(NumOpcode::I32And, vec![same, absent]);
        let numeric = body.num(NumOpcode::F64Eq, vec![a, b]);
        body.num(NumOpcode::I32Or, vec![sentinel, numeric])
    } else if union || string || inner.deref(body.ctx).is::<perry_mir::BigIntType>() {
        let join = if inner != ty {
            ensure_internal!(
                kind.is_equality(),
                "ordered comparison {kind:?} on optional reference"
            );
            let left = sentinel::absence_test(body, a, ty, Absence::Both)?;
            let right = sentinel::absence_test(body, b, ty, Absence::Both)?;
            let either = body.num(NumOpcode::I32Or, vec![left, right]);
            let bits = [a, b].map(|value| body.slot_bits(value));
            let same = body.num(NumOpcode::I64Eq, bits.to_vec());
            let i32 = i32_type(body.ctx);
            let join = body.new_block(vec![i32]);
            body.br_if(either, (join, vec![same]));
            Some(join)
        } else {
            None
        };
        let equal = if union {
            if !kind.is_equality() {
                bail_unsupported!("narrow the value union before ordered comparisons");
            }
            value_union_equal(body, inner, [a, b])?
        } else {
            let runtime = if string {
                Runtime::StringCompare
            } else {
                Runtime::StdBigintCompare
            };
            let order = body.runtime(runtime, vec![a, b]);
            if !kind.is_equality() {
                let zero = body.i32_const(0);
                return Ok(numeric::compare_orders(body, kind, [order, zero]));
            }
            body.num(NumOpcode::I32Eqz, vec![order])
        };
        join.map_or(equal, |join| body.join_value(join, equal))
    } else {
        return numeric::scalar_comparison(body, kind, ty, a, b);
    };
    Ok(if kind == CompareKind::Ne {
        body.num(NumOpcode::I32Eqz, vec![equal])
    } else {
        equal
    })
}

fn value_union_equal(body: &mut Body<'_, '_>, ty: TypeHandle, unions: [Value; 2]) -> Result<Value> {
    let i32 = i32_type(body.ctx);
    let done = body.new_block(vec![i32]);
    let heads = unions.map(|union| variants::union_head(body, union));
    let words = unions.map(|union| body.slot_bits(union));
    let mut identical = body.num(NumOpcode::I64Eq, words.to_vec());
    for (_, member) in perry_mir::variant_cases(body.ctx, ty).to_diag(body.ctx)? {
        let member = member.ok_or_else(|| Diagnostic::internal("union member without a type"))?;
        let head = member_head(body.ctx, member)?;
        if head == descriptor::NUMBER_HEAD {
            let boxed = variants::holds_member(body, heads[0], head);
            let boxed = body.num(NumOpcode::I32Eqz, vec![boxed]);
            let same = body.num(NumOpcode::I32And, vec![identical, boxed]);
            let numeric = body.num(NumOpcode::F64Eq, unions.to_vec());
            identical = body.num(NumOpcode::I32Or, vec![same, numeric]);
        } else if member.deref(body.ctx).is::<perry_mir::StringType>()
            || member.deref(body.ctx).is::<perry_mir::BigIntType>()
        {
            let [left, right] = heads.map(|value| variants::holds_member(body, value, head));
            let both = body.num(NumOpcode::I32And, vec![left, right]);
            let next = body.enter_if(both);
            let values = unions.map(|union| body.traced_reference(union));
            let equal = compare_payload(body, member, CompareKind::Eq, values, None)?;
            body.br(done, vec![equal]);
            body.block = next;
        }
    }
    Ok(body.join_value(done, identical))
}
