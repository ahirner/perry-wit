use pliron::builtin::ops::FuncOp;
use pliron::context::{Context, Ptr};
use pliron::irbuild::{
    inserter::{Inserter, OpInsertionPoint},
    listener::DummyListener,
    rewriter::{IRRewriter, Rewriter},
};
use pliron::op::Op;
use pliron::operation::Operation;
use pliron::pass::AnalysisManager;
use pliron::result::Result;
use pliron::r#type::{TypeHandle, Typed, TypedHandle};
use pliron::utils::table::{HMap, HSet};
use pliron::value::Value;

use crate::intrinsics::{Intrinsic, JsonStringifyOp, intrinsic_of};
use crate::optional::{UnwrapOp, absence, present_type};
use crate::types::RecordType;
use crate::{Absent, JsonSchema};
use perry_abi::layout::descriptor::{COPY_ELEMENT, COPY_FIELD, COPY_ROOT, Repr};

/// MIR pass that recognizes `JSON.parse<T>(JSON.stringify(value))` and rewrites
/// provably compatible schemas into a schema-driven deep-copy and normalization helper.
pub(crate) fn normalize_json_copy(
    root: Ptr<Operation>,
    ctx: &mut crate::pipeline::Edits,
    analyses: &mut AnalysisManager,
) -> Result<()> {
    let mut rewrites = Vec::new();
    let mut missed = 0;

    for func in crate::functions(root, ctx) {
        let sites: Vec<_> = crate::block_operations(ctx, &func)
            .filter_map(|(_, op)| ParseStringifySite::at(ctx, op))
            .collect();
        for site in sites {
            let facts = analyses.get_analysis::<crate::ProgramFacts>(root, ctx)?;
            if can_rewrite_parse_stringify(ctx, &facts, func, &site)? {
                rewrites.push((func, site));
            } else {
                missed += 1;
            }
        }
    }

    if !rewrites.is_empty() || missed > 0 {
        let mut stats = crate::pipeline::optimization_statistics(root, ctx);
        stats.parse_stringify_rewrites += rewrites.len() as u64;
        stats.parse_stringify_missed += missed;
        root.deref_mut(ctx)
            .attributes
            .set(crate::pipeline::STATISTICS.clone(), stats);
    }
    for (function, site) in rewrites {
        rewrite_site(ctx.edit(function), &site);
    }
    Ok(())
}

pub(crate) struct ParseStringifySite {
    pub(crate) stringify_op: Ptr<Operation>,
    pub(crate) unwrap_op: Option<Ptr<Operation>>,
    pub(crate) consumer_op: Ptr<Operation>,
    pub(crate) intermediate_parse_op: Option<Ptr<Operation>>,
    target_ty: TypeHandle,
}

impl ParseStringifySite {
    pub(crate) fn source(&self, ctx: &Context) -> Value {
        self.stringify_op.deref(ctx).get_operand(0)
    }

    fn producers(&self) -> impl Iterator<Item = Ptr<Operation>> {
        self.intermediate_parse_op
            .into_iter()
            .chain(self.unwrap_op)
            .chain([self.stringify_op])
    }

    pub(crate) fn at(ctx: &Context, op: Ptr<Operation>) -> Option<Self> {
        if !is_unary(ctx, op) {
            return None;
        }
        let arg = op.deref(ctx).get_operand(0);
        let (intermediate_parse_op, text) = if is_value_decoder(ctx, op) {
            let parse_op = arg.defining_op()?;
            let parses = intrinsic_of(ctx, parse_op) == Some(Intrinsic::JsonParse);
            (parses && parse_op.deref(ctx).get_num_operands() == 1)
                .then(|| (Some(parse_op), parse_op.deref(ctx).get_operand(0)))?
        } else if Operation::is_op::<crate::JsonDecodeOp>(op, ctx)
            || intrinsic_of(ctx, op) == Some(Intrinsic::JsonParse)
            // A parse a value decoder consumes is matched from that decoder instead.
            && !op.deref(ctx).get_result(0).uses(ctx).iter().any(|use_site| {
                let user = use_site.user_op();
                is_unary(ctx, user) && is_value_decoder(ctx, user)
            })
        {
            (None, arg)
        } else {
            return None;
        };
        let def_op = text.defining_op()?;
        let (stringify_op, unwrap_op) = if Operation::is_op::<UnwrapOp>(def_op, ctx)
            && def_op.deref(ctx).get_num_operands() == 1
        {
            (
                def_op.deref(ctx).get_operand(0).defining_op()?,
                Some(def_op),
            )
        } else {
            (def_op, None)
        };
        if !Operation::is_op::<JsonStringifyOp>(stringify_op, ctx) || !is_unary(ctx, stringify_op) {
            return None;
        }
        Some(Self {
            stringify_op,
            unwrap_op,
            consumer_op: op,
            intermediate_parse_op,
            target_ty: op.deref(ctx).get_result(0).get_type(ctx),
        })
    }
}

fn is_unary(ctx: &Context, op: Ptr<Operation>) -> bool {
    let operation = op.deref(ctx);
    operation.get_num_operands() == 1 && operation.get_num_results() == 1
}

/// Whether the consumer decodes a JSON graph instead of parsing text directly.
fn is_value_decoder(ctx: &Context, op: Ptr<Operation>) -> bool {
    if Operation::is_op::<crate::JsonDecodeOp>(op, ctx) {
        let input = op.deref(ctx).get_operand(0).get_type(ctx);
        return !input.deref(ctx).is::<crate::StringType>();
    }
    matches!(
        intrinsic_of(ctx, op),
        Some(Intrinsic::JsonToNumber | Intrinsic::JsonNumberCall)
    )
}

fn can_rewrite_parse_stringify(
    ctx: &mut crate::pipeline::Edits,
    facts: &crate::ProgramFacts,
    func: FuncOp,
    site: &ParseStringifySite,
) -> Result<bool> {
    if site
        .producers()
        .any(|op| op.deref(ctx).get_result(0).uses(ctx).len() != 1)
    {
        return Ok(false);
    }

    let source = site.source(ctx);
    let pair = (source.get_type(ctx), site.target_ty);
    Ok(ctx
        .copy_plan(pair, |ctx, plan| {
            (site.intermediate_parse_op.is_none()
                || !plan.needs_validation
                || absence(ctx, pair.0).is_none() && facts.exact_integer(ctx, source))
                && !facts.may_prevent_json_copy_between(ctx, &func, site, plan.has_records)
        })?
        .unwrap_or(false))
}

pub(crate) type TypePair = (TypeHandle, TypeHandle);

mod record;
pub type CopySlot = record::Transfer<TypeHandle, TypedHandle<RecordType>>;

pliron::dict_key!(COPY_PLANS, "perry_json_copy_plans");
type CopyPlans = HMap<TypePair, JsonCopyPlan>;

#[derive(Default)]
pub struct JsonCopyPlan {
    has_records: bool,
    pub graph_numbers: bool,
    needs_validation: bool,
    // A reference to an unfinished node is a cycle. Only completed plans reach codegen.
    nodes: HMap<TypePair, Option<CopyNode>>,
}

struct CopyNode {
    depth: u32,
    slots: Vec<Option<CopySlot>>,
}

impl JsonCopyPlan {
    fn cached(ctx: &Context, pair: TypePair) -> Option<&Self> {
        let index = *ctx.aux_data_map.get(&COPY_PLANS)?;
        ctx.aux_data
            .get(index)?
            .downcast_ref::<CopyPlans>()?
            .get(&pair)
    }

    /// Share completed plans for the lifetime of their MIR types. Opaque records can be retried.
    pub fn with<R>(
        ctx: &mut Context,
        pair: TypePair,
        read: impl FnOnce(&Context, &Self) -> R,
    ) -> Result<Option<R>> {
        if let Some(plan) = Self::cached(ctx, pair) {
            return Ok(Some(read(ctx, plan)));
        }
        let Some(plan) = Self::analyze(ctx, pair) else {
            return Ok(None);
        };
        let result = read(ctx, &plan);
        let index = *ctx
            .aux_data_map
            .entry(COPY_PLANS.clone())
            .or_insert_with(|| ctx.aux_data.insert(Box::new(CopyPlans::new())));
        let Some(plans) = ctx
            .aux_data
            .get_mut(index)
            .and_then(|data| data.downcast_mut::<CopyPlans>())
        else {
            return pliron::input_err_noloc!(perry_wit_diagnostics::Diagnostic::internal(
                "invalid JSON copy plan table"
            ));
        };
        plans.insert(pair, plan);
        Ok(Some(result))
    }

    pub(crate) fn compatible(ctx: &Context, pair: TypePair) -> bool {
        Self::cached(ctx, pair).is_some() || Self::analyze(ctx, pair).is_some()
    }

    fn analyze(ctx: &Context, pair: TypePair) -> Option<Self> {
        if crate::admits_undefined(ctx, pair.0) {
            return None;
        }
        // Only a graph decoder can produce a target the cursor cannot read.
        let mut plan = Self {
            graph_numbers: !JsonSchema::supports_cursor(ctx, pair.1),
            ..Self::default()
        };
        let depth = plan.visit(ctx, pair, COPY_ROOT)?;
        (depth <= perry_abi::json::MAX_DEPTH).then_some(plan)
    }

    pub fn slots(&self, types: TypePair) -> Option<&[Option<CopySlot>]> {
        Some(&self.nodes.get(&types)?.as_ref()?.slots)
    }

    fn visit(
        &mut self,
        ctx: &Context,
        pair @ (source, target): TypePair,
        position: i32,
    ) -> Option<u32> {
        use JsonSchema::*;
        let src = crate::optional::Carrier::of(ctx, source);
        let dst = crate::optional::Carrier::of(ctx, target);
        // A graph decoder reports errors by kind. The text decoder has one schema error.
        self.needs_validation |= src
            .absent
            .is_some_and(|s| !s.serializes_into(position, dst.absent));
        if let Some(node) = self.nodes.get(&pair) {
            return Some(node.as_ref()?.depth);
        }
        self.nodes.insert(pair, None);
        let source = JsonSchema::of(ctx, src.present)?;
        let target = JsonSchema::of(ctx, dst.present)?;
        let nullable = dst.absent.is_some_and(|a| a.admits(Absent::Null));
        let mut position = COPY_FIELD;
        let mut slots = Vec::new();
        let mut depth = 1;
        match (source, target) {
            (Record(from), Record(to)) => {
                let (src, dst) = (from.deref(ctx), to.deref(ctx));
                let (source_fields, target_fields) = (src.fields().ok()?, dst.fields().ok()?);
                if src.kind() != dst.kind() {
                    return None;
                }
                self.has_records = true;
                if src.is_tuple() {
                    position = COPY_ELEMENT;
                }
                slots = record::project(source_fields, target_fields, from, src.is_tuple())?;
                if target_fields
                    .iter()
                    .zip(&slots)
                    .any(|((_, ty), slot)| slot.is_none() && !crate::admits_undefined(ctx, *ty))
                {
                    return None;
                }
            }
            (Array(s), Array(t)) => {
                position = COPY_ELEMENT;
                self.needs_validation |= !absence(ctx, t).is_some_and(|a| a.admits(Absent::Null));
                slots.push(Some(CopySlot::payload(s, t)))
            }
            (
                Dictionary {
                    entry: s, value, ..
                },
                Dictionary { entry: t, .. },
            ) if !crate::admits_undefined(ctx, value) => {
                slots.push(Some(CopySlot::payload(s.into(), t.into())))
            }
            (Variant(s), Variant(t)) if s == t => {
                let variant = s.deref(ctx);
                let mut shapes = HSet::new();
                for (_, payload) in variant.cases() {
                    let child = if let Some(ty) = *payload {
                        if !shapes.insert(PayloadShape::of(ctx, ty))
                            || present_type(ctx, ty).deref(ctx).is::<crate::NumericType>()
                        {
                            return None;
                        }
                        Some(CopySlot::payload(ty, ty))
                    } else {
                        None
                    };
                    slots.push(child);
                }
            }
            (Integer(i), Integer(t)) if Repr::Integer(t).holds(i) => {
                self.needs_validation |= !Repr::F64.holds(i);
                depth = 0;
            }
            (Number, Number) => {
                self.needs_validation |= !nullable && !self.graph_numbers;
                depth = 0;
            }
            (Integer(_), Number) | (Boolean, Boolean) | (String, String) | (Empty, Empty) => {
                depth = 0
            }
            _ => return None,
        }
        for slot in slots.iter().flatten() {
            depth = depth.max(1 + self.visit(ctx, slot.types, position)?);
        }
        self.nodes.insert(pair, Some(CopyNode { depth, slots }));
        Some(depth)
    }
}

#[derive(Eq, PartialEq, Hash)]
enum PayloadShape {
    Record,
    Sequence,
    Value(TypeHandle),
}

impl PayloadShape {
    fn of(ctx: &Context, ty: TypeHandle) -> Self {
        match JsonSchema::of(ctx, ty) {
            Some(JsonSchema::Record(_)) => Self::Record,
            Some(JsonSchema::Array(_) | JsonSchema::Dictionary { .. }) => Self::Sequence,
            _ => Self::Value(ty),
        }
    }
}

fn rewrite_site(ctx: &mut Context, site: &ParseStringifySite) {
    let mut rewriter = IRRewriter::<DummyListener>::default();
    rewriter.set_insertion_point(OpInsertionPoint::BeforeOperation(site.consumer_op));
    let call = crate::JsonCopyOp::new(ctx, site.source(ctx), site.target_ty);
    rewriter.insert_operation(ctx, call.get_operation());
    // Keep any CaughtOp immediately following `site.consumer_op` intact so it now
    // checks whether normalization raised an exception inside a try block.
    rewriter.replace_operation(ctx, site.consumer_op, call.get_operation());
    for op in site.producers() {
        crate::exceptions::clear_caught(ctx, op);
        rewriter.erase_operation(ctx, op);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{ArrayType, OptionalType};
    use pliron::builtin::types::FP64Type;

    #[test]
    fn schema_field_changes_are_directional() -> Result<()> {
        let ctx = &mut Context::new();
        let number: TypeHandle = FP64Type::get(ctx).into();
        let wide: TypeHandle = RecordType::get(
            ctx,
            pliron::ident!("Wide"),
            Some(vec![
                ("x".into(), number),
                ("y".into(), OptionalType::get(ctx, number).into()),
            ]),
        )?
        .into();
        let narrow: TypeHandle = RecordType::get(
            ctx,
            pliron::ident!("Narrow"),
            Some(vec![("x".into(), number)]),
        )?
        .into();
        let outer = |ctx: &mut Context, name, inner: TypeHandle| -> Result<TypeHandle> {
            let inner = OptionalType::get(ctx, ArrayType::get(ctx, inner).into()).into();
            Ok(RecordType::get(ctx, name, Some(vec![("items".into(), inner)]))?.into())
        };
        let wide_outer = outer(ctx, pliron::ident!("WideOuter"), wide)?;
        let narrow_outer = outer(ctx, pliron::ident!("NarrowOuter"), narrow)?;
        for (source, target, allowed) in [
            (wide, narrow, false),
            (narrow, wide, true),
            (wide, wide, true),
            (wide_outer, narrow_outer, false),
            (narrow_outer, wide_outer, true),
        ] {
            assert_eq!(JsonCopyPlan::compatible(ctx, (source, target)), allowed);
        }
        Ok(())
    }

    #[test]
    fn only_bounded_shapes_can_skip_stringification() -> Result<()> {
        let ctx = &mut Context::new();
        let number: TypeHandle = FP64Type::get(ctx).into();
        let leaf: TypeHandle = RecordType::get(
            ctx,
            pliron::ident!("Leaf"),
            Some(vec![("x".into(), number)]),
        )?
        .into();
        let node: TypeHandle = RecordType::get(ctx, pliron::ident!("Node"), None)?.into();
        assert!(JsonCopyPlan::analyze(ctx, (node, node)).is_none());
        let next = OptionalType::get(ctx, ArrayType::get(ctx, node).into()).into();
        RecordType::get(
            ctx,
            pliron::ident!("Node"),
            Some(vec![("next".into(), next)]),
        )?;
        assert!(!JsonCopyPlan::compatible(ctx, (node, node)));
        let mut chain = leaf;
        for _ in 1..perry_abi::json::MAX_DEPTH {
            chain = ArrayType::get(ctx, chain).into();
        }
        assert!(JsonCopyPlan::compatible(ctx, (chain, chain)));
        let deeper = ArrayType::get(ctx, chain).into();
        assert!(!JsonCopyPlan::compatible(ctx, (deeper, deeper)));
        Ok(())
    }
}
