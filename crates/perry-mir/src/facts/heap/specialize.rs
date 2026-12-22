//! Numeric layout specialization of aggregate types from converged slot domains.
use super::super::rewrite::Retyping;
use super::*;
use crate::semantics::Projection;
use pliron::identifier::Legaliser;
use std::fmt::Write;

/// Per-rewrite memoization of converged cell layouts, projected value retypings, and lossless checks.
#[derive(Default)]
pub(in crate::facts) struct LayoutCache {
    cell_types: HMap<(TypeHandle, CellId), Option<TypeHandle>>,
    value_types: HMap<Value, Option<TypeHandle>>,
    verified_lossless: HSet<(TypeHandle, CellId)>,
}

impl LayoutCache {
    pub(in crate::facts) fn clear_values(&mut self) {
        self.value_types.clear();
    }
}

impl HeapFacts {
    fn is_affected(&self, root: CellId) -> bool {
        let changed = self.affected.get_or_init(|| {
            if !self
                .cells
                .iter()
                .any(|entry| entry.layout == Layout::Numeric)
            {
                return ISet::default();
            }
            affected(&self.cells, |entry, add| {
                match &entry.layout {
                    Layout::Slots(slots) => slots
                        .iter()
                        .for_each(|field| add(self.layout_root(field).0)),
                    Layout::Cases(cases) => cases
                        .values()
                        .for_each(|field| add(self.layout_root(*field).0)),
                    _ => {}
                }
                entry.layout == Layout::Numeric
            })
        });
        !changed.is_empty() && changed.contains(&root.0)
    }
}

impl ProgramFacts {
    /// The specialized type of `value` in context `id`, if its layout or domain changes.
    pub(in crate::facts) fn specialized_value_type(
        &self,
        ctx: &Context,
        id: usize,
        value: Value,
        source: &Retyping,
        cache: &mut LayoutCache,
    ) -> Result<Option<TypeHandle>> {
        if matches!(source, Retyping::Project(..))
            && let Some(&cached) = cache.value_types.get(&value)
        {
            return Ok(cached);
        }
        let result = self.compute_specialized_value_type(ctx, id, value, source, cache)?;
        if matches!(source, Retyping::Project(..)) {
            cache.value_types.insert(value, result);
        }
        Ok(result)
    }

    fn compute_specialized_value_type(
        &self,
        ctx: &Context,
        id: usize,
        value: Value,
        source: &Retyping,
        cache: &mut LayoutCache,
    ) -> Result<Option<TypeHandle>> {
        let ty = value.get_type(ctx);
        if ty.deref(ctx).is::<crate::SlotType>()
            && let Some(name) = global(ctx, value)
            && let Some(&cell) = self.heap.shared.get(&Shared::Global(name))
        {
            let inner = self.heap[cell].ty;
            return Ok(self
                .specialized_cell_type(ctx, inner, cell, cache)?
                .map(|layout| crate::SlotType::get(ctx, layout).into()));
        }
        if aggregate(ctx, ty)
            && let Some(&cell) = self.states[id].heap_values.get(&value)
            && let Some(spec) = self.specialized_cell_type(ctx, ty, cell, cache)?
        {
            return Ok(Some(spec));
        }
        match source {
            Retyping::Keep => return Ok(None),
            Retyping::Project(base, read) => {
                let rule = Retyping::of(ctx, &self.states[id], *base);
                if let Some(base) = self.specialized_value_type(ctx, id, *base, &rule, cache)? {
                    return Ok(read.project(ctx, base, ty).filter(|new| *new != ty));
                }
                if matches!(read, Projection::Field(_) | Projection::Element { .. }) {
                    return Ok(None);
                }
            }
            Retyping::Scalar | Retyping::Numeric => (),
        }
        let domain = self.definition_domain(ctx, id, value);
        if domain.needs_numeric(matches!(source, Retyping::Scalar)) {
            if let Some(promise) = ty.deref(ctx).downcast_ref::<PromiseType>() {
                return Ok(numeric_type_for(ctx, promise.value())
                    .map(|payload| PromiseType::get(ctx, payload).into()));
            }
            return Ok(numeric_type_for(ctx, ty));
        }
        Ok(None)
    }

    /// The specialized type of result `pos` of context `id`, declared as `ty`.
    pub(in crate::facts) fn specialized_result_type(
        &self,
        ctx: &Context,
        id: usize,
        pos: usize,
        ty: TypeHandle,
        cache: &mut LayoutCache,
    ) -> Result<Option<TypeHandle>> {
        let res = &self.states[id].results[pos];
        if aggregate(ctx, ty) {
            return res
                .heap
                .map(|cell| self.specialized_cell_type(ctx, ty, cell, cache))
                .transpose()
                .map(Option::flatten);
        }
        if res
            .facts
            .domain
            .needs_numeric(!ty.deref(ctx).is::<crate::types::OptionalType>())
        {
            return Ok(numeric_type_for(ctx, ty));
        }
        Ok(None)
    }

    fn specialized_cell_type(
        &self,
        ctx: &Context,
        ty: TypeHandle,
        cell: CellId,
        cache: &mut LayoutCache,
    ) -> Result<Option<TypeHandle>> {
        let root = self.heap.layout_root(cell);
        if !self.heap.is_affected(root) {
            return Ok(None);
        }
        if let Some(&cached) = cache.cell_types.get(&(ty, root)) {
            return Ok(cached);
        }
        let nodes = LayoutPlanner::nodes(ctx, &self.heap, ty, root);
        let specialized = LayoutPlan::new(nodes)
            .map(|plan| plan.materialize(ctx, 0, &mut HMap::new()))
            .transpose()?;
        cache.cell_types.insert((ty, root), specialized);
        Ok(specialized)
    }

    pub(in crate::facts) fn verify_cell_layout_lossless(
        &self,
        ctx: &Context,
        loc: &pliron::location::Location,
        ty: TypeHandle,
        cell: CellId,
        cache: &mut LayoutCache,
    ) -> pliron::result::Result<()> {
        let root = self.heap.layout_root(cell);
        if !self.heap.is_affected(root) || cache.verified_lossless.contains(&(ty, root)) {
            return Ok(());
        }
        let nodes = LayoutPlanner::nodes(ctx, &self.heap, ty, root);
        for node in &nodes {
            for (index, &child) in node.children().iter().enumerate() {
                if !matches!(nodes[child], LayoutNode::Numeric(_)) {
                    continue;
                }
                let message = match node {
                    LayoutNode::Record { ty, .. } => format!(
                        "record field `{}` with Fact::Numeric has f64 carrier",
                        ty.deref(ctx).fields()?[index].0
                    ),
                    _ => "array element with Fact::Numeric has f64 carrier".to_string(),
                };
                return pliron::verify_err!(
                    loc.clone(),
                    crate::facts::rewrite::LosslessRepresentationErr(message)
                );
            }
        }
        cache.verified_lossless.insert((ty, root));
        Ok(())
    }
}

/// One heap walk supplies both the specialization graph and the lossless verifier.
struct LayoutPlan {
    nodes: Vec<LayoutNode>,
    changed: ISet<usize>,
}

enum LayoutNode {
    Keep(TypeHandle),
    Numeric(TypeHandle),
    Optional {
        absence: crate::Absence,
        inner: usize,
    },
    Array(usize),
    Promise(usize),
    Variant {
        ty: TypeHandle,
        fields: Vec<usize>,
    },
    Record {
        ty: TypedHandle<RecordType>,
        fields: Vec<usize>,
    },
}

impl LayoutNode {
    fn children(&self) -> &[usize] {
        match self {
            Self::Optional { inner, .. } | Self::Array(inner) | Self::Promise(inner) => {
                std::slice::from_ref(inner)
            }
            Self::Record { fields, .. } | Self::Variant { fields, .. } => fields,
            Self::Keep(_) | Self::Numeric(_) => &[],
        }
    }
}

struct LayoutPlanner<'a> {
    ctx: &'a Context,
    heap: &'a HeapFacts,
    visiting: HMap<TypeHandle, usize>,
    nodes: Vec<LayoutNode>,
}

impl LayoutPlan {
    fn new(nodes: Vec<LayoutNode>) -> Option<Self> {
        let changed = affected(&nodes, |node, add| {
            node.children().iter().copied().for_each(add);
            matches!(node, LayoutNode::Numeric(_))
        });
        changed.contains(&0).then_some(Self { nodes, changed })
    }

    fn materialize(
        &self,
        ctx: &Context,
        node: usize,
        constructed: &mut HMap<usize, TypeHandle>,
    ) -> Result<TypeHandle> {
        if let Some(&ty) = constructed.get(&node) {
            return Ok(ty);
        }
        match &self.nodes[node] {
            LayoutNode::Keep(ty) | LayoutNode::Numeric(ty) => Ok(*ty),
            LayoutNode::Optional { absence, inner } => {
                let inner = self.materialize(ctx, *inner, constructed)?;
                Ok(crate::types::OptionalType::get_with(ctx, inner, *absence).into())
            }
            LayoutNode::Promise(inner) => {
                let payload = self.materialize(ctx, *inner, constructed)?;
                Ok(PromiseType::get(ctx, payload).into())
            }
            LayoutNode::Array(element) => {
                let element = self.materialize(ctx, *element, constructed)?;
                Ok(ArrayType::get(ctx, element).into())
            }
            LayoutNode::Variant { ty, fields } => {
                let mut cases = crate::variant_cases(ctx, *ty)?;
                let payloads = cases.iter_mut().filter_map(|(_, payload)| payload.as_mut());
                for (payload, &child) in payloads.zip(fields) {
                    *payload = self.materialize(ctx, child, constructed)?;
                }
                let variant = VariantType::get(ctx, cases).into();
                Ok(if ty.deref(ctx).is::<ValueUnionType>() {
                    ValueUnionType::get(ctx, variant).into()
                } else {
                    variant
                })
            }
            LayoutNode::Record {
                ty,
                fields: children,
            } => {
                if !self.changed.contains(&node) {
                    return Ok((*ty).into());
                }
                let mut encoded = String::from("perry_layout_");
                self.write_key(ctx, node, &mut Vec::new(), &mut encoded);
                let name = Legaliser::default().legalise(&encoded);
                let kind = ty.deref(ctx).kind();
                let reserved: TypeHandle =
                    RecordType::get_kind(ctx, name.clone(), None, kind)?.into();
                constructed.insert(node, reserved);
                let mut fields = ty.deref(ctx).fields()?.to_vec();
                for ((_, ty), &child) in fields.iter_mut().zip(children) {
                    *ty = self.materialize(ctx, child, constructed)?;
                }
                Ok(RecordType::get_kind(ctx, name, Some(fields), kind)?.into())
            }
        }
    }

    fn write_key(&self, ctx: &Context, node: usize, path: &mut Vec<usize>, out: &mut String) {
        if let Some(depth) = path.iter().rev().position(|&parent| parent == node) {
            let _ = write!(out, "S{depth}_");
            return;
        }
        match &self.nodes[node] {
            LayoutNode::Numeric(_) => out.push('N'),
            LayoutNode::Optional { absence, inner } => {
                let _ = write!(out, "O{}_", *absence as u8);
                self.write_key(ctx, *inner, path, out);
            }
            LayoutNode::Promise(inner) => {
                out.push('P');
                self.write_key(ctx, *inner, path, out);
            }
            LayoutNode::Array(element) => {
                out.push('A');
                self.write_key(ctx, *element, path, out);
            }
            LayoutNode::Record { fields, .. } | LayoutNode::Variant { fields, .. } => {
                if let LayoutNode::Record { ty, .. } = &self.nodes[node] {
                    let record = ty.deref(ctx);
                    out.push(if record.is_tuple() { 'T' } else { 'R' });
                    write_ident(out, record.name().as_ref());
                } else {
                    out.push('V');
                }
                let _ = write!(
                    out,
                    "{}_",
                    fields
                        .iter()
                        .filter(|&&c| self.changed.contains(&c))
                        .count()
                );
                path.push(node);
                for (index, &child) in fields.iter().enumerate() {
                    if self.changed.contains(&child) {
                        let _ = write!(out, "F{index}_");
                        self.write_key(ctx, child, path, out);
                    }
                }
                path.pop();
            }
            LayoutNode::Keep(_) => {}
        }
    }
}

fn affected<T>(rows: &[T], edges: impl Fn(&T, &mut dyn FnMut(usize)) -> bool) -> ISet<usize> {
    let mut parents = vec![Vec::new(); rows.len()];
    let mut seeds = ISet::default();
    for (i, row) in rows.iter().enumerate() {
        if edges(row, &mut |child| parents[child].push(i)) {
            seeds.insert(i);
        }
    }
    crate::reachable(seeds, |i, visit| parents[i].iter().copied().for_each(visit))
}

impl LayoutPlanner<'_> {
    fn nodes(ctx: &Context, heap: &HeapFacts, ty: TypeHandle, root: CellId) -> Vec<LayoutNode> {
        let mut planner = LayoutPlanner {
            ctx,
            heap,
            visiting: HMap::new(),
            nodes: Vec::new(),
        };
        planner.visit(ty, root);
        planner.nodes
    }

    fn visit(&mut self, ty: TypeHandle, cell: CellId) -> usize {
        if let Some(&node) = self.visiting.get(&ty) {
            return node;
        }
        let node = self.nodes.len();
        self.nodes.push(LayoutNode::Keep(ty));
        let root = self.heap.layout_root(cell);
        let layout = &self.heap[root].layout;
        self.visiting.insert(ty, node);
        let layout = if let Some((inner, absence)) = crate::optional::optional_parts(self.ctx, ty) {
            Some(LayoutNode::Optional {
                absence,
                inner: self.visit(inner, cell),
            })
        } else if let Layout::Cases(cases) = layout {
            VariantType::of(self.ctx, ty)
                .ok()
                .map(|variant| LayoutNode::Variant {
                    ty,
                    fields: crate::optional::payload_layouts(variant.cases(), cases)
                        .into_iter()
                        .map(|(ty, slot)| self.child(slot, ty))
                        .collect(),
                })
        } else if let Layout::Slots(slots) = layout {
            if let Some(promise) = crate::typed::<PromiseType>(self.ctx, ty) {
                Some(LayoutNode::Promise(
                    self.visit(promise.deref(self.ctx).value(), slots.start),
                ))
            } else if let Some(array) = crate::typed::<ArrayType>(self.ctx, ty) {
                let element = array.deref(self.ctx).element();
                Some(LayoutNode::Array(self.child(slots.start, element)))
            } else if let Some(record) = crate::typed::<RecordType>(self.ctx, ty) {
                record
                    .deref(self.ctx)
                    .fields()
                    .ok()
                    .map(|fields| LayoutNode::Record {
                        ty: record,
                        fields: fields
                            .iter()
                            .zip(slots.iter())
                            .map(|((_, ty), slot)| self.child(slot, *ty))
                            .collect(),
                    })
            } else {
                None
            }
        } else {
            None
        };
        self.visiting.remove(&ty);
        if let Some(layout) = layout {
            self.nodes[node] = layout;
        }
        node
    }

    fn child(&mut self, slot: impl Into<Option<CellId>>, ty: TypeHandle) -> usize {
        let Some(slot) = slot.into() else {
            let leaf = self.nodes.len();
            self.nodes.push(LayoutNode::Keep(ty));
            return leaf;
        };
        if aggregate(self.ctx, ty) {
            return self.visit(ty, slot);
        }
        let lossless = self.heap[self.heap.layout_root(slot)].layout == Layout::Numeric;
        let node = if lossless && let Some(numeric) = numeric_type_for(self.ctx, ty) {
            LayoutNode::Numeric(numeric)
        } else {
            LayoutNode::Keep(ty)
        };
        let index = self.nodes.len();
        self.nodes.push(node);
        index
    }
}

fn write_ident(out: &mut String, ident: &str) {
    let mut encoded = String::with_capacity(ident.len());
    for ch in ident.chars() {
        if (ch.is_ascii_alphanumeric() && ch != 'X') || ch == '_' {
            encoded.push(ch);
        } else {
            let _ = write!(encoded, "X{:x}_", ch as u32);
        }
    }
    let _ = write!(out, "{}_{encoded}_", encoded.len());
}

/// The numeric representation of an `f64` (or optional `f64`) slot type.
fn numeric_type_for(ctx: &Context, ty: TypeHandle) -> Option<TypeHandle> {
    let is_number = |ty: TypeHandle| ty.deref(ctx).is::<pliron::builtin::types::FP64Type>();
    let numeric = crate::types::NumericType::get(ctx).into();
    if is_number(ty) {
        return Some(numeric);
    }
    let (value, absence) = crate::optional::optional_parts(ctx, ty)?;
    is_number(value).then(|| crate::types::OptionalType::get_with(ctx, numeric, absence).into())
}
