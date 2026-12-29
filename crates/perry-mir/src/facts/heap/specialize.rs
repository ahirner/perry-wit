//! Numeric layout specialization of aggregate types from converged slot domains.
use super::super::layout::Retyping;
use super::*;
use crate::semantics::Projection;
use pliron::identifier::Legaliser;
use std::fmt::Write;

/// Per-rewrite memoization of converged cell layouts, projected value retypings, and lossless checks.
#[derive(Default)]
pub(in crate::facts) struct LayoutCache {
    cell_types: HMap<(TypeHandle, usize), Option<TypeHandle>>,
    value_types: HMap<Value, Option<TypeHandle>>,
    verified_lossless: HSet<(TypeHandle, usize)>,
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
        let key = self.heap.groups.key(ty, cell.0);
        let root = CellId(key.1);
        if !self.heap.is_affected(root) {
            return Ok(None);
        }
        if let Some(&cached) = cache.cell_types.get(&key) {
            return Ok(cached);
        }
        let nodes = LayoutPlanner::nodes(ctx, &self.heap, ty, root);
        let specialized = LayoutPlan::new(nodes)
            .map(|plan| plan.materialize(ctx, 0, &mut HMap::new()))
            .transpose()?;
        cache.cell_types.insert(key, specialized);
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
        let key = self.heap.groups.key(ty, cell.0);
        let root = CellId(key.1);
        if !self.heap.is_affected(root) || cache.verified_lossless.contains(&key) {
            return Ok(());
        }
        let nodes = LayoutPlanner::nodes(ctx, &self.heap, ty, root);
        for node in &nodes {
            for (index, child) in node.children() {
                if !matches!(nodes[child], LayoutNode::Numeric(_)) {
                    continue;
                }
                let message = match node {
                    LayoutNode::Fields { ty, .. } => {
                        let name = match crate::typed::<RecordType>(ctx, *ty) {
                            Some(r) => r.deref(ctx).fields()?[index].0.clone(),
                            None => crate::variant_layout(ctx, *ty)?.cases()[index].0.clone(),
                        };
                        format!("field `{name}` with Fact::Numeric has f64 carrier")
                    }
                    _ => "array element with Fact::Numeric has f64 carrier".to_string(),
                };
                return pliron::verify_err!(
                    loc.clone(),
                    crate::facts::LosslessRepresentationErr(message)
                );
            }
        }
        cache.verified_lossless.insert(key);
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
    Fields {
        ty: TypeHandle,
        fields: Vec<(usize, usize)>,
    },
}

impl LayoutNode {
    fn children(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let (one, many): (_, &[_]) = match self {
            Self::Optional { inner, .. } | Self::Array(inner) | Self::Promise(inner) => {
                (Some((0, *inner)), &[])
            }
            Self::Fields { fields, .. } => (None, fields),
            Self::Keep(_) | Self::Numeric(_) => (None, &[]),
        };
        one.into_iter().chain(many.iter().copied())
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
            node.children().for_each(|(_, child)| add(child));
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
            LayoutNode::Fields {
                ty,
                fields: children,
            } => {
                if !self.changed.contains(&node) {
                    return Ok(*ty);
                }
                let Some(record) = crate::typed::<RecordType>(ctx, *ty) else {
                    let mut cases = crate::variant_cases(ctx, *ty)?;
                    for &(i, child) in children {
                        cases[i].1 = Some(self.materialize(ctx, child, constructed)?);
                    }
                    let labels = crate::variant_layout(ctx, *ty)?.labels();
                    let variant = VariantType::get(ctx, labels, cases).into();
                    return Ok(if ty.deref(ctx).is::<ValueUnionType>() {
                        ValueUnionType::get(ctx, variant).into()
                    } else {
                        variant
                    });
                };
                let mut encoded = String::from("perry_layout_");
                self.write_key(ctx, node, &mut Vec::new(), &mut encoded);
                let name = Legaliser::default().legalise(&encoded);
                let kind = record.deref(ctx).kind();
                let reserved: TypeHandle =
                    RecordType::get_kind(ctx, name.clone(), None, kind)?.into();
                constructed.insert(node, reserved);
                let mut fields = record.deref(ctx).fields()?.to_vec();
                for &(i, child) in children {
                    fields[i].1 = self.materialize(ctx, child, constructed)?;
                }
                Ok(RecordType::get_kind(ctx, name, Some(fields.into()), kind)?.into())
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
            LayoutNode::Fields { ty, fields } => {
                if let Some(record) = crate::typed::<RecordType>(ctx, *ty) {
                    let record = record.deref(ctx);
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
                        .filter(|&&(_, c)| self.changed.contains(&c))
                        .count()
                );
                path.push(node);
                for &(index, child) in fields {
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
        let layout = if let Some((inner, absence)) = crate::types::optional_parts(self.ctx, ty) {
            Some(LayoutNode::Optional {
                absence,
                inner: self.visit(inner, cell),
            })
        } else if let Layout::Cases(cases) = layout {
            crate::variant_layout(self.ctx, ty).ok().map(|variant| {
                self.fields(ty, crate::types::payload_layouts(variant.cases(), cases))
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
                record.deref(self.ctx).fields().ok().map(|fields| {
                    let bindings = fields
                        .iter()
                        .zip(slots.iter())
                        .enumerate()
                        .map(|(i, ((_, ty), slot))| (i, *ty, slot));
                    self.fields(ty, bindings)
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

    fn fields(
        &mut self,
        ty: TypeHandle,
        bindings: impl IntoIterator<Item = (usize, TypeHandle, CellId)>,
    ) -> LayoutNode {
        let fields = bindings
            .into_iter()
            .map(|(i, t, slot)| (i, self.child(slot, t)))
            .collect();
        LayoutNode::Fields { ty, fields }
    }

    fn child(&mut self, slot: CellId, ty: TypeHandle) -> usize {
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
    let (value, absence) = crate::types::optional_parts(ctx, ty)?;
    is_number(value).then(|| crate::types::OptionalType::get_with(ctx, numeric, absence).into())
}
