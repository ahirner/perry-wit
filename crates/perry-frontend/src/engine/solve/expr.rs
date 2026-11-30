//! Expression, property, collection-constructor, and object-spread evaluation.
use super::*;
use crate::engine::types::LocalStorage;
use crate::methods::MethodResult;
use crate::source::ConstructorSites;

impl<'h, 'a> Solver<'h, 'a> {
    fn static_field_loc(&self, site: &Expr) -> Option<LocId> {
        match self.index.locals.rows[self.index.expressions.static_field(site)?].storage {
            LocalStorage::Module(loc) => Some(loc),
            LocalStorage::Activation(_) => None,
        }
    }

    pub(super) fn read_static_field(&mut self, reader: InstanceId, site: &Expr) -> Ty {
        self.static_field_loc(site)
            .map_or(Ty::OPEN, |loc| self.read_loc(loc, reader))
    }

    fn contextual_branch(&mut self, expr: &Expr, inferred: Ty, other: Ty) -> Ty {
        let (present, _) = self.types.strip_nullish(other);
        if inferred == present {
            return inferred;
        }
        let wit_id = |name| self.decls.foreign_type(self.ctx, name)?.canonical_id();
        if let (TyKind::Named(left), TyKind::Named(right)) =
            (self.types.kind(inferred), self.types.kind(present))
            && wit_id(left).is_some_and(|id| wit_id(right) == Some(id))
        {
            return present;
        }
        if matches!(self.types.kind(inferred), TyKind::Object { .. })
            && self.types.kind(present).nominal().is_some()
            && crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                .structure(present)
                == Some(inferred)
        {
            return present;
        }
        if let Expr::Array(elements, _) = expr
            && elements.is_empty()
            && let TyKind::Cell {
                loc,
                kind: CellKind::Array,
            } = self.types.kind(inferred)
            && let TyKind::Array(element) = self.types.kind(present)
        {
            self.write_cell(loc, element);
            return present;
        }
        inferred
    }

    /// The literal type of a literal expression. Only tests, switch cases and arguments of
    /// switch-tested parameters carry literal types; values elsewhere stay widened.
    pub(super) fn literal_type(&mut self, expr: &Expr) -> Option<Ty> {
        Some(match expr {
            Expr::String(text) => self.types.literal(self.ctx, text),
            Expr::Number(n) => self.types.number_literal(*n),
            Expr::Integer(n) => self.types.number_literal(*n as f64),
            Expr::Bool(b) => self.types.boolean_literal(*b),
            _ => return None,
        })
    }

    /// A function value: static until its template becomes dynamic, then a boxed `FUNCTION`
    /// created here, so each evaluation of a function expression has its own identity.
    fn boxed_value(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &Expr,
        identity: FuncIdentity,
    ) -> Result<Ty> {
        let ty = self.types.func(identity);
        if !self.is_dynamic(identity.template, s.inst) {
            return Ok(ty);
        }
        self.mark_escaping_env(ty);
        let arm = self.boxed_arm(identity, s.inst)?;
        self.record_site(
            s.inst,
            expr,
            SiteResolution::Boxed {
                arm,
                identity,
                env: None,
            },
        );
        Ok(Ty::DYNAMIC)
    }

    pub(super) fn eval_expr(&mut self, s: &mut EvalState<'h>, expr: &'h Expr) -> Result<Ty> {
        let previous = s.current_span;
        s.current_span = self.hir.locations.expression_span(expr).or(previous);
        let result = self.eval_value(s, expr);
        s.current_span = previous;
        result
    }

    pub(super) fn eval_coerced(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        destination: Ty,
    ) -> Result<Ty> {
        let ty = self.eval_expr(s, expr)?;
        self.record_coercion(s.inst, expr, ty, destination);
        Ok(ty)
    }

    fn eval_value(&mut self, s: &mut EvalState<'h>, expr: &'h Expr) -> Result<Ty> {
        let builtin = self.index.builtin(expr);
        if hir_compat::global_receiver(expr) || builtin.is_some() {
            for template in self.index.builtins() {
                self.boxed_arm(template.uncaptured(), s.inst)?;
            }
            if builtin.is_none() {
                return Ok(Ty::DYNAMIC);
            }
        }
        if let Some(template) = builtin {
            let identity = template.uncaptured();
            let ty = self.types.func(identity);
            self.make_dynamic(ty);
            return self.boxed_value(s, expr, identity);
        }
        if let Some(record) = self.index.locals.expression(expr) {
            return match record {
                hir_compat::RecordExpr::Value(inner)
                | hir_compat::RecordExpr::Payload(_, inner) => self.eval_expr(s, inner),
                hir_compat::RecordExpr::RequireObject(inner) => {
                    let ty = self.eval_expr(s, inner)?;
                    Ok(self.types.strip_nullish(ty).0)
                }
                hir_compat::RecordExpr::Length(src) => {
                    self.eval_expr(s, src)?;
                    Ok(Ty::NUMBER)
                }
                hir_compat::RecordExpr::Close => Ok(Ty::VOID),
                hir_compat::RecordExpr::RestAppend(array, item) => {
                    let array = self.eval_expr(s, array)?;
                    let ty = self.eval_expr(s, item)?;
                    self.push_values(s.inst, array, std::slice::from_ref(item), &[ty]);
                    Ok(array)
                }
            };
        }
        let declared = self.index.expressions.declared(expr);
        if let Some(SiteResolution::Literal(value)) = declared {
            return self.eval_value(s, value);
        }
        if let Some(SiteResolution::Regex(literal)) = declared {
            if let Some(args) = self.index.expressions.regexp(expr) {
                let mut operands = args.operands();
                let pattern = operands
                    .next()
                    .map(|arg| self.eval_expr(s, arg))
                    .transpose()?;
                for arg in operands {
                    self.eval_expr(s, arg)?;
                }
                if args.flags.is_none()
                    && let Some(ty) = pattern
                    && matches!(self.types.kind(ty), TyKind::Regex(_))
                {
                    return Ok(ty);
                }
            }
            let shape = literal
                .map(|literal| literal.shape(self.ctx))
                .transpose()
                .map_err(|error| {
                    let template = self.index.view(self.instances[s.inst].template);
                    let locations = &self.hir.locations;
                    let error = error.with_fallback_span(locations.function_span(&template.name));
                    attach_inst_chain(&self.instances, self.index, locations, error, s.inst)
                })?
                .unwrap_or_default();
            return Ok(self.types.regex(shape));
        }
        if let Some(constructor) = self.index.expressions.collection(expr) {
            return self.eval_collection_constructor(s, expr, constructor);
        }
        if let Some(decision) = declared
            && let Some((args, _)) = hir_compat::call_arguments(expr)
        {
            match decision {
                SiteResolution::Static(method) => return self.eval_static_call(s, method, args),
                SiteResolution::ResourceCall(id) => {
                    let types = self.eval_args(s, args)?;
                    return Ok(
                        if types.contains(&Ty::BOTTOM)
                            && matches!(expr, Expr::StaticMethodCall { .. })
                        {
                            Ty::BOTTOM
                        } else {
                            self.resource_result(id)
                        },
                    );
                }
                _ => {}
            }
        }
        if let Some(cb_ty) = self.try_eval_callback_intrinsic(s, expr)? {
            return Ok(cb_ty);
        }

        if let Some(call) = SourceCall::of(expr) {
            return self.eval_call(s, call);
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            self.clear_site(s.inst, expr);
            return match key {
                hir_compat::MemberKey::Named(name, offset) => {
                    self.eval_property_get(s, expr, object, name, offset)
                }
                hir_compat::MemberKey::Computed(index, offset) => {
                    let receiver = self.eval_expr(s, object)?;
                    self.eval_index(s, expr, receiver, index, offset)
                }
            };
        }
        if let Some((object, key, value)) = hir_compat::member_assignment(expr) {
            self.clear_site(s.inst, expr);
            let receiver = self.eval_expr(s, object)?;
            let receiver = self.types.strip_nullish(receiver).0;
            let key_type = match key {
                hir_compat::MemberKey::Named(..) => Ty::STRING,
                hir_compat::MemberKey::Computed(index, _) => {
                    self.sparse_writes |= self.type_may_be_array(receiver);
                    self.eval_expr(s, index)?
                }
            };
            let ty = self.eval_expr(s, value)?;
            self.write_cell_indexed(receiver, key_type, ty);
            if receiver == Ty::DYNAMIC
                || self.dict_cell(receiver) && self.resolve_cell_read(s.inst, receiver) == Ty::OPEN
                || self.empty_record(receiver)
                || key.name().is_none() && matches!(self.types.kind(receiver), TyKind::ClassInst(_))
            {
                self.record_site(s.inst, expr, SiteResolution::DynamicMember(None));
                self.record_coercion(s.inst, value, ty, Ty::DYNAMIC);
                return Ok(ty);
            }
            if let Some(name) = key.name() {
                self.assign_property(s, expr, receiver, name, value, ty)?;
            }
            self.coerce_array_write(s.inst, receiver, std::slice::from_ref(value), &[ty]);
            return Ok(ty);
        }
        match expr {
            Expr::LocalGet(id) => self.eval_local_get(s, *id),
            Expr::LocalSet(id, value) => {
                if self.index.locals.is_release(expr) {
                    return Ok(Ty::VOID);
                }
                s.guards.assign(*id);
                let val_ty = self.eval_expr(s, value)?;
                if let Some(lidx) = self.index.local_idx(*id) {
                    if let Some(existing) = self.read_local_value(s.inst, lidx) {
                        let flags = self.index.locals.rows[lidx].flags;
                        if matches!(self.types.kind(existing), TyKind::Func(_))
                            || self.is_tagged_func_union_in(existing, s.inst)
                        {
                            let val_ty = self.escaping_type(s.inst, val_ty);
                            let joined = self.types.join(existing, val_ty);
                            let joined = self.escaping_type(s.inst, joined);
                            self.write_local_value(s, lidx, joined)?;
                        } else if let TyKind::Cell { loc, kind } = self.types.kind(existing) {
                            if kind == CellKind::Array {
                                let (def, _) = self.types.strip_nullish(val_ty);
                                match self.types.kind(def) {
                                    TyKind::Array(elem) => self.write_cell(loc, elem),
                                    TyKind::Cell { loc: src, kind: sk } if sk.is_array() => {
                                        let elem = self.read_loc(src, s.inst);
                                        self.write_cell(loc, elem);
                                    }
                                    _ if val_ty != Ty::BOTTOM => {
                                        self.write_loc(loc, Ty::OPEN);
                                    }
                                    _ => {}
                                }
                            } else {
                                self.write_loc(loc, Ty::OPEN);
                            }
                        } else if (!flags.is_explicit()
                            && flags.intersects(LocalFlags::DEFERRED_OR_NULLISH))
                            || (flags.contains(LocalFlags::PARAM)
                                && !flags.contains(LocalFlags::PARAM_ANNOTATED))
                            || self.types.is_open(existing)
                            || matches!(self.types.kind(existing), TyKind::Regex(_))
                        {
                            let val_ty = self.escaping_type(s.inst, val_ty);
                            let norm = self
                                .types
                                .normalize_for_storage(self.ctx, self.decls, val_ty);
                            self.write_local_value(s, lidx, norm)?;
                        }
                    }
                    if let Some(cur) = self.read_local_value(s.inst, lidx) {
                        self.record_coercion(s.inst, value, val_ty, cur);
                    }
                    self.mark_written(s.inst, lidx);
                }
                Ok(val_ty)
            }
            Expr::PrivateGuard {
                class_id,
                object,
                field_name,
                kind: 0,
                ..
            } => {
                let ty = self.eval_expr(s, object)?;
                if ty == Ty::BOTTOM
                    || matches!(self.types.kind(ty), TyKind::ClassInst(id)
                    if self.index.ancestry(self.class_insts[id].class).any(|c| self.index.class(c).declaration.id == *class_id))
                {
                    return Ok(ty);
                }
                Err(Diagnostic::unsupported(format!(
                    "receiver of private field '{field_name}' must have its declaring class"
                )))
            }
            expr if let Some((_, op)) = hir_compat::class_op(expr)
                && let Some(id) = self
                    .index
                    .expressions
                    .symbol(self.decls, expr)
                    .and_then(|s| s.class_id()) =>
            {
                use hir_compat::ClassOp::*;
                let constructor = self.types.class_constructor(id);
                let mut member = None;
                let result = match op {
                    Parent(parent) if self.index.class(id).parent.is_some() => {
                        self.eval_expr(s, parent)?;
                        self.record_site(s.inst, expr, SiteResolution::StaticHeritage);
                        return Ok(Ty::VOID);
                    }
                    Parent(parent) => {
                        self.eval_coerced(s, parent, Ty::DYNAMIC)?;
                        Ty::VOID
                    }
                    Member(key, function, _, _) => {
                        self.eval_coerced(s, key, Ty::DYNAMIC)?;
                        let target = self.index.template_of_func(function).ok_or_else(|| {
                            perry_wit_diagnostics::internal!("missing computed class member")
                        })?;
                        member = Some(self.boxed_arm(target.uncaptured(), s.inst)?);
                        Ty::VOID
                    }
                    Fresh {
                        parent, captures, ..
                    } => {
                        self.eval_children(s, expr, None)?;
                        for value in captures.iter().chain(parent) {
                            self.eval_coerced(s, value, Ty::DYNAMIC)?;
                        }
                        Ty::DYNAMIC
                    }
                    Home(false) => Ty::DYNAMIC,
                    Reference | Home(true) => constructor,
                };
                if !matches!(op, Reference) {
                    self.make_dynamic(constructor);
                }
                let ctor = self
                    .index
                    .ancestry(id)
                    .find_map(|base| self.index.class(base).ctor);
                let args =
                    vec![Ty::DYNAMIC; ctor.map_or(0, |tid| self.index.view(tid).params.len())];
                let class = self.construct_class(id, &args, Vec::new(), 0, Some(s.inst))?;
                self.class_arm(class)?;
                self.record_site(s.inst, expr, SiteResolution::ClassValue(class, member));
                Ok(
                    if result == constructor && self.class_insts[class].prototype.is_some() {
                        Ty::DYNAMIC
                    } else {
                        result
                    },
                )
            }
            Expr::RegisterClassCaptures { captures, .. }
            | Expr::RefreshClassExprCaptures { captures, .. } => {
                if let Expr::RefreshClassExprCaptures { class_value, .. } = expr {
                    self.eval_expr(s, class_value)?;
                }
                for value in captures {
                    self.eval_coerced(s, value, Ty::DYNAMIC)?;
                }
                Ok(Ty::VOID)
            }
            Expr::ClassEnvGet { .. } => Ok(Ty::DYNAMIC),
            Expr::ClassCaptureValue { fallback, .. } => fallback
                .as_deref()
                .map_or(Ok(Ty::DYNAMIC), |e| self.eval_expr(s, e)),
            Expr::ClassEnvSet { value, .. } => self.eval_coerced(s, value, Ty::DYNAMIC),
            Expr::GetIterator(input) => {
                self.eval_coerced(s, input, Ty::DYNAMIC)?;
                Ok(Ty::DYNAMIC)
            }
            Expr::LinkGeneratorPrototype { obj, .. } => {
                if let Expr::Closure { captures, .. } = obj.as_ref() {
                    for &id in captures {
                        if let Some(local) = self.index.local_idx(id) {
                            let info = self.index.locals.rows[local];
                            if info.owner == self.instances[s.inst].template
                                && info.declared == Ty::OPEN
                                && info.flags.contains(LocalFlags::WRITTEN_FROM_CLOSURE)
                            {
                                self.write_local_value(s, local, Ty::DYNAMIC)?;
                            }
                        }
                    }
                }
                for template in self.index.builtins().filter(|&t| {
                    matches!(
                        self.index.view(t).kind,
                        TemplateKind::Builtin(b) if b.home == "Generator.prototype"
                    )
                }) {
                    self.boxed_arm(template.uncaptured(), s.inst)?;
                }
                self.eval_coerced(s, obj, Ty::DYNAMIC)?;
                Ok(Ty::DYNAMIC)
            }
            Expr::This => Ok(match s.receiver {
                Some(Receiver::Class(c)) => self.instance_type(s.inst, c),
                Some(Receiver::Object(ty)) => ty,
                None => Ty::OPEN,
            }),
            Expr::FuncRef(fid) => {
                let Some(template) = self.index.template_of_func(*fid) else {
                    return Ok(Ty::OPEN);
                };
                let identity = template.uncaptured();
                self.boxed_value(s, expr, identity)
            }
            Expr::Closure { func_id, .. } => {
                let Some(template) = self.index.template_of_func(*func_id) else {
                    return Ok(Ty::OPEN);
                };
                for &lid in self.index.closure_references(template) {
                    if let Some(ty) = self
                        .index
                        .local_idx(lid)
                        .and_then(|l| self.read_local_value(s.inst, l))
                    {
                        self.invalidate_conservative_cell(ty);
                    }
                }
                let identity = self.closure_identity(s.inst, template);
                let ty = self.types.func(identity);
                if self.index.view(template).captures_this && s.receiver.is_some() {
                    self.mark_escaping_env(ty);
                }
                self.record_site(s.inst, expr, SiteResolution::Closure(identity));
                if self.is_escaping_env(template, s.inst) {
                    for &cap_id in self.index.template_captures(template) {
                        if let Some(lidx) = self.index.local_idx(cap_id)
                            && let Some(cap_ty) = self.read_local_value(s.inst, lidx)
                        {
                            self.mark_escaping_env(cap_ty);
                        }
                    }
                }
                self.boxed_value(s, expr, identity)
            }
            Expr::Binary {
                op, left, right, ..
            } => {
                let (l, r) = (self.eval_expr(s, left)?, self.eval_expr(s, right)?);
                Ok(builtins::binary_result(self.types, *op, l, r))
            }
            Expr::Unary { op, operand } => {
                let ty = self.eval_expr(s, operand)?;
                if *op == perry_hir::ir::UnaryOp::Not
                    && let Some(truth) = self.types.truth(self.ctx, ty, false)
                {
                    return Ok(self.types.boolean_literal(!truth));
                }
                Ok(builtins::unary_result(*op, ty))
            }
            Expr::Logical {
                op, left, right, ..
            } => {
                let l = self.eval_expr(s, left)?;
                if let Some(test) = self.types.truth(self.ctx, l, *op == LogicalOp::Coalesce) {
                    let right_selected = if *op == LogicalOp::Or { !test } else { test };
                    self.record_site(
                        s.inst,
                        expr,
                        SiteResolution::Selected(usize::from(right_selected)),
                    );
                    return if right_selected {
                        self.eval_expr(s, right)
                    } else {
                        Ok(l)
                    };
                }
                let depth = s.guards.depth();
                if matches!(op, LogicalOp::And | LogicalOp::Or) {
                    self.assume(s, left, *op == LogicalOp::And);
                }
                let r = self.eval_expr(s, right)?;
                s.guards.truncate(depth);
                let r = match op {
                    LogicalOp::Coalesce | LogicalOp::Or => self.contextual_branch(right, r, l),
                    LogicalOp::And => r,
                };
                let res = builtins::logical_result(self.types, *op, l, r);
                let res = self.escaping_type(s.inst, res);
                self.record_site(s.inst, expr, SiteResolution::BranchResult(res));
                self.record_coercion(s.inst, left, l, res);
                self.record_coercion(s.inst, right, r, res);
                Ok(res)
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                let ty = self.eval_expr(s, condition)?;
                if let Some(truth) = self.types.truth(self.ctx, ty, false) {
                    self.record_site(s.inst, expr, SiteResolution::Selected(usize::from(truth)));
                    return self.eval_expr(s, if truth { then_expr } else { else_expr });
                }
                let guard = DefinedGuard::of(condition);
                let branch = s.guards.branch();
                self.assume(s, condition, true);
                let mut then_ty = self.eval_expr(s, then_expr)?;
                if guard.as_ref().is_some_and(|g| g.proves(true, then_expr)) {
                    then_ty = self.types.exclude_absences(then_ty, Absence::Undefined);
                }
                let then_writes = s.guards.other_arm(branch);
                self.assume(s, condition, false);
                let mut else_ty = self.eval_expr(s, else_expr)?;
                if guard.as_ref().is_some_and(|g| g.proves(false, else_expr)) {
                    else_ty = self.types.exclude_absences(else_ty, Absence::Undefined);
                }
                s.guards.join(branch, then_writes, true, true);
                then_ty = self.contextual_branch(then_expr, then_ty, else_ty);
                else_ty = self.contextual_branch(else_expr, else_ty, then_ty);
                let joined = self.types.join(then_ty, else_ty);
                let joined = self.escaping_type(s.inst, joined);
                self.record_site(s.inst, expr, SiteResolution::BranchResult(joined));
                self.record_coercion(s.inst, then_expr, then_ty, joined);
                self.record_coercion(s.inst, else_expr, else_ty, joined);
                Ok(joined)
            }
            Expr::Void(operand) => {
                self.eval_expr(s, operand)?;
                Ok(Ty::VOID)
            }
            Expr::Sequence(parts) => {
                let mut last = Ty::VOID;
                for part in parts {
                    last = self.eval_expr(s, part)?;
                }
                Ok(last)
            }
            Expr::ScopedTemp { id, value, body } => {
                let val_ty = self.eval_expr(s, value)?;
                if let Some(lidx) = self.index.local_idx(*id) {
                    self.write_local_value(s, lidx, val_ty)?;
                    self.mark_written(s.inst, lidx);
                }
                self.eval_expr(s, body)
            }
            Expr::Await(promise, _) => {
                let ty = self.eval_expr(s, promise)?;
                let ty = self.resolve_cell_read(s.inst, ty);
                Ok(self.awaited_type(s.inst, ty))
            }
            Expr::QueueMicrotask(_) | Expr::ProcessNextTick { .. } => {
                let api = if matches!(expr, Expr::QueueMicrotask(_)) {
                    "queueMicrotask"
                } else {
                    "process.nextTick"
                };
                Err(self.annotate_expr_error(
                    s,
                    Diagnostic::unsupported(format!(
                        "{api} is not supported: this runtime has no microtask queue"
                    )),
                    0,
                ))
            }
            Expr::StructuredClone { value, .. } => self.eval_expr(s, value),
            Expr::Array(elements, _) => {
                if elements.is_empty() {
                    return self.alloc_expr_cell(s.inst, expr, CellKind::Array);
                }
                let elem_tys = self.eval_args(s, elements)?;
                if elem_tys.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                for &et in &elem_tys {
                    self.mark_escaping_env(et);
                }
                if let [a, b] = elem_tys.as_slice()
                    && self.types.strip_nullish(*a).0 != self.types.strip_nullish(*b).0
                    && !self.types.is_open(*a)
                    && !self.types.is_open(*b)
                    && !(self.types.has_func(*a) && self.types.has_func(*b))
                {
                    return Ok(self.types.tuple(&[*a, *b]));
                }
                let joined = elem_tys
                    .iter()
                    .copied()
                    .fold(Ty::BOTTOM, |acc, t| self.types.join(acc, t));
                let joined = self.escaping_type(s.inst, joined);
                if self.types.has_func(joined) || joined == Ty::DYNAMIC {
                    let array = self.callable_array(s.inst, expr, joined)?;
                    self.coerce_array_write(s.inst, array, elements, &elem_tys);
                    return Ok(array);
                }
                Ok(self.types.array(joined))
            }
            Expr::ArraySpread(items) => {
                let (mut joined, mut has_bottom) = (Ty::BOTTOM, false);
                let mut functions = Vec::new();
                for item in items {
                    let t = match item {
                        perry_hir::ir::ArrayElement::Expr(e) => {
                            let v = self.eval_expr(s, e)?;
                            if self.types.has_func(v) {
                                functions.push((e, v, false));
                            }
                            has_bottom |= v == Ty::BOTTOM;
                            v
                        }
                        perry_hir::ir::ArrayElement::Hole => Ty::VOID,
                        perry_hir::ir::ArrayElement::Spread(Expr::Array(elems, _))
                            if elems.is_empty() =>
                        {
                            Ty::NEVER
                        }
                        perry_hir::ir::ArrayElement::Spread(e) => {
                            let input = self.eval_expr(s, e)?;
                            let src = self.resolve_cell_read(s.inst, input);
                            if src == Ty::BOTTOM {
                                has_bottom = true;
                                Ty::BOTTOM
                            } else {
                                let element = builtins::iterated_element(self.ctx, self.types, src)
                                    .unwrap_or(Ty::OPEN);
                                if self.types.has_func(element) {
                                    functions.push((e, input, true));
                                }
                                element
                            }
                        }
                    };
                    joined = self.types.join(joined, t);
                }
                if has_bottom {
                    return Ok(Ty::BOTTOM);
                }
                let (inner, abs) = self.types.strip_nullish(joined);
                if inner == Ty::VOID && abs.is_some_and(Absence::admits_null) {
                    joined = self.types.with_absences(Ty::NUMBER, abs);
                }
                if self.types.has_func(joined) {
                    let array = self.callable_array(s.inst, expr, joined)?;
                    for (value, ty, spread) in functions {
                        self.push_argument(s.inst, array, value, ty, spread);
                    }
                    return Ok(array);
                }
                let array = self.types.array(joined);
                self.record_site(s.inst, expr, SiteResolution::TypedArray(array));
                Ok(array)
            }
            Expr::ArrayFrom(source, _) => {
                let input = self.eval_expr(s, source)?;
                let src = self.resolve_cell_read(s.inst, input);
                if src == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                if matches!(source.as_ref(), Expr::Object(p) if p.iter().any(|(k, _)| k == "length"))
                {
                    return Ok(self.types.array(Ty::OPEN));
                }
                Ok(
                    match builtins::iterated_element(self.ctx, self.types, src) {
                        Some(element) if self.types.has_func(element) => {
                            let array = self.callable_array(s.inst, expr, element)?;
                            self.share_element_layouts(&[array, input]);
                            array
                        }
                        Some(element) => self.types.array(element),
                        None => Ty::OPEN,
                    },
                )
            }
            Expr::Object(fields) => {
                self.eval_object_fields(s, fields.iter().map(|(n, v)| (n.as_str(), v)))
            }
            Expr::ObjectSpread { parts } => {
                let ty = self.eval_object_spread(s, parts)?;
                self.record_site(s.inst, expr, SiteResolution::ObjectSpread(ty));
                Ok(ty)
            }
            Expr::ObjectRest {
                object,
                exclude_keys,
            } => {
                let src = self.eval_expr(s, object)?;
                if src == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                let (stripped, _) = self.types.strip_nullish(src);
                if stripped == Ty::DYNAMIC {
                    return Ok(Ty::DYNAMIC);
                }
                if let Some(src_props) = self.object_props_of(stripped) {
                    let kept: Vec<_> = src_props
                        .into_iter()
                        .filter(|p| {
                            !exclude_keys
                                .iter()
                                .any(|k| k == self.types.name_str(p.name))
                        })
                        .collect();
                    return Ok(self.types.object(&kept, None));
                }
                Ok(Ty::OPEN)
            }
            Expr::StringCoerce(object) | Expr::TemplateStringCoerce(object) => {
                let ty = self.eval_expr(s, object)?;
                let receiver = self.types.strip_nullish(ty).0;
                if let Some(class) = self.resolve_class_inst(s.inst, receiver, 0)?
                    && let Some(template) = self.index.prototype_member(
                        self.class_insts[class].class,
                        "toString",
                        MemberKind::Method,
                    )
                {
                    let target = self.request_instance(
                        InstanceReq::new(template, &[], Some(s.inst))
                            .receiver(Some(Receiver::Class(class))),
                    )?;
                    self.record_site(s.inst, expr, SiteResolution::ReadMember(target));
                }
                Ok(Ty::STRING)
            }
            Expr::PropertyUpdate {
                object,
                property,
                byte_offset,
                ..
            } => {
                let ty = self.eval_expr(s, object)?;
                let receiver = self.types.strip_nullish(ty).0;
                if let Some(class) = self.resolve_class_inst(s.inst, receiver, *byte_offset)?
                    && self.class_field_loc(class, property).is_none()
                {
                    let get = self.request_accessor(s.inst, class, property, None)?;
                    let set = self.request_accessor(s.inst, class, property, Some(Ty::NUMBER))?;
                    if get.is_some() || set.is_some() {
                        self.record_site(s.inst, expr, SiteResolution::UpdateMember { get, set });
                    }
                }
                Ok(Ty::NUMBER)
            }
            Expr::JsonParseTyped { text, .. } => {
                self.eval_expr(s, text)?;
                let ty = self.index.expressions.annotation(expr)?;
                Ok(if ty == Ty::OPEN { Ty::DYNAMIC } else { ty })
            }
            Expr::StaticFieldGet { .. } => Ok(self.read_static_field(s.inst, expr)),
            Expr::StaticFieldSet { value, .. } => {
                let val_ty = self.eval_expr(s, value)?;
                if let Some(loc) = self.static_field_loc(expr) {
                    let norm = self
                        .types
                        .normalize_for_storage(self.ctx, self.decls, val_ty);
                    self.write_loc(loc, norm);
                }
                Ok(val_ty)
            }
            Expr::New {
                class_name,
                args,
                type_args,
                byte_offset,
                ..
            } => self.eval_new(s, expr, class_name, args, type_args, *byte_offset),
            _ if let Some((method, args)) = hir_compat::super_method(expr)
                && let TemplateKind::ClassMember(owner, _) =
                    self.index.view(self.instances[s.inst].template).kind
                && let Some(parent) = self.index.ancestry(owner).nth(1)
                && let Some(template) =
                    self.index
                        .prototype_member(parent, method, MemberKind::Method) =>
            {
                let args = self.eval_args(s, args)?;
                if args.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                let target = self.request_instance(
                    InstanceReq::new(template, &args, Some(s.inst)).receiver(s.receiver),
                )?;
                self.record_site(s.inst, expr, SiteResolution::SuperMethod(target));
                Ok(self.read_loc(self.instances[target].return_loc, s.inst))
            }
            _ if let Some(arguments) = hir_compat::super_arguments(expr)
                && let TemplateKind::ClassConstructor(declaring) =
                    self.index.view(self.instances[s.inst].template).kind
                && let Some(Receiver::Class(receiver)) = s.receiver =>
            {
                let args = self.call_argument_types(s, arguments)?;
                if args.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                let implementation =
                    self.index.ancestry(declaring).skip(1).find_map(|base| {
                        self.index.class(base).ctor.map(|template| (base, template))
                    });
                let target = implementation
                    .map(|(_, template)| {
                        self.request_instance(
                            InstanceReq::new(template, &args, Some(s.inst))
                                .receiver(s.receiver)
                                .at(expr.byte_offset().unwrap_or(0)),
                        )
                    })
                    .transpose()?;
                self.record_site(
                    s.inst,
                    expr,
                    SiteResolution::SuperConstructor {
                        target,
                        receiver,
                        declaring,
                        implementation: implementation.map(|(base, _)| base),
                    },
                );
                Ok(self.instance_type(s.inst, receiver))
            }
            Expr::NewDynamic {
                callee,
                args,
                byte_offset,
                ..
            } => {
                let constructor = self.eval_expr(s, callee)?;
                let arg_tys = self.eval_args(s, args)?;
                if let Expr::Call { callee, args, .. } = callee.as_ref()
                    && let Some(hir_compat::RuntimeCall::Unresolved(name)) =
                        hir_compat::runtime_call(callee, args)
                {
                    self.check_host_arguments(s, name, &arg_tys, *byte_offset)?;
                }
                if constructor == Ty::BOTTOM || arg_tys.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                if let TyKind::ClassConstructor(class) = self.types.kind(constructor) {
                    let id = self.construct_class(
                        class,
                        &arg_tys,
                        Vec::new(),
                        *byte_offset,
                        Some(s.inst),
                    )?;
                    self.record_site(s.inst, expr, SiteResolution::ClassNew(id));
                    return Ok(self.instance_type(s.inst, id));
                }
                self.record_coercion(s.inst, callee, constructor, Ty::DYNAMIC);
                self.coerce_arguments(s.inst, args, &arg_tys, Ty::DYNAMIC);
                let target = self.boxed_dispatcher(*byte_offset);
                self.record_site(
                    s.inst,
                    expr,
                    SiteResolution::Call(CallTarget::Method(target)),
                );
                Ok(Ty::DYNAMIC)
            }
            Expr::NativeMethodCall {
                object,
                method,
                args,
                ..
            } => {
                if hir_compat::is_bytes_from_base64(expr) {
                    let types = self.eval_args(s, args)?;
                    self.box_options(s.inst, args, &types, crate::methods::Base64::Decode);
                    return Ok(self.types.named(self.ctx, "Uint8Array"));
                }
                if hir_compat::is_response_json(expr) {
                    self.eval_args(s, args)?;
                    return Ok(self.types.named(self.ctx, "Response"));
                }
                if hir_compat::is_writable_to_web(expr) {
                    self.eval_args(s, args)?;
                    return Ok(self.types.named(self.ctx, "WritableStream"));
                }
                let arg_tys = self.eval_args(s, args)?;
                if let Some(obj) = object {
                    let obj_ty = self.eval_expr(s, obj)?;
                    if obj_ty == Ty::BOTTOM {
                        return Ok(Ty::BOTTOM);
                    }
                    let (stripped, _) = self.types.strip_nullish(obj_ty);
                    if hir_compat::is_array_insertion(method)
                        && self.push_values(s.inst, stripped, args, &arg_tys)
                    {
                        return Ok(Ty::NUMBER);
                    }
                    if let Some(rule) =
                        self.resolve_builtin(s, expr, stripped, method, args.is_empty())
                    {
                        if let Some(method) = rule.base64() {
                            self.box_options(s.inst, args, &arg_tys, method);
                        }
                        return Ok(self.method_result(
                            s.inst,
                            rule.result(),
                            MethodResultArgs::call(obj_ty, args, &arg_tys, self.hir.sparse_arrays),
                        ));
                    }
                }
                self.check_host_arguments(s, method, &arg_tys, 0)?;
                Ok(Ty::OPEN)
            }
            Expr::ObjectValues(object) | Expr::ObjectEntries(object) => {
                let obj_ty = self.eval_expr(s, object)?;
                if obj_ty == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                let obj_ty = self.resolve_cell_read(s.inst, obj_ty);
                let stripped = self.types.strip_nullish(obj_ty).0;
                Ok(
                    crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                        .dictionary(stripped)
                        .map_or(Ty::OPEN, |(k, v)| {
                            let elem = if matches!(expr, Expr::ObjectEntries(_)) {
                                self.types.tuple(&[k, v])
                            } else {
                                v
                            };
                            self.types.array(elem)
                        }),
                )
            }
            Expr::ObjectFromEntries(entries) => {
                let ent_ty = self.eval_expr(s, entries)?;
                if ent_ty == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                let stripped = self.types.strip_nullish(ent_ty).0;
                if let TyKind::Array(inner) = self.types.kind(stripped)
                    && let TyKind::Tuple(span) = self.types.kind(inner)
                    && let [_, val] = self.types.ty_slice(span)
                {
                    let val = *val;
                    return Ok(self.types.generic(
                        shapes::TypeName::new(self.ctx, "Record".into()),
                        &[Ty::STRING, val],
                    ));
                }
                Ok(Ty::OPEN)
            }
            Expr::CryptoRandomFillSync {
                buffer,
                offset,
                size,
            } => {
                let ty = self.eval_expr(s, buffer)?;
                self.eval_expr(s, offset)?;
                self.eval_expr(s, size)?;
                Ok(ty)
            }
            Expr::ArrayShift(id) => {
                let arr = self.eval_local_get(s, *id)?;
                Ok(self.method_result(
                    s.inst,
                    MethodResult::Element,
                    MethodResultArgs::receiver_only(arr),
                ))
            }
            Expr::TypeOf(operand) => {
                let op_ty = self.eval_expr(s, operand)?;
                if op_ty != Ty::BOTTOM && self.types.has_func(op_ty) {
                    let has_nullish = self.types.strip_nullish(op_ty).1.is_some();
                    self.record_site(
                        s.inst,
                        expr,
                        SiteResolution::FuncTypeOf(has_nullish.then_some(op_ty)),
                    );
                }
                Ok(self.types.typeof_result(self.ctx, op_ty))
            }
            Expr::ArrayIsArray(value) => {
                let ty = self.eval_expr(s, value)?;
                Ok(match self.types.is_array_test(ty) {
                    Some(known) => {
                        self.record_site(s.inst, expr, SiteResolution::FoldBool(known));
                        self.types.boolean_literal(known)
                    }
                    None => Ty::BOOLEAN,
                })
            }
            Expr::ObjectFreeze(value) => {
                if matches!(value.as_ref(), Expr::Array(items, _) if items.is_empty()) {
                    let array = self.types.array(Ty::DYNAMIC);
                    self.record_site(s.inst, value, SiteResolution::TypedArray(array));
                    return Ok(array);
                }
                self.eval_coerced(s, value, Ty::DYNAMIC)
            }
            Expr::SetFunctionPrototype { func, proto, .. } => {
                self.eval_coerced(s, func, Ty::DYNAMIC)?;
                self.eval_coerced(s, proto, Ty::DYNAMIC)
            }
            Expr::ObjectAssign { target, sources } => {
                for expr in std::iter::once(target.as_ref()).chain(sources) {
                    self.eval_coerced(s, expr, Ty::DYNAMIC)?;
                }
                Ok(Ty::DYNAMIC)
            }
            Expr::Compare {
                op, left, right, ..
            } => {
                let (l, r) = (self.eval_expr(s, left)?, self.eval_expr(s, right)?);
                self.clear_site(s.inst, expr);
                let l = self.literal_type(left).unwrap_or(l);
                let r = self.literal_type(right).unwrap_or(r);
                // An unchecked index read may still produce `undefined`: keep those tests.
                let undefined_test = matches!(
                    (left.as_ref(), right.as_ref()),
                    (Expr::TypeOf(_), Expr::String(tag)) | (Expr::String(tag), Expr::TypeOf(_))
                        if tag == "undefined"
                );
                if !undefined_test && let Some(truth) = self.types.compare_literals(*op, l, r) {
                    return Ok(self.types.boolean_literal(truth));
                }
                if matches!(
                    op,
                    CompareOp::Eq | CompareOp::Ne | CompareOp::LooseEq | CompareOp::LooseNe
                ) && l != Ty::BOTTOM
                    && r != Ty::BOTTOM
                    && (self.types.has_func(l) || self.types.has_func(r))
                {
                    if let (TyKind::Func(a), TyKind::Func(b)) =
                        (self.types.kind(l), self.types.kind(r))
                        && (a.template != b.template
                            || !matches!(
                                self.index.view(a.template).kind,
                                TemplateKind::Closure(_)
                            ))
                    {
                        self.record_site(
                            s.inst,
                            expr,
                            SiteResolution::FoldBool(
                                (a == b) == matches!(op, CompareOp::Eq | CompareOp::LooseEq),
                            ),
                        );
                    } else if !matches!(l, Ty::NULL | Ty::VOID) && !matches!(r, Ty::NULL | Ty::VOID)
                    {
                        self.record_coercion(s.inst, left, l, Ty::DYNAMIC);
                        self.record_coercion(s.inst, right, r, Ty::DYNAMIC);
                    }
                }
                Ok(Ty::BOOLEAN)
            }
            Expr::ArrayPush {
                array_id, value, ..
            }
            | Expr::ArrayPushSpread {
                array_id,
                source: value,
            } => {
                let val_ty = self.eval_expr(s, value)?;
                if let Some(arr_ty) = self
                    .index
                    .local_idx(*array_id)
                    .and_then(|l| self.read_local_value(s.inst, l))
                {
                    let def = self.types.strip_nullish(arr_ty).0;
                    self.push_argument(
                        s.inst,
                        def,
                        value,
                        val_ty,
                        matches!(expr, Expr::ArrayPushSpread { .. }),
                    );
                }
                Ok(Ty::NUMBER)
            }
            Expr::Delete(target) => {
                if let Some((object, key)) = hir_compat::member(target) {
                    let obj_ty = self.eval_expr(s, object)?;
                    if let hir_compat::MemberKey::Computed(index, _) = key {
                        self.eval_expr(s, index)?;
                    }
                    self.sparse_writes |= self.type_may_be_array(obj_ty);
                } else {
                    self.eval_children(s, expr, None)?;
                }
                Ok(Ty::BOOLEAN)
            }
            Expr::Update { id, .. } => {
                s.guards.assign(*id);
                if let Some(lidx) = self.index.local_idx(*id) {
                    self.mark_written(s.inst, lidx);
                }
                Ok(Ty::NUMBER)
            }
            _ => {
                if let Some((receiver, call)) = crate::methods::Call::expression(expr) {
                    let (ty, evaluated) = match receiver {
                        crate::methods::CallReceiver::Expression(e) => {
                            (self.eval_expr(s, e)?, Some(e))
                        }
                        crate::methods::CallReceiver::Local(id) => {
                            (self.eval_local_get(s, id)?, None)
                        }
                    };
                    if let Some((first, second)) = call.callback_operands()
                        && let Some(result) =
                            self.eval_callback_method(s, expr, ty, call.method(), first, second)?
                    {
                        return Ok(result);
                    }
                    self.eval_children(s, expr, evaluated)?;
                    return Ok(self.method_result(
                        s.inst,
                        call.method().result_rule(),
                        MethodResultArgs::receiver_only(ty),
                    ));
                }
                if let Some((op, inputs)) = builtins::hir_intrinsic(expr, false) {
                    if op == perry_mir::Intrinsic::JsonDefineProperty {
                        let target = self.boxed_dispatcher(expr.byte_offset().unwrap_or_default());
                        self.record_site(s.inst, expr, SiteResolution::DynamicMember(Some(target)));
                    }
                    use builtins::IntrinsicInput::*;
                    for input in inputs {
                        match input {
                            Dynamic(Some(operand)) => {
                                self.eval_coerced(s, operand, Ty::DYNAMIC)?;
                            }
                            Number(e)
                            | Length(Some(e))
                            | CoerceNumber(e)
                            | Display(e)
                            | Required(e, ..) => {
                                self.eval_expr(s, e)?;
                            }
                            Literal(_) | Dynamic(None) | Length(None) => {}
                        }
                    }
                } else {
                    self.eval_children(s, expr, None)?;
                }
                Ok(builtins::leaf_expr_type(self.ctx, self.types, expr))
            }
        }
    }
}
