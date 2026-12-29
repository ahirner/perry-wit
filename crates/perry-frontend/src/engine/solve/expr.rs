//! Expression, property, collection-constructor, and object-spread evaluation.
use super::*;
use crate::engine::types::{ExprIdx, Fitting, PropertiesId};
use crate::source::constructors;

/// The types of the expressions that the body under evaluation has run.
#[derive(Default)]
pub(super) struct Operands {
    types: IdxVec<ExprIdx, Option<Ty>>,
    evaluated: Vec<ExprIdx>,
}

impl Operands {
    fn get(&self, index: ExprIdx) -> Ty {
        self.types.get(index).copied().flatten().unwrap_or(Ty::BOTTOM)
    }

    fn set(&mut self, index: ExprIdx, ty: Ty) {
        if self.types.slot(index).replace(ty).is_none() {
            self.evaluated.push(index);
        }
    }

    pub(super) fn clear(&mut self) {
        for index in self.evaluated.drain(..) {
            self.types[index] = None;
        }
    }
}

impl<'h, 'a> Solver<'h, 'a> {
    /// The objects of the declared record types that the literal can have, and the one that it
    /// writes.
    pub(super) fn destination(
        &mut self,
        expr: &'h Expr,
        written: &[ObjectProp],
        expected: Option<Ty>,
    ) -> Option<(Ty, Ty)> {
        let target = self.types.strip_nullish(expected?).0;
        let target = (self.types.literal_context(target)).filter(|&ty| ty != Ty::DYNAMIC)?;
        let &(arm, ..) = self.literal_arms(expr, written, target).first()?;
        let object = self.realize(Ty::BOTTOM, arm);
        if self.types.is_open(object) || self.boxed_members(target) {
            return (!self.types.is_open(object)).then_some((object, object));
        }
        let mut objects = Vec::new();
        for arm in self.types.alternatives(target).to_vec() {
            if matches!(
                self.types.layout(arm),
                Some(Layout::Record(_) | Layout::Dictionary(_))
            ) {
                objects.push(self.realize(Ty::BOTTOM, arm));
            }
        }
        Some((self.types.union(&objects), object))
    }

    pub(super) fn contextual_fields(
        &mut self,
        expr: &'h Expr,
        expected: Ty,
    ) -> Option<PropertiesId> {
        let expected = self.declared_type(expected);
        let record = self.types.closed_record(expected);
        if record.is_some() {
            return record;
        }
        let fields = self.index.expressions.object_fields(expr)?;
        let written: Vec<_> = fields
            .map(|(name, _)| self.types.property(name, Ty::NEVER, false))
            .collect();
        let target = self.types.strip_nullish(expected).0;
        match self.literal_arms(expr, &written, target)[..] {
            [(_, fields)] => fields,
            _ => None,
        }
    }

    fn literal_arms(
        &mut self,
        expr: &'h Expr,
        written: &[ObjectProp],
        target: Ty,
    ) -> Vec<(Ty, Option<PropertiesId>)> {
        let record = self.types.object(written, None);
        let fresh = self.fresh_result_type(expr, record);
        let mut arms = Vec::new();
        for arm in self.types.alternatives(target).to_vec() {
            let shape = self.declared_type(arm);
            let fields = match self.types.layout(shape) {
                Some(Layout::Record(fields)) => Some(fields),
                Some(Layout::Dictionary(_)) => None,
                _ => continue,
            };
            let named = |field: &ObjectProp| {
                fields.is_none_or(|fields| {
                    let mut declared = self.types.object_slice(fields).iter();
                    declared.any(|declared| declared.name == field.name)
                })
            };
            if written.iter().all(named) {
                arms.push((arm, fields));
            }
        }
        for fitting in [Fitting::Every, Fitting::Any] {
            let accepting: Vec<_> = (arms.iter().copied())
                .filter(|&(arm, _)| self.types.accepts(arm, fresh, fitting))
                .collect();
            if !accepting.is_empty() {
                return accepting;
            }
        }
        Vec::new()
    }

    fn contextual_branch(&mut self, expr: &Expr, inferred: Ty, other: Ty) -> Ty {
        let (present, _) = self.types.strip_nullish(other);
        // A computed key can choose between a symbol and a specific name. Widening
        // the name to string would make the write reach every numeric index.
        if present == Ty::SYMBOL
            && let Expr::String(name) = expr
        {
            return self.types.literal(self.ctx, name);
        }
        inferred
    }

    /// Keep a literal when its value matters to a test, key or operator.
    pub(super) fn eval_exact(&mut self, s: &mut EvalState, expr: &'h Expr) -> Result<Ty> {
        let ty = self.eval_expr(s, expr)?;
        Ok(self.literal_type(expr).unwrap_or(ty))
    }

    /// The type that `expr` evaluated to in the body under evaluation.
    pub(super) fn operand(&self, expr: &Expr) -> Ty {
        let index = self.index.expressions.index(expr);
        index.map_or(Ty::BOTTOM, |index| self.operands.get(index))
    }

    pub(super) fn complete_value(&mut self, owner: InstanceId, expr: &'h Expr, mut ty: Ty) -> Ty {
        let Some(index) = self.index.expressions.index(expr) else {
            return ty;
        };
        if ty != Ty::BOTTOM {
            self.record_effects(owner, index, expr, ty);
        }
        if !self.index.in_runtime(self.instances[owner].template)
            && self.array_annotation(ty)
            && self.reconfigured_array(owner, ty)
        {
            self.push_element(ty, Ty::DYNAMIC);
            self.record_coercion(owner, expr, ty, Ty::DYNAMIC);
            let entry = self.inst_sites[owner].entry(index, SiteEntry::default);
            // A list has no storage for sparse items.
            if matches!(
                expr,
                Expr::Array(..) | Expr::ArraySpread(_) | Expr::New { .. }
            ) {
                entry.resolution = Some(SiteResolution::ResultType(Ty::DYNAMIC));
            } else {
                entry.protocol = true;
            }
            ty = Ty::DYNAMIC;
        }
        self.note_receiver(owner, expr, ty);
        self.operands.set(index, ty);
        ty
    }

    fn reconfigured_array(&mut self, reader: InstanceId, array: Ty) -> bool {
        let length = Property::Field(self.types.intern_name("length"));
        [Property::Element, length]
            .into_iter()
            .any(|key| self.changed(reader, array, Probe::Descriptor(key)))
    }

    pub(super) fn literal_type(&mut self, expr: &Expr) -> Option<Ty> {
        Some(match expr {
            Expr::String(text) => self.types.literal(self.ctx, text),
            Expr::Number(n) => self.types.number_literal(*n),
            Expr::Integer(n) => self.types.number_literal(*n as f64),
            Expr::Bool(b) => self.types.boolean_literal(*b),
            _ => return None,
        })
    }

    pub(super) fn function_value(
        &mut self,
        inst: InstanceId,
        identity: FuncIdentity,
    ) -> Result<FunctionValue> {
        if self.facts.query(inst, Flag::Dynamic(identity.template)) {
            let ty = self.types.func(identity);
            self.mark_escaping_env(ty);
            Ok(FunctionValue::Boxed(self.boxed_arm(identity, inst)?))
        } else {
            Ok(FunctionValue::Typed(identity))
        }
    }

    /// A function value: static until its template becomes dynamic, then a boxed `FUNCTION`
    /// created here, so each evaluation of a function expression has its own identity.
    fn boxed_value(
        &mut self,
        s: &mut EvalState,
        expr: &Expr,
        identity: FuncIdentity,
    ) -> Result<Ty> {
        let FunctionValue::Boxed(arm) = self.function_value(s.inst, identity)? else {
            return Ok(self.types.func(identity));
        };
        self.record_site(s.inst, expr, SiteResolution::Boxed { arm, env: None });
        Ok(Ty::DYNAMIC)
    }

    pub(super) fn eval_expr(&mut self, s: &mut EvalState, expr: &'h Expr) -> Result<Ty> {
        self.eval_expected(s, expr, None)
    }

    pub(super) fn eval_expected(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        expected: Option<Ty>,
    ) -> Result<Ty> {
        self.eval_with(s, expr, expected, |_, value| Ok(value))
    }

    pub(super) fn eval_with<R>(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        expected: Option<Ty>,
        consume: impl FnOnce(&mut Self, Ty) -> Result<R>,
    ) -> Result<R> {
        let site = self.index.expressions.index(expr);
        let previous_site = (self.facts.subscriptions.active).replace((s.inst, site));
        if let Some(site) = site
            && let Some(entry) = self.inst_sites[s.inst].get_mut(site)
        {
            entry.narrowed = None;
            if matches!(expr, Expr::LocalGet(_))
                && matches!(entry.resolution, Some(SiteResolution::Literal(_)))
            {
                entry.resolution = None;
            }
        }
        let previous = s.current_span;
        s.current_span = self.hir.locations.expression_span(expr).or(previous);
        let result = self.eval_value(s, expr, expected).and_then(|ty| {
            let ty = self.created(s.inst, expr, ty);
            if self.is_boxed(ty) {
                self.make_dynamic(ty);
            }
            let value = self.complete_value(s.inst, expr, ty);
            self.record_function(s.inst, expr, value);
            consume(self, value)
        });
        s.current_span = previous;
        self.facts.subscriptions.active = previous_site;
        if let Some(site) = site {
            self.finish_writes(s.inst, site, expr);
        }
        result
    }

    fn record_function(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) {
        let Some(site) = self.index.expressions.index(expr) else {
            return;
        };
        let function = match self.types.callee(ty) {
            Some(Callee::Body(identity))
                if identity.zero_sized(&self.index.capture_free_templates) =>
            {
                Some(identity)
            }
            _ => None,
        };
        if function.is_some() {
            self.inst_sites[inst]
                .entry(site, SiteEntry::default)
                .function = function;
        } else if let Some(entry) = self.inst_sites[inst].get_mut(site) {
            entry.function = None;
        }
    }

    pub(super) fn eval_coerced(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        destination: Ty,
    ) -> Result<Ty> {
        let ty = self.eval_expr(s, expr)?;
        self.record_coercion(s.inst, expr, ty, destination);
        Ok(ty)
    }

    fn assign_binding(
        &mut self,
        s: &mut EvalState,
        local: Option<LocalIdx>,
        value: &'h Expr,
    ) -> Result<Ty> {
        let declared = local.and_then(|local| self.explicit_local(s.inst, local));
        let context = declared.or_else(|| {
            let held = self.read_local_value(s.inst, local?)?;
            (self.types.names_object(held)).then(|| self.declared_type(held))
        });
        let stored = self.eval_expected(s, value, context)?;
        if let Some(local) = local {
            self.store_local(s, local, stored, declared)?;
            if let Some(held) = self.read_local_value(s.inst, local) {
                self.record_coercion(s.inst, value, stored, held);
            }
        }
        Ok(stored)
    }

    fn explicit_local(&mut self, inst: InstanceId, local: LocalIdx) -> Option<Ty> {
        (self.index.locals.rows[local].flags.is_explicit())
            .then(|| self.declared_local(inst, local))
    }

    fn store_local(
        &mut self,
        s: &mut EvalState,
        lidx: LocalIdx,
        val_ty: Ty,
        declared: Option<Ty>,
    ) -> Result<()> {
        let Some(existing) = self.read_local_value(s.inst, lidx) else {
            return Ok(());
        };
        let local = &self.index.locals.rows[lidx];
        if local.declared_dynamic() {
            // An `any` or `unknown` binding keeps its first value's type until a
            // write of another type makes it hold dynamic values.
            if val_ty != Ty::BOTTOM {
                let [current, next] = [existing, val_ty].map(|ty| self.types.widened(ty));
                let joined = match self.types.join(current, next) {
                    joined if joined == current || self.types.object_of(joined).is_some() => joined,
                    _ => Ty::DYNAMIC,
                };
                self.write_local_value(s, lidx, joined)?;
            }
        } else if declared.is_none_or(|ty| !self.fixes_slot(ty)) {
            let placed = declared.map_or(val_ty, |declared| self.stored_layout(declared, val_ty));
            let incoming = self.types.normalize_for_storage(placed);
            let joined = self.types.join(existing, incoming);
            self.write_local_value(s, lidx, joined)?;
        }
        Ok(())
    }

    /// Strict operators evaluate left to right before invoking either conversion.
    pub(super) fn eval_operator_inputs(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        inputs: [&'h Expr; 2],
    ) -> Result<Option<[Ty; 2]>> {
        let mut types = [Ty::BOTTOM; 2];
        for (arm, (ty, input)) in types.iter_mut().zip(inputs).enumerate() {
            *ty = self.eval_exact(s, input)?;
            if *ty == Ty::NEVER {
                self.record_site(s.inst, expr, SiteResolution::Selected(arm));
                return Ok(None);
            }
        }
        Ok(Some(types))
    }

    fn eval_value(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        expected: Option<Ty>,
    ) -> Result<Ty> {
        // A global binding reaches its homes. The global object as a receiver reaches none, and
        // in the runtime module it takes names that the callers reach.
        if let Some(name) = hir_compat::global_name(expr)
            && (name != "globalThis" || !self.index.in_runtime(self.instances[s.inst].template))
        {
            if name == "globalThis"
                && let Some(site) = self.index.expressions.index(expr)
                && let Some(names) = self.index.global_keys.get(&site)
            {
                for &key in names {
                    self.global_binding(s.inst, key)?;
                }
            } else {
                self.facts.reach(Homes::binding(name));
            }
        }
        if hir_compat::redundant_brand(expr) {
            return Ok(Ty::VOID);
        }
        if hir_compat::global_receiver(expr) {
            if !matches!(expr, Expr::GlobalGet(0)) {
                self.facts.flags.uses_global_this = true;
            }
            return Ok(Ty::DYNAMIC);
        }
        if let Some(template) = self
            .index
            .builtin(expr)
            .or_else(|| self.index.prototype_function(expr))
        {
            let identity = template.uncaptured();
            let ty = self.types.func(identity);
            self.make_dynamic(ty);
            return self.boxed_value(s, expr, identity);
        }
        if let Some(record) = self.index.locals.expression(expr) {
            return match record {
                hir_compat::RecordExpr::Value(inner) => self.eval_expr(s, inner),
                hir_compat::RecordExpr::Payload(_, inner) => {
                    let ty = self.eval_expr(s, inner)?;
                    let resolved = self.settled(ty);
                    match self.iteration_of(s.inst, resolved, inner)? {
                        Iteration::Protocol => Ok(Ty::DYNAMIC),
                        Iteration::Native(None) if resolved != Ty::OPEN => {
                            self.record_coercion(s.inst, inner, ty, Ty::DYNAMIC);
                            Ok(Ty::DYNAMIC)
                        }
                        Iteration::Native(_) => Ok(ty),
                    }
                }
                hir_compat::RecordExpr::RequireObject(inner) => {
                    let ty = self.eval_expr(s, inner)?;
                    Ok(self.types.strip_nullish(ty).0)
                }
                hir_compat::RecordExpr::Length(src) => {
                    self.eval_expr(s, src)?;
                    Ok(Ty::NUMBER)
                }
                hir_compat::RecordExpr::Close { source, done, .. } => {
                    let src_ty = self.eval_expr(s, source)?;
                    let resolved = self.settled(src_ty);
                    self.iteration_of(s.inst, resolved, source)?;
                    self.eval_expr(s, done)?;
                    Ok(Ty::VOID)
                }
                hir_compat::RecordExpr::RestAppend(array, item) => {
                    let ty = self.eval_expr(s, array)?;
                    self.eval_expr(s, item)?;
                    self.append_slot(s.inst, array, item);
                    Ok(ty)
                }
            };
        }
        let declared = self.index.expressions.declared(expr);
        if let Some(SiteResolution::Literal(value)) = declared {
            return self.eval_value(s, value, expected);
        }
        if let Some(SiteResolution::Regex(mut literal)) = declared {
            if let Some(args) = constructors::regexp(expr) {
                let mut operands = [Ty::VOID; 2];
                for (ty, expr) in operands.iter_mut().zip([args.pattern, args.flags]) {
                    if let Some(expr) = expr {
                        *ty = self.eval_exact(s, expr)?;
                    }
                }
                for arg in args.extra {
                    self.eval_expr(s, arg)?;
                }
                if operands.contains(&Ty::BOTTOM) {
                    return Ok(Ty::BOTTOM);
                }
                let [pattern, flags] = operands;
                let text = |ty| match self.types.kind(ty) {
                    TyKind::Void => Some(String::new()),
                    TyKind::Literal(name) => Some(name.get(self.ctx).clone()),
                    _ => None,
                };
                literal = text(pattern).zip(text(flags)).map(|(pattern, flags)| {
                    perry_mir::RegexLiteral::intern(self.ctx, pattern, flags)
                });
                self.record_site(s.inst, expr, SiteResolution::Regex(literal));
                if flags == Ty::VOID && matches!(self.types.kind(pattern), TyKind::Regex(_)) {
                    return Ok(pattern);
                }
                if literal.is_none() {
                    if !matches!(self.types.kind(pattern), TyKind::Regex(_)) {
                        self.convert_to_primitive(s.inst, pattern)?;
                    }
                    self.convert_to_primitive(s.inst, flags)?;
                    let error = self.types.native(Home::ErrorPrototype);
                    self.raise_type(error);
                }
            }
            let shape = literal
                .map(|literal| literal.shape(self.ctx))
                .transpose()
                .map_err(|error| {
                    let template = self.index.view(self.instances[s.inst].template);
                    let locations = &self.hir.locations;
                    let error = locations
                        .annotate_expression(error, expr)
                        .with_fallback_span(locations.function_span(&template.name));
                    attach_inst_chain(&self.instances, self.index, locations, error, s.inst)
                })?
                .unwrap_or_default();
            return Ok(self.types.regex(shape));
        }
        if let Some(constructor) = constructors::collection(expr) {
            return self.eval_collection_constructor(s, expr, constructor, expected);
        }
        if let Some(decision) = declared
            && let Some(args) = hir_compat::call_arguments(expr)
        {
            match decision {
                SiteResolution::Static(method) => {
                    return self.eval_static_call(s, expr, method, args);
                }
                SiteResolution::Import(id, kind) => {
                    let types = self.import_arguments(s, id, kind, args)?;
                    return Ok(
                        if types.contains(&Ty::BOTTOM)
                            && matches!(expr, Expr::StaticMethodCall { .. })
                        {
                            Ty::BOTTOM
                        } else {
                            self.import_result(id, kind)
                        },
                    );
                }
                _ => {}
            }
        }
        if let Some(lookup) = hir_compat::GlobalLookup::of(expr) {
            self.global_binding(s.inst, lookup.name)?;
            self.demand_runtime(s.inst, Runtime::GlobalBinding)?;
            return Ok(Ty::DYNAMIC);
        }
        if let Some((local, _, value)) = hir_compat::checked_local(expr) {
            let result = value.map_or(Ok(Ty::VOID), |value| self.eval_expr(s, value))?;
            self.eval_local_get(s, local, None)?;
            return Ok(result);
        }
        if let Some(args) = hir_compat::clone_arguments(expr) {
            let [source] = args else {
                return Err(Diagnostic::new(
                    codes::TYPE_MISMATCH,
                    "structuredClone requires one argument",
                ));
            };
            let input = self.eval_expr(s, source)?;
            let native = self.types.kind(input).is_array();
            self.plan_runtime_call(s.inst, Runtime::CloneData, &[(source, input)])?;
            self.box_function(s.inst, source, input);
            if native {
                self.record_site(s.inst, expr, SiteResolution::TypedArray(input));
            } else if input == Ty::DYNAMIC {
                self.record_site(s.inst, expr, SiteResolution::DynamicData(DataSource::Clone));
            }
            return Ok(input);
        }
        if let Some(call) = SourceCall::of(expr)
            && !(matches!(expr, Expr::New { .. }) && self.referenced_class(expr).is_some())
        {
            return self.eval_call(s, call);
        }
        if let Some(reference) = hir_compat::Reference::of(expr) {
            return self.eval_member(s, expr, reference);
        }
        match expr {
            Expr::WellKnownSymbol("toStringTag") => {
                self.facts.flags.reads_to_string_tag = true;
                Ok(Ty::SYMBOL)
            }
            Expr::LocalGet(id) => {
                self.clear_site(s.inst, expr);
                self.eval_local_get(s, *id, Some(expr))
            }
            Expr::LocalSet(..) if self.index.locals.is_release(expr) => Ok(Ty::VOID),
            Expr::LocalSet(id, value) => self.assign_binding(s, self.index.local_idx(*id), value),
            Expr::StaticFieldSet { value, .. } => match self.index.expressions.static_field(expr) {
                Some((local, Some(_))) => {
                    self.initialize_binding(s, local, Some(value))?;
                    Ok(self.operand(value))
                }
                Some((local, None)) => self.assign_binding(s, Some(local), value),
                None => {
                    let key = self.eval_coerced(s, value, Ty::DYNAMIC)?;
                    self.convert_to_primitive(s.inst, key)?;
                    Ok(key)
                }
            },
            expr if let Some((name, object)) = hir_compat::PrivateName::of(expr) => {
                self.eval_private(s, expr, name, object)
            }
            expr if let Some((_, op)) = hir_compat::class_op(expr)
                && let Some(id) = self.referenced_class(expr) =>
            {
                self.eval_class_op(s, expr, id, op)
            }
            Expr::RegisterClassCaptures { captures, .. }
            | Expr::RefreshClassExprCaptures { captures, .. } => {
                if let Expr::RefreshClassExprCaptures { class_value, .. } = expr {
                    self.eval_expr(s, class_value)?;
                }
                self.eval_captures(s, captures)?;
                Ok(Ty::VOID)
            }
            Expr::ClassEnvGet { .. } => Ok(Ty::DYNAMIC),
            Expr::ClassCaptureValue { fallback, .. } => fallback
                .as_deref()
                .map_or(Ok(Ty::DYNAMIC), |e| self.eval_expr(s, e)),
            Expr::ClassEnvSet { value, .. } => self.eval_coerced(s, value, Ty::DYNAMIC),
            Expr::InstanceOf {
                expr: value,
                ty,
                ty_expr,
                ..
            } => {
                let (class, binding) = hir_compat::instance_class(ty, ty_expr.as_deref());
                self.eval_instance_of(s, expr, value, class, binding)
            }
            Expr::LinkGeneratorPrototype {
                obj,
                fixed_state: true,
                ..
            } => {
                if let Expr::Closure { func_id, .. } = obj.as_ref()
                    && let Some(step) = self.index.template_of_func(*func_id)
                {
                    for &local in self.index.template_captures(step) {
                        let info = self.index.locals.rows[local];
                        if info.owner == self.instances[s.inst].template
                            && info.untyped()
                            && info.rebinding == Rebinding::External
                        {
                            self.write_local_value(s, local, Ty::DYNAMIC)?;
                        }
                    }
                }
                self.eval_coerced(s, obj, Ty::DYNAMIC)?;
                let driver = if self.index.view(self.instances[s.inst].template).generator
                    == Some(builtins::GeneratorKind::Async)
                {
                    let target = self.runtime_instance(Runtime::AsyncGenerator, Some(s.inst))?;
                    // The prototype methods dispatch through the returned closure.
                    let resume = self.read_slot(s.inst, self.instances[target].return_loc);
                    self.make_dynamic(resume);
                    Some(target)
                } else {
                    None
                };
                self.record_site(s.inst, expr, SiteResolution::Generator { driver });
                Ok(Ty::DYNAMIC)
            }
            Expr::This => Ok(match s.receiver {
                Some(Receiver::Class(c)) => self.instance_type(s.inst, c),
                Some(Receiver::Object(ty)) => ty,
                None => Ty::VOID,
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
                let identity = self.closure_identity(s.inst, template);
                let ty = self.types.func(identity);
                if self.index.view(template).captures_this && s.receiver.is_some() {
                    self.mark_escaping_env(ty);
                }
                self.record_site(s.inst, expr, SiteResolution::Closure(identity));
                if self.facts.query(s.inst, Flag::Escape(template)) {
                    for &local in self.index.template_captures(template) {
                        if let Some(cap_ty) = self.read_local_value(s.inst, local) {
                            self.mark_escaping_env(cap_ty);
                        }
                    }
                }
                self.boxed_value(s, expr, identity)
            }
            Expr::Binary {
                op, left, right, ..
            } => {
                let Some(operands) = self.eval_operator_inputs(s, expr, [left, right])? else {
                    return Ok(Ty::NEVER);
                };
                let op = builtins::Binary::from(*op);
                self.eval_operator(s.inst, expr, operands, op.hint(), |solver, operands| {
                    op.result(solver.ctx, solver.types, operands)
                })
            }
            Expr::Unary { op, operand } => {
                let ty = self.eval_expr(s, operand)?;
                if ty == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                if *op == perry_hir::ir::UnaryOp::Not {
                    if let Some(truth) = self.types.truth(self.ctx, ty, false) {
                        return Ok(self.types.boolean_literal(!truth));
                    }
                    return Ok(Ty::BOOLEAN);
                }
                // A numeric operator converts its operand with ToPrimitive.
                self.eval_operator(s.inst, expr, [ty], "number", |solver, [ty]| {
                    if *op == perry_hir::ir::UnaryOp::Pos {
                        Ty::NUMBER
                    } else {
                        solver.numeric_result(ty)
                    }
                })
            }
            // The message converts with ToString, and the cause and options are stored where
            // dynamic code reads them.
            Expr::ErrorNew(Some(message), _)
            | Expr::TypeErrorNew(message, _)
            | Expr::RangeErrorNew(message, _)
            | Expr::ReferenceErrorNew(message, _)
            | Expr::SyntaxErrorNew(message, _) => {
                let message = self.eval_expr(s, message)?;
                self.convert_to_primitive(s.inst, message)?;
                Ok(builtins::leaf_expr_type(self.ctx, self.types, expr))
            }
            Expr::ErrorNewWithCause {
                message,
                cause: options,
                ..
            }
            | Expr::ErrorNewWithOptions {
                message, options, ..
            } => {
                let message = self.eval_expr(s, message)?;
                self.convert_to_primitive(s.inst, message)?;
                self.eval_coerced(s, options, Ty::DYNAMIC)?;
                Ok(builtins::leaf_expr_type(self.ctx, self.types, expr))
            }
            // The keys of an object include its methods.
            Expr::ObjectKeys(object) | Expr::ForInKeys(object) => {
                let ty = self.eval_expr(s, object)?;
                if matches!(ty, Ty::BOTTOM | Ty::NEVER) {
                    return Ok(ty);
                }
                self.box_own_properties(ty);
                let ty = builtins::leaf_expr_type(self.ctx, self.types, expr);
                self.fresh_array(s.inst, expr, ty)
            }
            Expr::Logical {
                op, left, right, ..
            } => {
                let l = self.eval_expr(s, left)?;
                if l == Ty::NEVER {
                    self.record_site(s.inst, expr, SiteResolution::Selected(0));
                    return Ok(l);
                }
                if let Some(test) = self.types.truth(self.ctx, l, *op == LogicalOp::Coalesce) {
                    let right_selected = if *op == LogicalOp::Or { !test } else { test };
                    self.record_site(
                        s.inst,
                        expr,
                        SiteResolution::Selected(usize::from(right_selected)),
                    );
                    return if right_selected {
                        self.eval_expected(s, right, expected)
                    } else {
                        Ok(l)
                    };
                }
                let depth = self.guards.branch();
                if matches!(op, LogicalOp::And | LogicalOp::Or) {
                    self.guards.condition(left, *op == LogicalOp::And);
                }
                let start = self.guards.branch();
                let r = self.eval_expected(s, right, expected)?;
                self.guards.finish_logical(left, depth, start);
                let r = match op {
                    LogicalOp::Coalesce | LogicalOp::Or => self.contextual_branch(right, r, l),
                    LogicalOp::And => r,
                };
                let res = builtins::logical_result(self.types, *op, l, r);
                self.share_slot(res);
                self.record_site(s.inst, expr, SiteResolution::ResultType(res));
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
                    return self.eval_expected(
                        s,
                        if truth { then_expr } else { else_expr },
                        expected,
                    );
                }
                let branch = self.guards.branch();
                self.guards.condition(condition, true);
                let mut then_ty = self.eval_expected(s, then_expr, expected)?;
                let then_arm = self.guards.other_arm(branch);
                self.guards.condition(condition, false);
                let mut else_ty = self.eval_expected(s, else_expr, expected)?;
                self.guards.join(branch, then_arm, true, true);
                then_ty = self.contextual_branch(then_expr, then_ty, else_ty);
                else_ty = self.contextual_branch(else_expr, else_ty, then_ty);
                let joined = self.types.join(then_ty, else_ty);
                self.share_slot(joined);
                self.record_site(s.inst, expr, SiteResolution::ResultType(joined));
                self.record_coercion(s.inst, then_expr, then_ty, joined);
                self.record_coercion(s.inst, else_expr, else_ty, joined);
                Ok(joined)
            }
            Expr::Void(operand) => {
                self.eval_expr(s, operand)?;
                Ok(Ty::VOID)
            }
            Expr::Sequence(parts) if let Some(items) = hir_compat::const_tuple(parts) => {
                self.tuple_literal(s, expr, items, None)
            }
            Expr::Sequence(parts) => {
                let mut last = Ty::VOID;
                for part in parts {
                    last = self.eval_exact(s, part)?;
                    if last == Ty::NEVER {
                        break;
                    }
                }
                Ok(last)
            }
            Expr::ScopedTemp { id, value, body } => {
                let val_ty = self.eval_expr(s, value)?;
                if let Some(lidx) = self.index.local_idx(*id) {
                    self.write_local_value(s, lidx, val_ty)?;
                    self.note_initializer(lidx, value);
                }
                self.eval_expected(s, body, expected)
            }
            Expr::Await(promise, _) => self.eval_await(s, expr, promise),
            Expr::ProcessNextTick { .. } => Err(self.annotate_expr_error(
                s,
                Diagnostic::unsupported("process.nextTick is not supported"),
                0,
            )),
            Expr::Array(elements, _) => {
                let array = self.array_literal(s, expr, elements, expected)?;
                if let Some(declared) = expected {
                    self.annotate_lists(declared, array);
                }
                Ok(array)
            }
            Expr::ArraySpread(items) => self.eval_array_spread(s, expr, items),
            Expr::Object(_) | Expr::ObjectSpread { .. } | Expr::New { .. }
                if let Some(pairs) = self.index.expressions.object_fields(expr) =>
            {
                let ty = self.eval_object_fields(s, expr, pairs, expected)?;
                if self.types.is_open(ty) || self.empty_record(ty) {
                    self.clear_site(s.inst, expr);
                } else {
                    self.record_site(s.inst, expr, SiteResolution::ResultType(ty));
                }
                Ok(ty)
            }
            Expr::ObjectSpread { parts } => {
                if parts
                    .iter()
                    .any(|part| matches!(part, perry_hir::ir::ObjectPart::Spread(_)))
                {
                    self.plan_copy(s.inst, false)?;
                }
                let ty = self.eval_object_spread(s, expr, parts, expected)?;
                self.record_site(s.inst, expr, SiteResolution::ResultType(ty));
                Ok(ty)
            }
            Expr::ObjectRest {
                object,
                exclude_keys,
                computed_keys,
            } => {
                self.clear_site(s.inst, expr);
                self.plan_copy(
                    s.inst,
                    !exclude_keys.is_empty() || !computed_keys.is_empty(),
                )?;
                let src = self.eval_expr(s, object)?;
                for key in computed_keys {
                    self.eval_expr(s, key)?;
                }
                if matches!(src, Ty::BOTTOM | Ty::NEVER) {
                    return Ok(src);
                }
                let (stripped, _) = self.types.strip_nullish(src);
                self.box_own_properties(stripped);
                if stripped == Ty::DYNAMIC || !computed_keys.is_empty() {
                    return Ok(Ty::DYNAMIC);
                }
                if let Some(src_props) = self.copy_shape(s.inst, stripped) {
                    let kept: Vec<_> = src_props
                        .into_iter()
                        .filter(|p| {
                            !exclude_keys
                                .iter()
                                .any(|k| k == self.types.name_str(p.name))
                        })
                        .collect();
                    let ty = self.closed_object(s.inst, expr, kept, None)?;
                    self.record_site(s.inst, expr, SiteResolution::ResultType(ty));
                    return Ok(ty);
                }
                Ok(if self.types.is_open(stripped) {
                    Ty::OPEN
                } else {
                    Ty::DYNAMIC
                })
            }
            Expr::StringCoerce(object) | Expr::TemplateStringCoerce(object) => {
                self.eval_string_coerce(s, expr, object)
            }
            Expr::JsonStringify(value) | Expr::JsonStringifyFull(value, ..) => {
                self.eval_stringify(s, expr, value)
            }
            Expr::JsonParse(text)
            | Expr::JsonParseTyped { text, .. }
            | Expr::JsonParseWithReviver(text, _) => {
                let input = self.eval_expr(s, text)?;
                self.convert_to_primitive(s.inst, input)?;
                if let Expr::JsonParseWithReviver(_, reviver) = expr {
                    self.eval_expr(s, reviver)?;
                }
                if let Expr::JsonParseTyped { ty, .. } = expr {
                    let ty = self.written(s.inst, ty);
                    let ty = self.types.dynamic_any(ty);
                    self.record_site(s.inst, expr, SiteResolution::ResultType(ty));
                    Ok(ty)
                } else {
                    let context = expected.and_then(|ty| self.types.literal_context(ty));
                    let ty = context.unwrap_or(Ty::DYNAMIC);
                    if ty == Ty::DYNAMIC && matches!(expr, Expr::JsonParse(_)) {
                        self.record_site(
                            s.inst,
                            expr,
                            SiteResolution::DynamicData(DataSource::Text),
                        );
                    }
                    Ok(ty)
                }
            }
            Expr::StaticFieldGet { .. } => match self.index.expressions.static_field(expr) {
                Some((local, _)) => self.read_binding(s, local, Some(expr)),
                None => Ok(Ty::OPEN),
            },
            Expr::New {
                class_name,
                type_args,
                byte_offset,
                ..
            } => self.eval_new(s, expr, class_name, type_args, *byte_offset),
            _ if let Some(member) = hir_compat::super_member(expr) => {
                use hir_compat::{MemberKey, SuperAccess};
                let home = if let Some((home, receiver)) = member.home {
                    self.eval_coerced(s, receiver, Ty::DYNAMIC)?;
                    self.eval_coerced(s, home, Ty::DYNAMIC)?;
                    SuperPlan::Captured
                } else if let Some(class) = self.referenced_class(expr) {
                    self.facts.escape_constructor(self.index, class);
                    SuperPlan::Static(self.materialize_class(s.inst, class)?)
                } else {
                    let template = self.instances[s.inst].template;
                    let class = self
                        .index
                        .view(template)
                        .class_environment()
                        .or_else(|| self.index.captured_class(template));
                    SuperPlan::Instance(class)
                };
                match member.key {
                    MemberKey::Named(name, _) => {
                        self.member_type(s.inst, expr, Ty::DYNAMIC, name, None)?;
                    }
                    MemberKey::Computed(key, _) => {
                        let ty = self.eval_coerced(s, key, Ty::DYNAMIC)?;
                        self.record_key(s.inst, Ty::DYNAMIC, (member.key, ty), MemberRead::Exact);
                        self.convert_to_primitive(s.inst, ty)?;
                    }
                }
                self.facts.flags.reads_prototype = true;
                if let SuperAccess::Set(_) = member.access {
                    self.demand_runtime(s.inst, Runtime::SetSuper)?;
                }
                for arg in member.access.arguments() {
                    self.eval_coerced(s, arg, Ty::DYNAMIC)?;
                }
                self.boxed_dispatcher();
                self.record_site(s.inst, expr, SiteResolution::Super(home));
                Ok(Ty::DYNAMIC)
            }
            _ if let Some(args) = hir_compat::super_arguments(expr) => {
                if let Some(parent) = self.instances[s.inst]
                    .receiver
                    .and_then(Receiver::class)
                    .and_then(|class| self.class_insts[class].parent)
                {
                    let mut inputs = (Vec::new(), None);
                    for (argument, mode) in args.inputs() {
                        let ty = self.push_input(s, &mut inputs, argument, mode, None)?;
                        self.record_coercion(s.inst, argument, ty, Ty::DYNAMIC);
                    }
                    self.bind_constructor(
                        parent,
                        &inputs.0,
                        classes::Construction::Super(s.inst, inputs.1),
                    );
                } else {
                    for (argument, _) in args.inputs() {
                        self.eval_coerced(s, argument, Ty::DYNAMIC)?;
                    }
                }
                self.boxed_dispatcher();
                self.record_site(s.inst, expr, SiteResolution::Super(SuperPlan::Construct));
                Ok(Ty::DYNAMIC)
            }
            Expr::NativeMethodCall {
                object,
                method,
                args,
                ..
            } => {
                if let Some(value) = hir_compat::is_uint8_array(expr) {
                    return self.eval_brand_test(s, expr, value, "Uint8Array");
                }
                if let Some((op, inputs)) = builtins::hir_intrinsic(expr, false) {
                    self.eval_intrinsic(s, op.kind(), inputs)?;
                    return Ok(builtins::leaf_expr_type(self.ctx, self.types, expr));
                }
                let arg_tys = self.eval_args(s, args)?;
                if hir_compat::is_response_json(expr) {
                    if let Some(&init_ty) = arg_tys.get(1) {
                        self.demand_response_init_hooks(s.inst, init_ty)?;
                    }
                    return Ok(self.types.native(Home::ResponsePrototype));
                }
                if hir_compat::is_writable_to_web(expr) {
                    return Ok(self.types.native(Home::WritableStreamPrototype));
                }
                if let Some(obj) = object {
                    let obj_ty = self.eval_expr(s, obj)?;
                    if obj_ty == Ty::BOTTOM {
                        return Ok(Ty::BOTTOM);
                    }
                    let (stripped, _) = self.types.strip_nullish(obj_ty);
                    let function = self.member_function(stripped, BuiltinKey::Name(method))?;
                    let function = match function {
                        None if args.is_empty() => {
                            self.member_function(stripped, BuiltinKey::Getter(method))?
                        }
                        _ => function,
                    };
                    if let Some(template) = function {
                        return self.member_call(
                            s.inst,
                            expr,
                            template,
                            Some(stripped),
                            (arg_tys, None),
                        );
                    }
                    if hir_compat::is_array_insertion(method)
                        && self.push_values(s.inst, stripped, args, &arg_tys)
                    {
                        return Ok(Ty::NUMBER);
                    }
                }
                self.check_host_arguments(s, method, &arg_tys, 0)?;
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
            Expr::TypeOf(operand) => self.eval_typeof(s, expr, operand),
            Expr::ArrayIsArray(value) => self.eval_brand_test(s, expr, value, "Array"),
            Expr::ObjectFreeze(value)
            | Expr::ObjectSeal(value)
            | Expr::ObjectPreventExtensions(value) => {
                if matches!(value.as_ref(), Expr::Array(items, _) if items.is_empty()) {
                    return self.created_array(s.inst, value, Ty::DYNAMIC);
                }
                self.eval_coerced(s, value, Ty::DYNAMIC)
            }
            Expr::SetFunctionPrototype { func, proto, .. } => {
                self.eval_coerced(s, func, Ty::DYNAMIC)?;
                self.eval_coerced(s, proto, Ty::DYNAMIC)
            }
            Expr::ObjectAssign { target, sources } => {
                self.note_dynamic_mutation(s.inst);
                // The target is dynamic where the sources' keys are written.
                self.note_element_write(Ty::DYNAMIC);
                self.eval_coerced(s, target, Ty::DYNAMIC)?;
                for expr in sources {
                    self.eval_coerced(s, expr, Ty::DYNAMIC)?;
                }
                self.plan_runtime_call(s.inst, Runtime::Assign, &[])?;
                Ok(Ty::DYNAMIC)
            }
            Expr::Compare {
                op, left, right, ..
            } => self.eval_compare(s, expr, *op, left, right),
            Expr::ObjectIs(a, b) => self.eval_compare(s, expr, CompareOp::Eq, a, b),
            Expr::Delete(_) => {
                self.eval_children(s, expr, &[])?;
                Ok(Ty::BOOLEAN)
            }
            Expr::In {
                property: key,
                object,
            }
            | Expr::ObjectHasOwn(object, key) => self.eval_presence(s, expr, object, key),
            Expr::Update { id, .. } => {
                let prev = self.eval_local_get(s, *id, None)?;
                let updated = self.coerce_numeric(s.inst, prev)?;
                if let Some(local) = self.index.local_idx(*id) {
                    let declared = self.explicit_local(s.inst, local);
                    self.store_local(s, local, updated, declared)?;
                }
                Ok(updated)
            }
            _ => {
                if let Expr::NumberCoerce(operand) = expr {
                    let ty = self.eval_expr(s, operand)?;
                    self.convert_to_primitive(s.inst, ty)?;
                    return Ok(Ty::NUMBER);
                }
                if let Some((op, inputs)) = builtins::hir_intrinsic(expr, false) {
                    self.eval_intrinsic(s, op.kind(), inputs)?;
                } else {
                    self.eval_children(s, expr, &[])?;
                }
                let ty = builtins::leaf_expr_type(self.ctx, self.types, expr);
                self.fresh_array(s.inst, expr, ty)
            }
        }
    }
}
