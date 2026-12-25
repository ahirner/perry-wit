//! Class instances and the operations of class definitions.
use super::*;

pub(super) enum Construction<'a> {
    Direct(InstanceId, &'a [Expr]),
    Super(InstanceId, Option<usize>),
    Dynamic(InstanceId),
    Resource,
}

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn class_call(
        &mut self,
        inst_id: InstanceId,
        call: SourceCall<'h>,
        template: TemplateId,
        receiver: Option<ClassInstId>,
        inputs: &[Ty],
    ) -> Result<Ty> {
        if inputs.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let view = self.index.view(template);
        let explicit = self.eval_type_args(inst_id, call.type_args);
        let (target, ret) = self.request_call(
            InstanceReq::new(template, view.accepted_inputs(inputs), Some(inst_id))
                .receiver(receiver.map(Receiver::Class))
                .type_args(&explicit)
                .at(call.offset),
        )?;
        self.check_callback_params(inst_id, target, inputs, call.offset)?;
        let call_target = FunctionTarget::Direct(target).call(receiver.is_some());
        self.record_site(inst_id, call.site, SiteResolution::Call(call_target));
        Ok(ret)
    }

    pub(super) fn referenced_class(&self, expr: &Expr) -> Option<ClassId> {
        self.index.expressions.symbol(self.decls, expr)?.class_id()
    }

    pub(super) fn resolve_class_inst(
        &mut self,
        inst_id: InstanceId,
        stripped: Ty,
        byte_offset: u32,
    ) -> Result<Option<ClassInstId>> {
        match self.types.kind(stripped) {
            TyKind::ClassInst(id) => Ok(Some(id)),
            TyKind::Named(id) => self
                .decls
                .symbol(id)
                .and_then(|s| s.class_id())
                .map(|cid| self.request_class_inst(cid, &[], byte_offset, Some(inst_id)))
                .transpose(),
            _ => Ok(None),
        }
    }

    pub(super) fn eval_new(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        class_name: &str,
        type_args: &'h [HirType],
        byte_offset: u32,
    ) -> Result<Ty> {
        let (args, captures) = crate::source::constructors::arguments(expr)?;
        let class = self.referenced_class(expr);
        if class_name == "Promise" && class.is_none() {
            return self.eval_new_promise(s, expr, args, byte_offset);
        }
        let constructor = class.and_then(|id| self.index.class(id).ctor);
        let context = constructor.map(|template| (template, Ty::VOID));
        let (arg_tys, _) = self.call_inputs(s, Arguments::Plain(args), context)?;
        if let Some(cid) = class {
            for capture in captures {
                self.eval_coerced(s, capture, Ty::DYNAMIC)?;
            }
            if arg_tys.contains(&Ty::BOTTOM) {
                return Ok(Ty::BOTTOM);
            }
            let explicit = self.eval_type_args(s.inst, type_args);
            let class_inst =
                self.construct_class(cid, &arg_tys, explicit, byte_offset, Some(s.inst))?;
            for &ty in &arg_tys {
                self.mark_escaping_env(ty);
            }
            self.record_site(s.inst, expr, SiteResolution::ClassNew(class_inst));
            self.bind_constructor(class_inst, &arg_tys, Construction::Direct(s.inst, args));
            return Ok(self.instance_type(s.inst, class_inst));
        }
        if class_name == "Array" {
            if self.array_reconfigured(s.inst, expr) {
                return Ok(self.dynamic_array_site(s.inst, expr, args, &arg_tys));
            }
            let array = self.alloc_expr_cell(s.inst, expr, CellKind::Array)?;
            if let [element] = self.eval_type_args(s.inst, type_args).as_slice() {
                self.infer_element_write(array, &[*element]);
            }
            if !matches!(arg_tys.as_slice(), [ty] if matches!(self.types.widened(*ty), Ty::NUMBER | Ty::INT32))
            {
                self.push_values(s.inst, array, args, &arg_tys);
            }
            return Ok(array);
        }
        if class_name == "ArrayBuffer" && arg_tys.iter().any(|&ty| self.may_be_object(ty)) {
            self.reflective_call(s.inst, Runtime::ToPrimitive, None)?;
        }
        if class_name == "Response"
            && let Some(&init_ty) = arg_tys.get(1)
        {
            self.demand_response_init_hooks(s.inst, init_ty)?;
        }
        if let Some((op, _)) = builtins::hir_intrinsic(expr, true) {
            for (i, (arg, &ty)) in args.iter().zip(&arg_tys).enumerate() {
                if op.kind().takes_json(i) {
                    self.record_coercion(s.inst, arg, ty, Ty::DYNAMIC);
                }
            }
        } else {
            self.check_host_arguments(s, class_name, &arg_tys, byte_offset)?;
        }
        Ok(if class_name == "SuppressedError" {
            self.types.named(self.ctx, "Error")
        } else {
            self.types.named(self.ctx, class_name)
        })
    }

    pub(super) fn construct_class(
        &mut self,
        cid: ClassId,
        arg_tys: &[Ty],
        explicit: Vec<Ty>,
        byte_offset: u32,
        caller: Option<InstanceId>,
    ) -> Result<ClassInstId> {
        let count = self.index.class(cid).declaration.type_params.len();
        let hierarchy = self.index.class(cid).hierarchy;
        let reflective = count != 0
            && (self.index.class(cid).identity_template().zip(caller))
                .is_some_and(|(tid, reader)| self.facts.query(reader, Flag::Dynamic(tid)));
        let class_args = if hierarchy || reflective {
            vec![Ty::DYNAMIC; count]
        } else if !explicit.is_empty() {
            explicit
        } else if count != 0 {
            let mut bindings = vec![Ty::OPEN; count];
            if let Some(ctor_tid) = self.index.class(cid).ctor {
                let ctor_view = self.index.view(ctor_tid);
                self.unify_params(
                    ctor_view,
                    arg_tys,
                    GenericOwner::Class(cid),
                    &mut bindings,
                    caller,
                )?;
            }
            bindings
        } else {
            Vec::new()
        };
        let instance = self.request_class_inst(cid, &class_args, byte_offset, caller)?;
        if let Some(reader) = caller
            && let Some(ctor) = self.class_insts[instance].ctor_inst
        {
            self.check_callback_params(reader, ctor, arg_tys, byte_offset)?;
        }
        // Dynamic code that reaches the constructor object constructs with any arguments.
        if let Some(reader) = caller
            && (hierarchy || self.is_constructor_escaped(cid, reader))
        {
            self.bind_constructor(instance, &[], Construction::Dynamic(reader));
        }
        if !self.class_insts[instance].mode.reflective()
            && let Some(reader) = caller
            && let Some(tid) = self.index.class(cid).identity_template()
            && self.facts.query(reader, Flag::Dynamic(tid))
        {
            self.boxed_dispatcher();
            let arm = self.class_arm(instance)?;
            self.boxed[arm].receiver = true;
            self.class_insts[instance].mode = ClassMode::Reflective(arm);
            let class = self.index.class(cid);
            for &(member, template) in &class.members {
                if member.private() {
                    // A parent may return the same object twice. Installation itself can throw.
                    if member.home == ClassHome::Prototype
                        && crate::source::has_parent(class.declaration)
                    {
                        let read = if member.kind == MemberKind::Method {
                            MemberRead::Presence
                        } else {
                            MemberRead::Exact
                        };
                        self.observe_template(template, reader, read);
                    }
                } else if member.kind != MemberKind::Method
                    || member.home == ClassHome::Prototype
                        && matches!(member.name, "toJSON" | "toString" | "valueOf")
                {
                    self.boxed_arm(template.uncaptured(), reader)?;
                }
            }
            // The constructor object holds the static fields, which any dynamic write can set.
            for loc in class.static_fields.locations() {
                self.write_loc(loc, Ty::DYNAMIC);
            }
            if let Some(parent) = class.parent {
                if self.index.ancestry(parent).any(|base| base == cid) {
                    return Err(Diagnostic::unsupported("cyclic class heritage"));
                }
                self.class_insts[instance].parent =
                    Some(self.construct_class(parent, &[], Vec::new(), byte_offset, caller)?);
            }
        }
        Ok(instance)
    }

    /// Constructions of the same class instance share an activation. Only parameters
    /// whose substituted annotations leave the layout open accumulate argument types.
    pub(super) fn bind_constructor(
        &mut self,
        class: ClassInstId,
        args: &[Ty],
        call: Construction<'_>,
    ) {
        let call = match call {
            Construction::Direct(reader, expressions)
                if self.class_insts[class].mode.reflective() =>
            {
                self.coerce_arguments(reader, expressions, args, Ty::DYNAMIC);
                Construction::Dynamic(reader)
            }
            call => call,
        };
        let direct = match call {
            Construction::Direct(_, expressions) => Some(expressions),
            _ => None,
        };
        let Some(ctor) = self.class_insts[class].ctor_inst else {
            return;
        };
        let reader = match call {
            Construction::Direct(reader, _)
            | Construction::Super(reader, _)
            | Construction::Dynamic(reader) => reader,
            Construction::Resource => ctor,
        };
        let instance = &self.instances[ctor];
        let slots = instance.activation.locations();
        let view = self.index.view(instance.template);
        let args = match call {
            Construction::Super(_, spread) => self.call_parameters(view, (args, spread)).0,
            _ => args.into(),
        };
        for (i, (slot, param)) in slots.zip(view.source_params()).enumerate() {
            if param.is_rest {
                let rest = self.facts[slot];
                if matches!(call, Construction::Dynamic(_)) {
                    self.infer_element_write(rest, &[Ty::DYNAMIC]);
                } else if let Some(extra) = args.get(i..) {
                    if let Some(values) = direct.and_then(|exprs| exprs.get(i..)) {
                        self.push_values(reader, rest, values, extra);
                    } else {
                        self.infer_element_write(rest, extra);
                    }
                }
                break;
            }
            let source = match call {
                Construction::Dynamic(_) => Ty::DYNAMIC,
                _ => args.get(i).copied().unwrap_or(Ty::VOID),
            };
            let declared = self.index.local_idx(param.id).map(|local| {
                self.index.substitute(
                    self.types,
                    self.index.locals.rows[local].declared,
                    &self.type_bindings[ctor],
                )
            });
            if let Some(declared) = declared.filter(|&ty| !self.fixes_slot(ty)) {
                let value = self.types.widened(source);
                let stored = self.stored_layout(declared, value);
                self.write_joined(reader, slot, stored);
                if let Some(expr) = direct.and_then(|exprs| exprs.get(i)) {
                    let parameter = self.facts.read_storage(reader, slot).1;
                    self.record_coercion(reader, expr, source, parameter);
                }
            }
            let target = self.facts.read_storage(reader, slot).1;
            self.require_layout(target, source);
        }
    }

    pub(super) fn replaced_class(&self, instance: &ClassInst) -> bool {
        !instance.mode.reflective()
            && (self.index.class(instance.class).identity_template())
                .is_some_and(|template| self.facts.dynamic.contains(template.index()))
    }

    fn class_arm(&mut self, class: ClassInstId) -> Result<BoxedId> {
        let ci = &self.class_insts[class];
        if let Some(arm) = ci.mode.arm() {
            return Ok(arm);
        }
        let target = ci
            .ctor_inst
            .or(ci.initializer)
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing class factory"))?;
        let arm = self.add_boxed_arm(DispatchArm {
            link: ArmLink::End,
            target,
            identity: self.instances[target].identity(),
            receiver: false,
        });
        self.class_insts[class].mode = ClassMode::Constructor(arm);
        Ok(arm)
    }

    pub(super) fn reflective_instance(&mut self, reader: InstanceId, id: ClassInstId) -> bool {
        self.class_insts[id].mode.reflective()
            || self
                .index
                .class(self.class_insts[id].class)
                .identity_template()
                .is_some_and(|tid| self.facts.query(reader, Flag::Dynamic(tid)))
    }

    pub(super) fn instance_type(&mut self, reader: InstanceId, class: ClassInstId) -> Ty {
        if self.reflective_instance(reader, class) {
            Ty::DYNAMIC
        } else {
            self.types.class_inst(class)
        }
    }

    pub(super) fn field_annotation(
        &mut self,
        class: ClassId,
        arguments: Ty,
        field: &perry_hir::ir::ClassField,
        annotation: Ty,
    ) -> Ty {
        let scope = TypeScope {
            declaration: GenericOwner::Class(class),
            arguments,
        };
        match field.ty {
            HirType::Any | HirType::Unknown | HirType::Function(_) => Ty::OPEN,
            _ => self.index.substitute(self.types, annotation, &[scope]),
        }
    }

    pub(super) fn request_class_inst(
        &mut self,
        class: ClassId,
        type_args: &[Ty],
        byte_offset: u32,
        caller: Option<InstanceId>,
    ) -> Result<ClassInstId> {
        let inputs = self.types.tuple(type_args);
        // A class instance keeps its identity as later writes refine its fields' array storage.
        let args_key = self.argument_key(inputs, caller);
        let key = (class, args_key);
        if let Some(&id) = self.class_index.get(&key) {
            self.require_layout(inputs, self.class_insts[id].args);
            return Ok(id);
        }
        let inputs = self.formal_layout(inputs, caller);
        let cinfo = self.index.class(class);
        let hir_class = cinfo.declaration;

        let fields: Vec<_> = (cinfo.fields.iter())
            .map(|&(field, annotation)| {
                let ty = self.field_annotation(class, inputs, field, annotation);
                let kind = self.types.kind(ty);
                if self.index.hierarchy_annotation(self.decls, kind) {
                    Ty::DYNAMIC
                } else if self.fixes_slot(ty) {
                    ty
                } else {
                    Ty::BOTTOM
                }
            })
            .collect();
        let field_locs = self.facts.alloc_locations(fields.into_iter());
        let next_idx = self.class_insts.len();
        let emitted_name = if !self.class_insts.iter().any(|c| c.class == class) {
            hir_class.name.clone()
        } else {
            format!("{}__inst_{next_idx}", hir_class.name)
        };

        let cinst_id = self.class_insts.push(ClassInst {
            ty: self.types.named(self.ctx, &emitted_name),
            class,
            args: inputs,
            field_locs,
            initializer: None,
            parent: None,
            mode: ClassMode::Native,
            ctor_inst: None,
            emitted_name,
        });
        self.class_index.insert(key, cinst_id);
        self.facts.mark(Fact::ClassInstances(class));

        let mut activate = |template| {
            self.request_instance(
                InstanceReq::new(template, &[], caller)
                    .receiver(Some(Receiver::Class(cinst_id)))
                    .given(None)
                    .at(byte_offset),
            )
        };
        let initializer = cinfo.field_init.map(&mut activate).transpose()?;
        let constructor = cinfo.ctor.map(activate).transpose()?;
        let instance = &mut self.class_insts[cinst_id];
        instance.initializer = initializer;
        instance.ctor_inst = constructor;
        Ok(cinst_id)
    }

    pub(super) fn materialize_class(
        &mut self,
        reader: InstanceId,
        id: ClassId,
    ) -> Result<ClassInstId> {
        let ctor = self.index.class(id).ctor;
        let args = vec![Ty::DYNAMIC; ctor.map_or(0, |tid| self.index.view(tid).params.len())];
        let class = self.construct_class(id, &args, Vec::new(), 0, Some(reader))?;
        self.class_arm(class)?;
        Ok(class)
    }

    /// The class operation `op` of the class `id` at `expr`: its parent, a computed member, a
    /// definition that each evaluation runs, or a reference to its constructor.
    pub(super) fn eval_class_op(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        id: ClassId,
        op: hir_compat::ClassOp<'h>,
    ) -> Result<Ty> {
        use hir_compat::ClassOp::*;
        let constructor = self.types.class_constructor(id);
        let mut member = None;
        let result = match op {
            Parent(parent) => {
                self.eval_coerced(s, parent, Ty::DYNAMIC)?;
                self.demand_heritage(s, parent)?;
                Ty::VOID
            }
            StaticField(_, value) => {
                self.eval_coerced(s, value, Ty::DYNAMIC)?;
                Ty::VOID
            }
            Member(key, function, _, _) => {
                let key_ty = self.eval_coerced(s, key, Ty::DYNAMIC)?;
                self.convert_to_primitive(s.inst, key_ty)?;
                let target = self.index.template_of_func(function).ok_or_else(|| {
                    perry_wit_diagnostics::internal!("missing computed class member")
                })?;
                member = Some(self.boxed_arm(target.uncaptured(), s.inst)?);
                Ty::VOID
            }
            Fresh {
                parent,
                captures,
                statics,
            } => {
                // The class holds its static fields as properties, and calls the
                // functions of its static blocks.
                let values: Vec<_> = statics.values().collect();
                self.eval_children(s, expr, &values)?;
                for init in statics.initializers() {
                    if let Some(hir_compat::StaticInit::Block(name)) = init
                        && let Some((_, template)) = self.index.static_member(id, &name)
                    {
                        self.boxed_arm(template.uncaptured(), s.inst)?;
                    }
                }
                for value in captures.iter().chain(parent) {
                    self.eval_coerced(s, value, Ty::DYNAMIC)?;
                }
                if let Some(parent) = parent {
                    self.demand_heritage(s, parent)?;
                }
                Ty::DYNAMIC
            }
            Home(false) => Ty::DYNAMIC,
            Reference | Home(true) => constructor,
        };
        match op {
            Reference => {}
            Parent(_) | Home(false) => {
                self.facts
                    .mark_dynamic(self.index.class(id).identity_template());
            }
            _ => self.make_dynamic(constructor),
        }
        let class = self.materialize_class(s.inst, id)?;
        self.record_site(s.inst, expr, SiteResolution::ClassValue(class, member));
        Ok(result)
    }

    fn demand_heritage(&mut self, s: &EvalState, parent: &Expr) -> Result<()> {
        if hir_compat::global_name(parent)
            .and_then(|name| self.index.global_builtin(name))
            .is_none()
        {
            self.demand_runtime(s.inst, Runtime::Heritage)?;
        }
        Ok(())
    }
}
