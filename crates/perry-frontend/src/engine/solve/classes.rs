//! Class instances and the operations of class definitions.
use super::*;

pub(super) enum Construction {
    Direct(InstanceId),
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
        inputs: (Vec<Ty>, Option<usize>),
    ) -> Result<Ty> {
        if inputs.0.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let view = self.index.view(template);
        let (args, given) = self.call_parameters(view, inputs);
        let explicit = self.eval_type_args(inst_id, call.type_args);
        let (target, ret) = self.request_call(
            InstanceReq::new(template, view.accepted_inputs(&args), Some(inst_id))
                .given(given)
                .receiver(receiver.map(Receiver::Class))
                .type_args(&explicit)
                .at(call.offset),
        )?;
        let call_target = FunctionTarget::Direct(target).call(receiver.is_some());
        self.record_site(inst_id, call.site, SiteResolution::Call(call_target));
        Ok(ret)
    }

    pub(super) fn referenced_class(&self, expr: &Expr) -> Option<ClassId> {
        self.index.expressions.symbol(self.decls, expr)?.class_id()
    }

    pub(super) fn eval_captures(&mut self, s: &mut EvalState, captures: &'h [Expr]) -> Result<()> {
        for value in captures {
            self.eval_coerced(s, value, Ty::DYNAMIC)?;
        }
        Ok(())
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
            self.eval_captures(s, captures)?;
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
            self.bind_constructor(class_inst, &arg_tys, Construction::Direct(s.inst));
            return Ok(self.instance_type(s.inst, class_inst));
        }
        if class_name == "Array" {
            let array = self.created_array(s.inst, expr, Ty::BOTTOM)?;
            if let [element] = self.eval_type_args(s.inst, type_args).as_slice() {
                self.infer_element_write(array, &[*element]);
            }
            if !matches!(arg_tys.as_slice(), [ty] if matches!(self.types.widened(*ty), Ty::NUMBER | Ty::INT32))
            {
                self.push_values(s.inst, array, &arg_tys);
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
            for (i, &ty) in arg_tys.iter().enumerate() {
                if op.kind().takes_json(i) {
                    self.record_coercion(s.inst, ty, Ty::DYNAMIC);
                }
            }
        } else {
            self.check_host_arguments(s, class_name, &arg_tys, byte_offset)?;
        }
        Ok(match Home::class(class_name) {
            Some(home) => self.types.native(home),
            None if class_name == "SuppressedError" => self.types.native(Home::ErrorPrototype),
            None => {
                let name = shapes::TypeName::new(self.ctx, class_name.to_owned());
                self.types.collection(Collection::Unknown(name), &[])
            }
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
                let parameters = &self.index.class(cid).declaration.type_params;
                self.unify_params(ctor_view, arg_tys, (parameters, &[]), &mut bindings);
            }
            bindings
        } else {
            Vec::new()
        };
        let instance = self.request_class_inst(cid, &class_args, byte_offset, caller)?;
        self.override_builtin(cid);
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

    /// An instance can be held as the built-in class that it extends, whose objects have one type.
    /// The members of its own class are edits of that type.
    fn override_builtin(&mut self, class: ClassId) {
        let classes: Vec<_> = std::iter::once(class)
            .chain(self.index.ancestry(class))
            .collect();
        let root = self
            .index
            .class(*classes.last().expect("a class is its own"));
        let Some(home) = (root.declaration.extends_name.as_deref()).and_then(Home::class) else {
            return;
        };
        let object = self.types.native(home);
        for class in classes {
            let class = self.index.class(class);
            let mut edits = Vec::new();
            for field in &class.declaration.fields {
                let key = match field.key_expr {
                    None => Property::Field(self.types.intern_name(&field.name)),
                    Some(_) => Property::Any,
                };
                edits.push((Change::Value, key));
            }
            for (member, _) in &class.members {
                if member.home == ClassHome::Prototype && !member.private() {
                    let key = Property::Field(self.types.intern_name(member.name));
                    edits.push(match member.kind {
                        MemberKind::Method => (Change::Value, key),
                        _ => (Change::Accessor, key),
                    });
                }
            }
            for member in &class.declaration.computed_members {
                edits.push((
                    Change::Accessor,
                    match member.key_expr {
                        Expr::WellKnownSymbol(_) => Property::symbol(self.types, &member.key_expr),
                        _ => Property::Any,
                    },
                ));
            }
            for edit in edits {
                self.edit_object(object, edit, super::effects::Stored::Placed);
            }
        }
    }

    /// Constructions of the same class instance share an activation. Only parameters
    /// whose substituted annotations leave the layout open accumulate argument types.
    pub(super) fn bind_constructor(&mut self, class: ClassInstId, args: &[Ty], call: Construction) {
        let call = match call {
            Construction::Direct(reader) if self.class_insts[class].mode.reflective() => {
                self.coerce_arguments(reader, args, Ty::DYNAMIC);
                Construction::Dynamic(reader)
            }
            call => call,
        };
        let Some(ctor) = self.class_insts[class].ctor_inst else {
            return;
        };
        let reader = match call {
            Construction::Direct(reader)
            | Construction::Super(reader, _)
            | Construction::Dynamic(reader) => reader,
            Construction::Resource => ctor,
        };
        let instance = &self.instances[ctor];
        let slots = instance.activation.locations();
        let view = self.index.view(instance.template);
        let args = match call {
            Construction::Super(_, spread) => self.call_parameters(view, (args.to_vec(), spread)).0,
            _ => args.to_vec(),
        };
        for (i, (slot, param)) in slots.zip(view.source_params()).enumerate() {
            if param.is_rest {
                let rest = self.held(slot);
                if matches!(call, Construction::Dynamic(_)) {
                    self.infer_element_write(rest, &[Ty::DYNAMIC]);
                } else if let Some(extra) = args.get(i..) {
                    self.push_values(reader, rest, extra);
                }
                break;
            }
            let source = match call {
                Construction::Dynamic(_) => Ty::DYNAMIC,
                _ => args.get(i).copied().unwrap_or(Ty::VOID),
            };
            let declared =
                (self.index.local_idx(param.id)).map(|local| self.declared_local(ctor, local));
            if let Some(declared) = declared.filter(|&ty| !self.fixes_slot(ty)) {
                let value = self.types.widened(source);
                let stored = self.stored_layout(declared, value);
                self.write_loc(slot, stored);
                let parameter = self.read_slot(reader, slot);
                self.record_coercion(reader, source, parameter);
            }
            let target = self.read_slot(reader, slot);
            self.types.connect(target, source);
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
        let initializer = ci.initializer;
        let target = ci
            .ctor_inst
            .or(initializer)
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing class factory"))?;
        let arm = self.add_boxed_arm(DispatchArm {
            link: ArmLink::End,
            target,
            identity: self.instances[target].identity(),
            receiver: false,
        });
        if let Some(initializer) = initializer {
            self.detach(initializer);
        }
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
            self.class_insts[class].ty
        }
    }

    pub(super) fn request_class_inst(
        &mut self,
        class: ClassId,
        type_args: &[Ty],
        byte_offset: u32,
        caller: Option<InstanceId>,
    ) -> Result<ClassInstId> {
        let id = self.class_instance(class, type_args, None);
        self.settle_names();
        self.initialize_class(id, byte_offset, caller)?;
        Ok(id)
    }

    pub(super) fn initialize_class(
        &mut self,
        cinst_id: ClassInstId,
        byte_offset: u32,
        caller: Option<InstanceId>,
    ) -> Result<()> {
        if std::mem::replace(&mut self.class_insts[cinst_id].constructed, true) {
            return Ok(());
        }
        let cinfo = self.index.class(self.class_insts[cinst_id].class);
        let mut activate = |template, owner| {
            self.request_instance(
                InstanceReq::new(template, &[], caller)
                    .receiver(Some(Receiver::Class(cinst_id)))
                    .owner(owner)
                    .given(None)
                    .at(byte_offset),
            )
        };
        let constructor = (cinfo.ctor)
            .map(|template| activate(template, CaptureOwner::None))
            .transpose()?;
        // The constructor's parameters hold what the initializers capture.
        let scope = constructor.map_or(CaptureOwner::None, CaptureOwner::Instance);
        let initializer = (cinfo.field_init)
            .map(|template| activate(template, scope))
            .transpose()?;
        let instance = &mut self.class_insts[cinst_id];
        instance.initializer = initializer;
        instance.ctor_inst = constructor;
        Ok(())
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
        if self.facts.has_source(reader, DynamicSource::BoxedCall) {
            self.bind_constructor(class, &[], Construction::Dynamic(reader));
        }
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
                self.eval_captures(s, captures)?;
                if let Some(parent) = parent {
                    self.eval_coerced(s, parent, Ty::DYNAMIC)?;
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
