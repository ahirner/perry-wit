use super::super::body::Receiver;
use super::*;
use crate::engine::types::FuncIdentity;
use perry_hir::ir::{Class, Function};
use perry_input::Invocation;

#[derive(Clone, Copy)]
pub(super) enum Scope<'h> {
    Function,
    Builtin,
    Resume { sent: LocalId, step: LocalId },
    IteratorNext,
    Callback(Register),
    Method(&'h Class),
    Constructor(&'h Class, Register),
    Initializer(Register),
    Factory(&'h Class),
}

impl Scope<'_> {
    pub(super) fn function(body: &[Stmt], environment: bool) -> Self {
        let mut receiver = false;
        perry_hir::tdz_check::for_each_stmts_expr(body, &mut |e| {
            receiver |= matches!(e, Expr::This)
        });
        if receiver {
            Self::Callback(u32::from(environment))
        } else {
            Self::Function
        }
    }

    pub(super) fn receiver(self) -> Result<Register> {
        match self {
            Self::Constructor(_, r) | Self::Initializer(r) | Self::Callback(r) => Ok(r),
            Self::Builtin | Self::Method(_) => Ok(0),
            _ => Err(Diagnostic::unsupported("unbound this")),
        }
    }

    pub(super) fn has_receiver(self) -> bool {
        matches!(
            self,
            Self::Builtin | Self::Method(_) | Self::Constructor(..) | Self::Callback(_)
        )
    }
}

#[derive(Default)]
pub(super) struct Classes<'h> {
    names: HashMap<&'h str, &'h Class>,
    factories: HashMap<u32, TemplateId>,
    methods: HashMap<(Invocation, &'h str), Vec<(&'h Class, &'h Class, &'h Function)>>,
}

impl<'h> Classes<'h> {
    pub(super) fn new(classes: &'h [Class]) -> Self {
        let declarations = classes.iter().filter(|class| !class.is_literal_shape());
        let mut index = Self::default();
        for class in declarations.clone() {
            index.names.insert(&class.name, class);
            for alias in &class.aliases {
                index.names.insert(alias, class);
            }
        }
        for class in declarations {
            let chain = index.chain(class);
            for home in chain {
                let methods = home.methods.iter().map(|f| (Invocation::Call, &f.name, f));
                let getters = home
                    .proto_getters()
                    .map(|(key, f)| (Invocation::Get, key, f));
                let setters = home
                    .proto_setters()
                    .map(|(key, f)| (Invocation::Set, key, f));
                for (op, key, f) in methods.chain(getters).chain(setters) {
                    let entries = index.methods.entry((op, key)).or_default();
                    if entries.last().is_none_or(|(c, _, _)| c.id != class.id) {
                        entries.push((class, home, f));
                    }
                }
            }
        }
        index
    }

    fn native_error(class: &'h Class) -> Option<&'h str> {
        if class.heritage_lexically_shadowed {
            return None;
        }
        let Expr::PropertyGet {
            object, property, ..
        } = class.extends_expr.as_deref()?
        else {
            return None;
        };
        (matches!(&**object, Expr::GlobalGet(0) | Expr::GlobalThisExpr)
            && Self::ERRORS.contains(&property.as_str()))
        .then_some(property)
    }

    pub(super) const ERRORS: [&'static str; 7] = [
        "Error",
        "EvalError",
        "RangeError",
        "ReferenceError",
        "SyntaxError",
        "TypeError",
        "URIError",
    ];

    pub(super) fn parent(&self, class: &Class) -> Option<&'h Class> {
        self.names.get(class.extends_name.as_deref()?).copied()
    }

    fn chain(&self, class: &'h Class) -> Vec<&'h Class> {
        std::iter::successors(Some(class), |c| self.parent(c))
            .take(self.names.len())
            .collect()
    }

    pub(super) fn static_method(
        &self,
        class: &str,
        name: &str,
    ) -> Option<(&'h Class, &'h Class, &'h Function)> {
        let receiver = self.names.get(class).copied()?;
        self.chain(receiver).into_iter().find_map(|owner| {
            let f = owner.static_methods.iter().find(|f| f.name == name)?;
            Some((receiver, owner, f))
        })
    }

    pub(super) fn get(&self, name: &str) -> Result<&'h Class> {
        self.names
            .get(name)
            .copied()
            .ok_or_else(|| Diagnostic::unsupported(format!("unknown class {name}")))
    }

    pub(super) fn contains(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    pub(super) fn has_method(&self, op: Invocation, name: &str) -> bool {
        self.methods.contains_key(&(op, name))
    }
}

impl<'h> ModuleIndex<'h> {
    fn method_template(&mut self, home: &'h Class, f: &'h Function) -> TemplateId {
        self.functions.entry(f.id).or_insert((f, None));
        let id = self
            .template_of_func(f.id)
            .expect("registered class member");
        self.bodies[id.index()].scope = if home
            .constructor
            .as_ref()
            .is_some_and(|ctor| ctor.id == f.id)
        {
            Scope::Constructor(home, 0)
        } else {
            Scope::Method(home)
        };
        id
    }

    fn factory_template(&mut self, class: &'h Class) -> TemplateId {
        *self.classes.factories.entry(class.id).or_insert_with(|| {
            let id = TemplateId(u32::try_from(self.bodies.len()).expect("template limit"));
            self.bodies.push(Definition {
                scope: Scope::Factory(class),
                name: &class.name,
                asynchronous: false,
                width: None,
                params: &[],
                body: &[],
            });
            id
        })
    }
}

impl<'a, 'h> Input<'a, 'h> {
    fn instance_type(&mut self, class: &'h Class) -> Ty {
        let fields = self
            .index
            .classes
            .chain(class)
            .into_iter()
            .flat_map(|owner| &owner.fields)
            .filter(|f| f.origin.is_definition())
            .map(|field| self.types.property(&field.name, Ty::BOTTOM, false))
            .collect::<Vec<_>>();
        self.types.instance(class.id, &fields)
    }

    pub(super) fn class_methods(
        &mut self,
        invocation: perry_input::Invocation,
        name: &str,
        count: u32,
    ) -> Result<Vec<(Receiver, TemplateId)>> {
        let key = (invocation, name);
        let n = self.index.classes.methods.get(&key).map_or(0, Vec::len);
        let mut arms = Vec::with_capacity(n);
        for i in 0..n {
            let (class, home, function) = self.index.classes.methods[&key][i];
            let ty = self.instance_type(class);
            let method = self.index.method_template(home, function);
            let checked = if invocation == Invocation::Call {
                self.class_guard(class.id, name, method, count)?
            } else {
                method
            };
            arms.push((Receiver::Native(ty), checked));
        }
        Ok(arms)
    }

    fn class_guard(
        &mut self,
        owner: u32,
        name: &str,
        method: TemplateId,
        count: u32,
    ) -> Result<TemplateId> {
        let mut lookup = Summary {
            arity: count,
            requests: vec![Ty::OPEN; count as usize],
            ..Default::default()
        };
        let value = lookup.register();
        let name = self.types.intern_name(name);
        lookup.member(0, Key::Fixed(Property::Field(name)), Port::Read(value));
        let mut make = |may_shadow: bool| -> Result<TemplateId> {
            let mut arm = Input::new(self.ctx, self.types, self.index);
            arm.body.arity = count + 1;
            arm.body.requests.resize(count as usize + 1, Ty::OPEN);
            let expected = arm.module_value(ModuleBinding::Function(method))?;
            let inherited = arm.body.compute(Expression::Compare(
                perry_hir::ir::CompareOp::Eq,
                0,
                expected,
            ));
            arm.body.boundary(Branch::If(inherited));
            let original = arm
                .body
                .call(Callee::Direct(method), (1..=count).collect(), None, None);
            arm.body.effects.push(Effect::Copy(original, Place::Result));
            arm.body.boundary(Branch::Else);
            if may_shadow {
                let arguments = std::iter::once(0).chain(2..=count).collect();
                let result = arm.body.callback(Some(1), arguments, None, None);
                arm.body.effects.push(Effect::Copy(result, Place::Result));
            } else {
                let fail = arm.error("TypeError", None, None)?;
                let error = arm.body.compute(fail);
                arm.body
                    .effects
                    .push(Effect::Copy(error, Place::Exception(None)));
            }
            arm.body.boundary(Branch::End);
            let body = arm.finish();
            Ok(self.index.prepare("<method call>", body))
        };
        let target = Callee::Override {
            expected: Some((owner, name)),
            inherited: make(false)?,
            shadowed: make(true)?,
        };
        let args = std::iter::once(value).chain(0..count).collect();
        let result = lookup.call(target, args, None, None);
        Ok(self.index.prepared_method(lookup, result))
    }

    pub(super) fn class_value(&mut self, class: &'h Class) -> Result<Register> {
        let id = self.index.factory_template(class);
        self.types.func(FuncIdentity::Static(id));
        self.module_value(ModuleBinding::Function(id))
    }

    pub(super) fn prototype(&mut self, constructor: Register) -> Register {
        let proto = self.body.register();
        let key = Key::Fixed(Property::Field(self.types.intern_name("prototype")));
        self.body.member(constructor, key, Port::Read(proto));
        proto
    }

    fn initialize_fields(&mut self, class: &'h Class, receiver: Register) -> Result<()> {
        let saved = std::mem::replace(&mut self.scope, Scope::Initializer(receiver));
        for field in class.fields.iter().filter(|f| f.origin.is_definition()) {
            if field.key_expr.is_some() {
                return Err(Diagnostic::unsupported("computed instance field"));
            }
            let at = self.optional(field.init.as_ref())?;
            let key = Key::Fixed(Property::Field(self.types.intern_name(&field.name)));
            self.body.member(receiver, key, Port::Write(at));
        }
        self.scope = saved;
        Ok(())
    }

    fn error_factory(&mut self, class: &'h Class, kind: &str) -> Result<()> {
        let (message, options, body) = if let Some(c) = &class.constructor {
            self.parameters(
                Definition {
                    scope: Scope::Function,
                    asynchronous: false,
                    name: &c.name,
                    width: None,
                    body: &c.body,
                    params: &c.params,
                },
                None,
            );
            let mut steps = c.body.iter().enumerate();
            let Some((at, args)) = steps.find_map(|(i, statement)| match statement {
                Stmt::Expr(Expr::SuperCall(args, _)) => Some((i, args)),
                _ => None,
            }) else {
                return Err(Diagnostic::unsupported(
                    "missing super call in error constructor",
                ));
            };
            if self.block(&c.body[..at])? {
                return Ok(());
            }
            let body = &c.body[at + 1..];
            let mut initial = [None, None];
            for (i, arg) in args.iter().enumerate() {
                let v = self.expr(arg)?;
                if let Some(slot) = initial.get_mut(i) {
                    *slot = Some(v);
                }
            }
            (initial[0], initial[1], body)
        } else {
            self.body.arity = 2;
            self.body.requests.resize(2, Ty::OPEN);
            (Some(0), Some(1), &[][..])
        };
        let build = self.error(kind, message, options)?;
        let receiver = self.body.compute(build);
        let class_fn = self.class_value(class)?;
        let proto = self.prototype(class_fn);
        self.body.compute(Expression::Run(
            perry_input::Routine::LinkPrototype,
            receiver,
            Some(proto),
            None,
        ));
        self.scope = Scope::Initializer(receiver);
        self.initialize_fields(class, receiver)?;
        if !self.block(body)? {
            self.body
                .effects
                .push(Effect::Copy(receiver, Place::Result));
        }
        Ok(())
    }

    pub(super) fn factory(&mut self, class: &'h Class) -> Result<()> {
        for f in class.methods.iter().chain(&class.static_methods) {
            let id = self.index.method_template(class, f);
            self.types.func(FuncIdentity::Static(id));
        }
        if let Some(kind) = Classes::native_error(class) {
            return self.error_factory(class, kind);
        }
        let ctor = self
            .index
            .classes
            .chain(class)
            .into_iter()
            .find_map(|owner| Some((owner, owner.constructor.as_ref()?)));
        let raw = ctor.is_some_and(|(_, c)| c.params.iter().any(|p| p.arguments_object.is_some()));
        let n = if raw {
            1
        } else {
            ctor.map_or(0, |(_, c)| {
                c.params
                    .iter()
                    .filter(|p| p.arguments_object.is_none())
                    .count()
            })
        };
        let rest = raw || ctor.is_some_and(|(_, c)| c.params.iter().any(|p| p.is_rest));
        self.signature(n, rest);
        let ty = self.instance_type(class);
        let receiver = self.body.fresh(ty);
        let constructor = self.class_value(class)?;
        if let Some(parent) = self.index.classes.parent(class) {
            let parent = self.index.factory_template(parent);
            self.types.func(FuncIdentity::Static(parent));
        }
        let prototype = self.prototype(constructor);
        self.body.compute(Expression::Run(
            perry_input::Routine::LinkPrototype,
            receiver,
            Some(prototype),
            None,
        ));
        let args = std::iter::once(receiver)
            .chain(0..if raw { 0 } else { n as u32 })
            .collect();
        let receiver = self.initialize_instance(class, args, raw.then_some(0))?;
        self.body
            .effects
            .push(Effect::Copy(receiver, Place::Result));
        Ok(())
    }

    fn initialize_instance(
        &mut self,
        class: &'h Class,
        args: Vec<Register>,
        tail: Option<Register>,
    ) -> Result<Register> {
        let receiver = args[0];
        let chain = self.index.classes.chain(class);
        let first = chain
            .iter()
            .position(|c| c.constructor.is_some())
            .unwrap_or(chain.len() - 1);
        let owner = chain[first];
        if first + 1 == chain.len() {
            self.initialize_fields(owner, receiver)?;
        }
        let receiver = if let Some(ctor) = &owner.constructor {
            let target = self.index.method_template(owner, ctor);
            self.body
                .call(Callee::Direct(target), args, tail, self.handler)
        } else {
            receiver
        };
        for &implicit in chain[..first].iter().rev() {
            self.initialize_fields(implicit, receiver)?;
        }
        Ok(receiver)
    }

    pub(super) fn constructor_result(
        &mut self,
        class: &'h Class,
        receiver: Register,
        value: Option<&'h Expr>,
    ) -> Result<Register> {
        use perry_hir::ir::CompareOp::{Eq, Ne};
        let Some(e) = value else { return Ok(receiver) };
        if matches!(e, Expr::This | Expr::Undefined) {
            return Ok(receiver);
        }
        let result = self.expr(e)?;
        if matches!(
            e,
            Expr::New { .. } | Expr::Array(..) | Expr::Object(_) | Expr::Closure { .. }
        ) {
            return Ok(result);
        }
        let null = self.body.scalar(Ty::NULL);
        let nonnull = self.body.compute(Expression::Compare(Ne, result, null));
        self.body.boundary(Branch::If(nonnull));
        let ty = self.body.compute(Expression::Run(
            perry_input::Routine::TypeOf,
            result,
            None,
            None,
        ));
        for category in ["object", "function"] {
            let label = self.literal(&Expr::String(category.into()))?;
            let reference = self.body.compute(Expression::Compare(Eq, ty, label));
            self.body.boundary(Branch::If(reference));
            self.body.effects.push(Effect::Copy(result, Place::Result));
            self.body.boundary(Branch::End);
        }
        self.body.boundary(Branch::End);
        if class.extends_name.is_some() {
            let undefined = self.body.scalar(Ty::VOID);
            let invalid = self
                .body
                .compute(Expression::Compare(Ne, result, undefined));
            self.body.boundary(Branch::If(invalid));
            let bad = self.error("TypeError", None, None)?;
            let exception = self.body.compute(bad);
            self.body
                .effects
                .push(Effect::Copy(exception, Place::Exception(self.handler)));
            self.body.boundary(Branch::End);
        }
        Ok(receiver)
    }

    pub(super) fn construct_class(&mut self, name: &str, args: &'h [Expr]) -> Result<Register> {
        let owner = self.index.classes.get(name)?;
        let target = self.index.factory_template(owner);
        let values = args.iter().map(|a| self.expr(a)).collect::<Result<_>>()?;
        Ok(self
            .body
            .call(Callee::Direct(target), values, None, self.handler))
    }

    fn invoke_method(
        &mut self,
        owner: &'h Class,
        f: &'h Function,
        receiver: Register,
        args: &'h [Expr],
    ) -> Result<Register> {
        let template = self.index.method_template(owner, f);
        let mut values = Vec::with_capacity(args.len() + 1);
        values.push(receiver);
        for arg in args {
            values.push(self.expr(arg)?);
        }
        Ok(self
            .body
            .call(Callee::Direct(template), values, None, self.handler))
    }

    pub(super) fn static_call(
        &mut self,
        (receiver, owner, f): (&'h Class, &'h Class, &'h Function),
        args: impl ExactSizeIterator<Item = (&'h Expr, bool)>,
    ) -> Result<Register> {
        let target = self.index.method_template(owner, f);
        let mut operands = Vec::with_capacity(args.len() + 1);
        operands.push(self.class_value(receiver)?);
        let tail = self.arguments(&mut operands, args)?;
        Ok(self
            .body
            .call(Callee::Direct(target), operands, tail, self.handler))
    }

    pub(super) fn class_operand(&mut self, e: &'h Expr) -> Result<Register> {
        match e {
            Expr::RegisterClassParentDynamic { class_name, .. } => {
                let class = self.index.classes.get(class_name)?;
                let kind = Classes::native_error(class)
                    .ok_or_else(|| Diagnostic::unsupported("dynamic superclass"))?;
                self.index.realm = true;
                let owner = self.class_value(class)?;
                let proto = self.prototype(owner);
                let name = self.literal(&Expr::String(kind.into()))?;
                let parent = self.body.compute(Expression::Run(
                    perry_input::Routine::BuiltinPrototype,
                    name,
                    None,
                    None,
                ));
                Ok(self.body.compute(Expression::Run(
                    perry_input::Routine::LinkPrototype,
                    proto,
                    Some(parent),
                    None,
                )))
            }
            Expr::ClassMethodHome {
                class_name,
                is_static,
            } => {
                let ctor = self.class_value(self.index.classes.get(class_name)?)?;
                Ok(if *is_static {
                    ctor
                } else {
                    self.prototype(ctor)
                })
            }
            Expr::SuperCall(args, _) => {
                let Scope::Constructor(class, current) = self.scope else {
                    return Err(Diagnostic::unsupported("super outside a constructor"));
                };
                let parent = self
                    .index
                    .classes
                    .parent(class)
                    .ok_or_else(|| Diagnostic::unsupported("unknown superclass"))?;
                let mut values = Vec::with_capacity(args.len() + 1);
                values.push(current);
                for arg in args {
                    values.push(self.expr(arg)?);
                }
                if let Some(ctor) = self
                    .index
                    .classes
                    .chain(parent)
                    .into_iter()
                    .find_map(|owner| owner.constructor.as_ref())
                    && !ctor.params.iter().any(|p| p.arguments_object.is_some())
                    && let Some(n) = ctor
                        .params
                        .iter()
                        .filter(|p| p.arguments_object.is_none())
                        .position(|p| p.is_rest)
                {
                    let array = self.body.fresh(self.types.list_literal());
                    while values.len() < n + 1 {
                        values.push(self.body.scalar(Ty::VOID));
                    }
                    for value in values.drain(n + 1..) {
                        self.body.sequence(
                            array,
                            Property::Element,
                            perry_mir::site::Sequence::Append,
                            value,
                        );
                    }
                    values.push(array);
                }
                let receiver = self.initialize_instance(parent, values, None)?;
                self.scope = Scope::Constructor(class, receiver);
                self.initialize_fields(class, receiver)?;
                Ok(receiver)
            }
            Expr::ObjectSuperMethodCall { .. } | Expr::SuperMethodCall { .. } => {
                let (Scope::Method(class) | Scope::Constructor(class, _)) = self.scope else {
                    return Err(Diagnostic::unsupported("unbound super method"));
                };
                let (method, receiver, args) = match e {
                    Expr::ObjectSuperMethodCall {
                        home,
                        key,
                        receiver,
                        args,
                        ..
                    } => {
                        self.expr(home)?;
                        let Expr::String(method) = &**key else {
                            return Err(Diagnostic::unsupported("computed super method"));
                        };
                        (method.as_str(), self.expr(receiver)?, args)
                    }
                    Expr::SuperMethodCall { method, args } => {
                        (method.as_str(), self.scope.receiver()?, args)
                    }
                    _ => unreachable!(),
                };
                let (owner, f) = self
                    .index
                    .classes
                    .chain(class)
                    .into_iter()
                    .skip(1)
                    .find_map(|owner| {
                        Some((owner, owner.methods.iter().find(|f| f.name == method)?))
                    })
                    .ok_or_else(|| Diagnostic::unsupported("unknown super method"))?;
                self.invoke_method(owner, f, receiver, args)
            }
            Expr::NewDynamic { callee, args, .. } => {
                let mut values = Vec::with_capacity(args.len() + 1);
                values.push(self.expr(callee)?);
                for a in args {
                    values.push(self.expr(a)?);
                }
                Ok(self.body.callback(None, values, None, self.handler))
            }
            Expr::ClassRef(name) => self.class_value(self.index.classes.get(name)?),
            Expr::StaticFieldGet {
                class_name,
                field_name,
            }
            | Expr::StaticFieldSet {
                class_name,
                field_name,
                ..
            } => {
                let class = self.index.classes.get(class_name)?;
                let receiver = self.class_value(class)?;
                let key = Key::Fixed(Property::Field(self.types.intern_name(field_name)));
                if let Expr::StaticFieldSet { value, .. } = e {
                    let value = self.expr(value)?;
                    self.body.member(receiver, key, Port::Write(value));
                    Ok(value)
                } else {
                    let result = self.body.register();
                    self.body.member(receiver, key, Port::Read(result));
                    Ok(result)
                }
            }
            Expr::StaticMethodCall {
                class_name,
                method_name,
                args,
                ..
            } => {
                let method = self
                    .index
                    .classes
                    .static_method(class_name, method_name)
                    .ok_or_else(|| {
                        Diagnostic::unsupported(format!("unknown static method {method_name}"))
                    })?;
                self.static_call(method, args.iter().map(|arg| (arg, false)))
            }
            _ => unreachable!(),
        }
    }
}
