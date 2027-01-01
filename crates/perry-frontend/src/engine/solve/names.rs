use super::declared::Arguments;
use super::*;
use crate::engine::types::{PropertiesId, Slot};
use crate::shapes::{Declaration, TypeName};
use perry_hir::{
    ir::Interface,
    types::{FunctionType as HirFunction, TypeParam},
};
use std::rc::Rc;

const NESTED_APPLICATIONS: usize = 4;
const INHERITED_DEPTH: usize = 32;
const MATCHED_DEPTH: usize = 8;

type Application = (TypeName, Ty);

pub(super) struct Within {
    name: TypeName,
    outer: Option<Rc<Within>>,
}

#[derive(Clone)]
struct Scope<'h> {
    arguments: Arguments<'h>,
    unknown: Ty,
    within: Option<Rc<Within>>,
}

impl Scope<'_> {
    fn argument(&self, name: &str) -> Option<Ty> {
        (self.arguments.iter()).find_map(|&(parameter, ty)| (parameter == name).then_some(ty))
    }

    fn nested(&self, name: TypeName) -> usize {
        std::iter::successors(self.within.as_deref(), |within| within.outer.as_deref())
            .filter(|within| within.name == name)
            .count()
    }

    fn inside(&self, name: TypeName) -> Option<Rc<Within>> {
        let outer = self.within.clone();
        Some(Rc::new(Within { name, outer }))
    }
}

enum Body<'h> {
    Written(Scope<'h>, &'h HirType),
    Interface(Scope<'h>, &'h Interface),
    Utility(&'h str, Vec<Ty>),
}

#[derive(Clone, Copy)]
enum Selected {
    Some,
    All,
}

struct Active {
    application: Application,
    names_itself: bool,
    provisional: bool,
}

#[derive(Default)]
pub(super) struct NamedTypes<'h> {
    applications: indexmap::IndexMap<Application, Ty>,
    schemas: HashMap<Ty, Ty>,
    closed: HashMap<(*const HirType, Ty), Ty>,
    active: Vec<Active>,
    objects: Vec<(Ty, Body<'h>)>,
    classes: Vec<ClassInstId>,
    pub(super) class_scopes: IdxVec<ClassInstId, Option<Rc<Within>>>,
}

impl<'h> Solver<'h, '_> {
    pub(super) fn interpret(
        &mut self,
        arguments: &Arguments<'h>,
        unknown: Ty,
        ty: &'h HirType,
    ) -> Ty {
        if let Some(ty) = Ty::primitive(ty) {
            return ty;
        }
        let closed = arguments.is_empty().then_some((&raw const *ty, unknown));
        if let Some(&known) = closed.and_then(|key| self.names.closed.get(&key)) {
            return self.types.canonical(known);
        }
        if self.names_no_layout(ty, 0) {
            return Ty::OPEN;
        }
        let scope = Scope {
            arguments: arguments.clone(),
            unknown,
            within: None,
        };
        let outer = self.types.enter_write(true);
        let ty = self.resolve(&scope, ty, false);
        self.types.enter_write(outer);
        self.settle_names();
        let ty = self.types.canonical(ty);
        self.names.closed.extend(closed.map(|key| (key, ty)));
        ty
    }

    pub(super) fn settle_names(&mut self) {
        let outer = self.types.enter_write(true);
        loop {
            if let Some((object, body)) = self.names.objects.pop() {
                self.settle_object(object, body);
            } else if let Some(class) = self.names.classes.pop() {
                self.declare_fields(class);
            } else {
                break;
            }
        }
        self.types.enter_write(outer);
    }

    fn resolve(&mut self, scope: &Scope<'h>, ty: &'h HirType, placed: bool) -> Ty {
        if let Some(ty) = Ty::primitive(ty) {
            return ty;
        }
        if placed && self.has_slots(ty) {
            return self.locate(Body::Written(scope.clone(), ty));
        }
        match ty {
            HirType::Unknown => scope.unknown,
            HirType::TypeVar(name) => scope.argument(name).unwrap_or(Ty::OPEN),
            HirType::StringLiteral(value) => self.types.literal(self.ctx, value),
            HirType::Named(name) => match scope.argument(name) {
                Some(argument) => argument,
                None => self.named(scope, name, &[], placed),
            },
            HirType::Generic { base, type_args } => self.named(scope, base, type_args, placed),
            HirType::Function(signature) => {
                let params: Vec<_> = (signature.params.iter())
                    .map(|(name, ty, optional)| {
                        let ty = self.resolve(scope, ty, false);
                        ObjectProp {
                            optional: *optional,
                            ..self.types.property(name, ty)
                        }
                    })
                    .collect();
                let result = self.resolve(scope, &signature.return_type, false);
                let HirFunction {
                    is_async,
                    is_generator,
                    ..
                } = *signature;
                (self.types).function_type(&params, result, is_async, is_generator)
            }
            HirType::Array(item) => {
                let item = self.resolve(scope, item, false);
                self.types.array(item)
            }
            HirType::Promise(value) => {
                let value = self.resolve(scope, value, false);
                self.types.promise(value)
            }
            HirType::Tuple(items) => self.resolve_tuple(scope, items),
            HirType::Union(arms) => {
                let arms = self.resolve_each(scope, arms, placed);
                self.types.union(&arms)
            }
            HirType::Object(object) => {
                let fields: Vec<_> = hir_compat::properties(object)
                    .map(|(name, field)| {
                        let ty = self.resolve(scope, &field.ty, false);
                        ObjectProp {
                            readonly: field.readonly,
                            optional: field.optional,
                            ..self.types.property(name, ty)
                        }
                    })
                    .collect();
                let index = (object.index_signature.as_deref())
                    .map(|entry| self.resolve(scope, entry, false));
                self.types.object(&fields, index)
            }
            _ => Ty::OPEN,
        }
    }

    fn resolve_tuple(&mut self, scope: &Scope<'h>, members: &'h [HirType]) -> Ty {
        use perry_mir::sequence::Bounds;
        let mut slots = Vec::with_capacity(members.len());
        let mut required = 0;
        let mut rest = None;
        for member in members {
            if let HirType::Generic { base, type_args } = member
                && matches!(base.as_str(), hir_compat::OPTIONAL | hir_compat::REST)
                && let [value] = type_args.as_slice()
            {
                let ty = self.resolve(scope, value, false);
                if base == hir_compat::OPTIONAL {
                    slots.push(ty);
                } else {
                    let start = slots.len() as u32;
                    match self.types.layout(ty) {
                        Some(Layout::Tuple(items)) => {
                            let fields = self.types.ty_slice(items);
                            required += fields.len() as u32;
                            slots.extend_from_slice(fields);
                        }
                        Some(Layout::Sequence(items, bounds)) => {
                            let fields = self.types.ty_slice(items);
                            required += bounds.required;
                            if (bounds.rest as usize) < fields.len() {
                                rest = Some(start + bounds.rest);
                            }
                            slots.extend_from_slice(fields);
                        }
                        _ => {
                            rest = Some(start);
                            slots.push(self.types.element(ty));
                        }
                    }
                }
            } else {
                required += 1;
                slots.push(self.resolve(scope, member, false));
            }
        }
        if required == slots.len() as u32 {
            return self.types.tuple(&slots);
        }
        let bounds = Bounds {
            required,
            rest: rest.unwrap_or(slots.len() as u32),
        };
        let span = self.types.type_list(&slots);
        self.types.describe(Layout::Sequence(span, bounds))
    }

    fn resolve_each(&mut self, scope: &Scope<'h>, types: &'h [HirType], placed: bool) -> Vec<Ty> {
        (types.iter())
            .map(|ty| self.resolve(scope, ty, placed))
            .collect()
    }

    fn has_slots(&self, ty: &HirType) -> bool {
        match ty {
            HirType::Array(_) | HirType::Tuple(_) | HirType::Object(_) | HirType::Promise(_) => {
                true
            }
            HirType::Generic { base, .. } => {
                let name = TypeName::new(self.ctx, base.clone());
                match self.decls.declaration(name) {
                    Some(Declaration::Alias(alias)) => matches!(alias.ty, HirType::Object(_)),
                    Some(Declaration::Interface(_)) => true,
                    Some(Declaration::Class(_)) => false,
                    None => !selects_type(base) && base != hir_compat::INTERSECTION,
                }
            }
            _ => false,
        }
    }

    fn named(
        &mut self,
        scope: &Scope<'h>,
        name: &'h str,
        written: &'h [HirType],
        placed: bool,
    ) -> Ty {
        let id = TypeName::new(self.ctx, name.to_owned());
        let arguments = self.resolve_each(scope, written, placed);
        let declaration = self.decls.declaration(id).filter(|_| name != "WitInput");
        let Some(declaration) = declaration else {
            return self.provided(name, id, arguments);
        };
        if scope.nested(id) > NESTED_APPLICATIONS {
            return Ty::DYNAMIC;
        }
        if let Declaration::Class(class) = declaration {
            return match crate::source::ClassId::of(class) {
                Some(class) if !self.index.class(class).hierarchy => {
                    let arguments =
                        self.bound(&self.index.class(class).declaration.type_params, &arguments);
                    let arguments: Vec<_> = arguments.iter().map(|&(_, ty)| ty).collect();
                    let instance = self.class_instance(class, &arguments, scope.inside(id));
                    self.class_insts[instance].ty
                }
                _ => Ty::DYNAMIC,
            };
        }
        let arguments = self.bound(declaration.parameters(), &arguments);
        let application = self.application(id, arguments.iter().map(|&(_, ty)| ty));
        if let Some(known) = self.applied(application) {
            return known;
        }
        let scope = Scope {
            arguments: arguments.into(),
            unknown: Ty::DYNAMIC,
            within: scope.inside(id),
        };
        match declaration {
            Declaration::Alias(alias) if matches!(alias.ty, HirType::Object(_)) => {
                self.record(application, Body::Written(scope, &alias.ty))
            }
            Declaration::Alias(alias) => self.alias(application, &scope, &alias.ty, placed),
            Declaration::Interface(interface) => match &interface.extends[..] {
                [parent] if interface.properties.is_empty() => {
                    self.alias(application, &scope, parent, placed)
                }
                _ if self.extends_records(interface, 0) => {
                    self.record(application, Body::Interface(scope, interface))
                }
                _ => Ty::DYNAMIC,
            },
            Declaration::Class(_) => unreachable!(),
        }
    }

    fn bound(&mut self, parameters: &'h [TypeParam], arguments: &[Ty]) -> Vec<(&'h str, Ty)> {
        let mut bound: Vec<(&'h str, Ty)> = Vec::with_capacity(parameters.len());
        for (position, parameter) in parameters.iter().enumerate() {
            let fallback = (parameter.default.as_deref()).or(parameter.constraint.as_deref());
            let argument = match (arguments.get(position), fallback) {
                (Some(&argument), _) => argument,
                (None, Some(fallback)) => {
                    let scope = Scope {
                        arguments: bound.as_slice().into(),
                        unknown: Ty::DYNAMIC,
                        within: None,
                    };
                    self.resolve(&scope, fallback, false)
                }
                (None, None) => Ty::OPEN,
            };
            bound.push((&parameter.name, argument));
        }
        bound
    }

    fn application(&mut self, name: TypeName, arguments: impl Iterator<Item = Ty>) -> Application {
        let arguments: Vec<_> = arguments.collect();
        (name, self.types.tuple(&arguments))
    }

    fn applied(&mut self, application: Application) -> Option<Ty> {
        if let Some(&ty) = self.names.applications.get(&application) {
            return Some(self.types.canonical(ty));
        }
        let (name, arguments) = application;
        let (_, &ty) = (self.names.applications.iter()).find(|&(&(other, held), _)| {
            other == name && self.types.canonical(held) == arguments
        })?;
        self.names.applications.insert(application, ty);
        Some(self.types.canonical(ty))
    }

    pub(super) fn arguments_of(&self, name: TypeName, ty: Ty) -> Option<Vec<Ty>> {
        let ty = self.types.canonical(ty);
        let (&(_, arguments), _) = (self.names.applications.iter())
            .find(|&(key, &held)| key.0 == name && self.types.canonical(held) == ty)?;
        Some(self.types.children(self.types.form(arguments)).collect())
    }

    fn record(&mut self, application: Application, body: Body<'h>) -> Ty {
        let object = self.locate(body);
        self.names.applications.insert(application, object);
        object
    }

    fn locate(&mut self, body: Body<'h>) -> Ty {
        let object = self.types.allocate(None, Ty::OPEN);
        self.types.share(object);
        self.names.objects.push((object, body));
        object
    }

    fn alias(
        &mut self,
        application: Application,
        scope: &Scope<'h>,
        target: &'h HirType,
        placed: bool,
    ) -> Ty {
        let mut active = self.names.active.iter_mut();
        if let Some(outer) = active.find(|a| a.application == application) {
            outer.names_itself = true;
            for inner in active {
                inner.provisional = true;
            }
            return if placed { Ty::NEVER } else { Ty::OPEN };
        }
        self.names.active.push(Active {
            application,
            names_itself: false,
            provisional: false,
        });
        let mut ty = self.resolve(scope, target, placed);
        if !placed && self.names.active.last().is_some_and(|a| a.names_itself) {
            ty = self.resolve(scope, target, true);
        }
        if self.names.active.pop().is_some_and(|a| !a.provisional) {
            self.names.applications.insert(application, ty);
        }
        ty
    }

    pub(super) fn names_no_layout(&self, ty: &HirType, depth: usize) -> bool {
        let (HirType::Named(name) | HirType::Generic { base: name, .. }) = ty else {
            return matches!(ty, HirType::Union(arms) if arms.iter().any(|arm| self.names_no_layout(arm, depth)));
        };
        let id = TypeName::new(self.ctx, name.clone());
        match self.decls.declaration(id) {
            _ if depth > INHERITED_DEPTH => false,
            Some(Declaration::Class(class)) => crate::source::ClassId::of(class)
                .is_none_or(|class| self.index.class(class).hierarchy),
            Some(Declaration::Interface(interface)) => match &interface.extends[..] {
                [parent] if interface.properties.is_empty() => {
                    self.names_no_layout(parent, depth + 1)
                }
                _ => !self.extends_records(interface, depth),
            },
            Some(Declaration::Alias(alias)) => self.names_no_layout(&alias.ty, depth + 1),
            None => false,
        }
    }

    fn extends_records(&self, interface: &Interface, depth: usize) -> bool {
        (interface.extends.iter()).all(|parent| self.names_record(parent, depth + 1))
    }

    fn names_record(&self, ty: &HirType, depth: usize) -> bool {
        let (HirType::Named(name) | HirType::Generic { base: name, .. }) = ty else {
            return matches!(ty, HirType::Object(_));
        };
        let id = TypeName::new(self.ctx, name.clone());
        match self.decls.declaration(id) {
            _ if depth > INHERITED_DEPTH => false,
            Some(Declaration::Interface(parent)) => self.extends_records(parent, depth),
            Some(Declaration::Alias(alias)) => self.names_record(&alias.ty, depth + 1),
            Some(Declaration::Class(class)) => crate::source::ClassId::of(class)
                .is_some_and(|class| !self.index.class(class).hierarchy),
            None => record_utility(name) || self.decls.foreign_entry(self.ctx, id).is_some(),
        }
    }

    fn provided(&mut self, name: &'h str, id: TypeName, arguments: Vec<Ty>) -> Ty {
        if arguments.is_empty() {
            let imported = self.decls.symbol(id).is_some_and(|s| s.foreign.is_some());
            if let Some(home) = Home::class(name).filter(|_| !imported) {
                return self.types.native(home);
            }
            if let Some(domain) = self.decls.integer_spec(self.ctx, id) {
                return self.types.integer(domain);
            }
            use crate::{engine::types::WitView, wit::Foreign};
            match self.decls.foreign_entry(self.ctx, id) {
                Some(&Foreign::Type(value)) => {
                    return self.types.wit_type(self.ctx, value, WitView::Reference);
                }
                Some(&Foreign::Input(value)) => {
                    let ty = self.types.wit_type(self.ctx, value, WitView::Reference);
                    return self.host_input(ty);
                }
                None => {}
            }
        }
        let record = record_utility(name);
        if record && arguments.contains(&Ty::DYNAMIC) {
            return Ty::DYNAMIC;
        }
        let scalar = |&ty: &Ty| {
            let kind = self.types.kind(ty);
            kind.scalar().is_some() || ty == Ty::SYMBOL
        };
        if record
            && (arguments.iter()).any(|&ty| self.types.object_of(ty).is_some())
            && !arguments
                .iter()
                .any(|ty| name != "Pick" && name != "Omit" && scalar(ty))
        {
            let application = self.application(id, arguments.iter().copied());
            return match self.applied(application) {
                Some(known) => known,
                None => self.record(application, Body::Utility(name, arguments)),
            };
        }
        match self.utility(name, &arguments) {
            Some(ty) => ty,
            None if record || selects_type(name) => Ty::OPEN,
            None if name == "PromiseSettledResult" && arguments.len() == 1 => Ty::DYNAMIC,
            None => {
                let class = Collection::named(self.ctx, id);
                self.types.collection(class, &arguments)
            }
        }
    }

    fn settle_object(&mut self, object: Ty, body: Body<'h>) {
        let declared = match body {
            Body::Written(scope, ty) => self.resolve(&scope, ty, false),
            Body::Interface(scope, interface) => self.interface_record(&scope, interface),
            Body::Utility(name, arguments) => {
                (self.utility(name, &arguments)).unwrap_or_else(|| self.types.object(&[], None))
            }
        };
        self.declare_layout(object, declared);
    }

    /// Follow the declaration also at recursive references. The live object may
    /// already use array storage where the schema still requires a tuple prefix.
    pub(super) fn json_schema(&mut self, ty: Ty) -> Ty {
        let shape = self.json_shape(ty);
        match self.types.layout(shape) {
            Some(Layout::Dictionary(Ty::DYNAMIC)) => self.types.json_choice(&[shape]),
            _ => shape,
        }
    }

    fn json_shape(&mut self, ty: Ty) -> Ty {
        if let Some(&known) = self.names.schemas.get(&ty) {
            return known;
        }
        if let TyKind::Literal(name) = self.types.form(ty) {
            return self.types.json_literal(name);
        }
        if let TyKind::Union(_) = self.types.form(ty) {
            let (present, absence) = self.types.strip_nullish(ty);
            let mut arms = self.types.alternatives(present).to_vec();
            let present = if let [member] = arms.as_slice() {
                self.json_slot(*member)
            } else if let Some(record) = self.types.covering_record(&arms)
                && !self
                    .types
                    .holds(record, &mut |types, ty| types.kind(ty).wide_integer())
            {
                self.json_schema(record)
            } else {
                let choice = self.json_alternatives(&arms);
                for arm in &mut arms {
                    *arm = self.json_shape(*arm);
                }
                if choice {
                    self.types.json_choice(&arms)
                } else {
                    self.types.union(&arms)
                }
            };
            let schema = self.types.with_absences(present, absence);
            self.names.schemas.insert(ty, schema);
            return schema;
        }
        let declared = self.declared_type(ty);
        let Some(layout) = self.types.layout(declared) else {
            return declared;
        };
        let schema = self.types.object_of(ty).map(|_| {
            let schema = self.types.allocate(None, declared);
            self.names.schemas.insert(ty, schema);
            schema
        });
        let Ok(fields) = TypeTable::try_map_slots(self, layout, |s, slot, field| {
            Ok::<_, std::convert::Infallible>(match (layout, slot) {
                (Layout::Array(_) | Layout::Dictionary(_) | Layout::Sequence(..), _) => {
                    s.json_slot(field)
                }
                (Layout::Record(_), Slot::Property(_, prop)) if prop.optional => s.json_slot(field),
                _ => s.json_schema(field),
            })
        });
        if let Some(schema) = schema {
            self.types.store(schema, fields);
            schema
        } else if fields == layout {
            declared
        } else {
            let schema = self.types.allocate(fields, declared);
            self.names.schemas.insert(ty, schema);
            schema
        }
    }

    /// Missing slots need a marker. A full-width integer uses every bit pattern.
    fn json_slot(&mut self, field: Ty) -> Ty {
        if self.types.kind(field).wide_integer() {
            self.types.json_choice(&[field])
        } else {
            self.json_schema(field)
        }
    }

    fn json_alternatives(&self, arms: &[Ty]) -> bool {
        if arms.iter().any(|&a| {
            let kind = self.types.kind(a);
            kind.list_or_dictionary() || kind.wide_integer() || matches!(kind, TyKind::Literal(_))
        }) {
            return true;
        }
        arms.iter()
            .filter_map(|&a| self.types.closed_record(a))
            .nth(1)
            .is_some()
            && self
                .types
                .tagged_cases(arms, &self.index.capture_free_templates)
                .is_none_or(|cases| {
                    cases
                        .values()
                        .flatten()
                        .any(|&v| self.types.kind(v).wide_integer())
                })
    }

    pub(super) fn declare_layout(&mut self, object: Ty, declared: Ty) {
        if self.types.object_of(declared).is_some() {
            return self.types.unite(object, declared);
        }
        let declared = self.types.dynamic_any(declared);
        self.types.annotate(object, declared);
        let Some(layout) = self.types.layout(declared) else {
            return;
        };
        if matches!(layout, Layout::Record(_) | Layout::Dictionary(_))
            && !self.types.is_partial(declared)
        {
            match self.types.declared(declared) {
                Some(known) if known != self.types.canonical(object) => {
                    return self.types.unite(known, object);
                }
                _ => self.types.declare(declared, object),
            }
        }
        let layout = self.types.storage_layout(layout);
        let layout = TypeTable::map_layout(self, layout, |solver, slot| {
            solver.realize(Ty::BOTTOM, slot)
        });
        self.types.store(object, layout);
    }

    fn interface_record(&mut self, scope: &Scope<'h>, interface: &'h Interface) -> Ty {
        let mut fields = indexmap::IndexMap::new();
        let mut index = None;
        for parent in &interface.extends {
            let parent = self.resolve(scope, parent, false);
            let Some((props, inherited)) = self.declared_fields(parent) else {
                continue;
            };
            index = index.or(inherited);
            for &field in self.types.object_slice(props) {
                fields.insert(field.name, field);
            }
        }
        for field in &interface.properties {
            let ty = self.resolve(scope, &field.ty, false);
            let field = ObjectProp {
                optional: field.optional,
                ..self.types.property(&field.name, ty)
            };
            fields.insert(field.name, field);
        }
        let fields: Vec<_> = fields.into_values().collect();
        self.types.object(&fields, index)
    }

    fn declared_fields(&mut self, ty: Ty) -> Option<(PropertiesId, Option<Ty>)> {
        let ty = self.types.canonical(ty);
        let waiting =
            (self.names.objects.iter()).position(|&(object, _)| self.types.canonical(object) == ty);
        if let Some(position) = waiting {
            let (object, body) = self.names.objects.swap_remove(position);
            self.settle_object(object, body);
        }
        if let Some(class) = self.types.class_of(ty)
            && let Some(position) = self.names.classes.iter().position(|&id| id == class)
        {
            self.names.classes.swap_remove(position);
            self.declare_fields(class);
        }
        let described = match self.types.annotation(ty) {
            Ty::OPEN => ty,
            annotation => annotation,
        };
        match self.types.layout(described)? {
            Layout::Record(props) => Some((props, None)),
            Layout::Dictionary(item) => Some((self.types.intern_properties(&[]), Some(item))),
            Layout::Instance { .. } => {
                let fields = self.own_fields(described);
                Some((self.types.intern_properties(&fields), None))
            }
            _ => None,
        }
    }

    pub(super) fn own_fields(&self, ty: Ty) -> Vec<ObjectProp> {
        let (props, class) = match self.types.layout(ty) {
            Some(Layout::Record(props)) => (props, None),
            Some(Layout::Instance { class, fields }) => {
                (fields, Some(self.class_declaration(class)))
            }
            _ => return Vec::new(),
        };
        let mut fields = self.types.object_slice(props).to_vec();
        fields.retain(|field| {
            let name = self.types.name_str(field.name);
            !class.is_some_and(|class| {
                let mut sources = class.fields.iter().filter(|source| source.name == name);
                sources.any(hir_compat::hidden_field)
            })
        });
        fields
    }

    fn declared_field(&mut self, class: ClassInstId, field: &'h perry_hir::ir::ClassField) -> Ty {
        if let HirType::Any | HirType::Unknown = field.ty {
            return Ty::OPEN;
        }
        let arguments = self.class_arguments(class);
        let scope = Scope {
            arguments: arguments.into(),
            unknown: Ty::DYNAMIC,
            within: self.names.class_scopes[class].clone(),
        };
        let outer = self.types.enter_write(true);
        let ty = self.resolve(&scope, &field.ty, false);
        self.types.enter_write(outer);
        ty
    }

    pub(super) fn class_instance(
        &mut self,
        class: ClassId,
        arguments: &[Ty],
        within: Option<Rc<Within>>,
    ) -> ClassInstId {
        let arguments = self.types.tuple(arguments);
        // A class instance keeps its identity as later writes refine its fields' array storage.
        let key = (class, self.argument_key(arguments));
        if let Some(&id) = self.class_index.get(&key) {
            self.types.connect(arguments, self.class_insts[id].args);
            return id;
        }
        let declaration = self.index.class(class).declaration;
        let mut names: Vec<&str> = Vec::with_capacity(declaration.fields.len());
        for field in &declaration.fields {
            if !names.contains(&field.name.as_str()) {
                names.push(&field.name);
            }
        }
        let emitted_name = if self.class_insts.iter().any(|other| other.class == class) {
            format!("{}__inst_{}", declaration.name, self.class_insts.len())
        } else {
            declaration.name.clone()
        };
        let ty = self.types.instance(self.class_insts.next_id(), &names);
        let id = self.class_insts.push(ClassInst {
            ty,
            class,
            args: arguments,
            constructed: false,
            initializer: None,
            parent: None,
            mode: ClassMode::Native,
            ctor_inst: None,
            emitted_name,
        });
        self.class_index.insert(key, id);
        self.names.class_scopes.push(within);
        self.names.classes.push(id);
        self.facts.mark(Fact::ClassInstances(class));
        id
    }

    fn declare_fields(&mut self, class: ClassInstId) {
        let object = self.class_insts[class].ty;
        let Some(Layout::Instance { fields, .. }) = self.types.layout(object) else {
            return;
        };
        let mut declared = self.types.object_slice(fields).to_vec();
        let mut stored = declared.clone();
        for (field, slot) in declared.iter_mut().zip(&mut stored) {
            let name = self.types.name_str(field.name);
            let mut sources = self.class_declaration(class).fields.iter();
            let Some(source) = sources.find(|source| source.name == name) else {
                continue;
            };
            field.ty = self.declared_field(class, source);
            slot.ty = if field.ty == Ty::DYNAMIC || self.fixes_slot(field.ty) {
                self.realize(Ty::BOTTOM, field.ty)
            } else if source.init.is_none() && self.types.declares_undefined(field.ty) {
                Ty::VOID
            } else {
                Ty::BOTTOM
            };
        }
        let declared = self.types.instance_fields(class, &declared);
        let annotation = self.types.describe(declared);
        self.types.annotate(object, annotation);
        let layout = self.types.instance_fields(class, &stored);
        self.types.store(object, layout);
    }

    fn host_input(&mut self, ty: Ty) -> Ty {
        if self.types.class_of(ty).is_some() {
            return ty;
        }
        if self.types.object_of(ty).is_none() {
            return TypeTable::host_input(self, self.ctx, ty, &mut Self::host_input);
        }
        let id = TypeName::new(self.ctx, "WitInput".to_owned());
        let application = self.application(id, std::iter::once(ty));
        match self.applied(application) {
            Some(known) => known,
            None => self.record(application, Body::Utility("WitInput", vec![ty])),
        }
    }

    fn matches(&mut self, selected: Selected, ty: Ty, pattern: Ty, depth: usize) -> bool {
        let members = self.types.alternatives(ty).to_vec();
        let patterns = self.types.alternatives(pattern).to_vec();
        let mut matching = members.into_iter().map(|member| {
            (patterns.iter()).any(|&pattern| self.matches_member(selected, member, pattern, depth))
        });
        match selected {
            Selected::Some => matching.any(|matches| matches),
            Selected::All => matching.all(|matches| matches),
        }
    }

    fn matches_member(
        &mut self,
        selected: Selected,
        member: Ty,
        pattern: Ty,
        depth: usize,
    ) -> bool {
        let literal = |ty| matches!(self.types.kind(ty), TyKind::Literal(_));
        if member == pattern || literal(member) && pattern == Ty::STRING {
            return true;
        }
        if depth == MATCHED_DEPTH {
            return false;
        }
        let [Some((member, None)), Some((pattern, None))] =
            [member, pattern].map(|ty| self.declared_fields(ty))
        else {
            return false;
        };
        let [member, pattern] = [member, pattern].map(|p| self.types.object_slice(p).to_vec());
        !pattern.is_empty()
            && pattern.iter().all(|wanted| {
                (member.iter().find(|field| field.name == wanted.name)).is_some_and(|field| {
                    (!field.optional || wanted.optional)
                        && self.matches(selected, field.ty, wanted.ty, depth + 1)
                })
            })
    }

    fn utility(&mut self, name: &str, arguments: &[Ty]) -> Option<Ty> {
        match (name, arguments) {
            ("Array" | "ReadonlyArray", &[item]) => Some(self.types.array(item)),
            ("Readonly", &[ty]) => Some(ty),
            ("NonNullable", &[ty]) => Some(self.types.strip_nullish(ty).0),
            ("Exclude" | "Extract", &[ty, pattern]) => {
                let mut kept = self.types.alternatives(ty).to_vec();
                kept.retain(|&member| match name {
                    "Extract" => self.matches(Selected::Some, member, pattern, 0),
                    _ => !self.matches(Selected::All, member, pattern, 0),
                });
                Some(self.types.union(&kept))
            }
            ("WitInput", &[ty]) => {
                if self.types.object_of(ty).is_none() || self.types.class_of(ty).is_some() {
                    return Some(self.host_input(ty));
                }
                let (props, index) = self.declared_fields(ty)?;
                let fields = self.types.object_slice(props).to_vec();
                let record = self.types.object(&fields, index);
                Some(TypeTable::map_children(self, record, Self::host_input))
            }
            ("Record", &[key, value]) => {
                let keys = self.types.alternatives(key).to_vec();
                if keys.contains(&Ty::SYMBOL) {
                    return Some(Ty::DYNAMIC);
                }
                let mut fields = Vec::with_capacity(keys.len());
                for key in keys {
                    let TyKind::Literal(name) = self.types.kind(key) else {
                        return Some(self.types.object(&[], Some(value)));
                    };
                    fields.push(self.types.property(name.get(self.ctx), value));
                }
                Some(self.types.object(&fields, None))
            }
            (hir_compat::INTERSECTION, parts) => self.intersection(parts),
            ("Partial" | "Required", &[ty]) => {
                let (props, index) = self.declared_fields(ty)?;
                let mut fields = self.types.object_slice(props).to_vec();
                for field in &mut fields {
                    field.optional = name == "Partial";
                    if name == "Required" && field.ty != Ty::VOID {
                        field.ty = self.types.exclude_absences(field.ty, Absence::Undefined);
                    }
                }
                Some(self.types.object(&fields, index))
            }
            ("Pick" | "Omit", &[ty, keys]) => {
                let (props, index) = self.declared_fields(ty)?;
                let keys = self.types.alternatives(keys).to_vec();
                let keys = (keys.into_iter())
                    .map(|key| match self.types.kind(key) {
                        TyKind::Literal(name) => Some(self.types.intern_symbol(self.ctx, name)),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                let fields = self.types.object_slice(props).to_vec();
                if name == "Omit" {
                    let rest: Vec<_> = (fields.into_iter())
                        .filter(|field| !keys.contains(&field.name))
                        .collect();
                    return Some(self.types.object(&rest, index));
                }
                let picked: Vec<_> = (keys.into_iter())
                    .filter_map(|name| {
                        let field = fields.iter().find(|field| field.name == name).copied();
                        field.or(index.map(|ty| ObjectProp {
                            name,
                            ty,
                            optional: false,
                            readonly: false,
                        }))
                    })
                    .collect();
                Some(self.types.object(&picked, None))
            }
            _ => None,
        }
    }

    fn narrower(&mut self, left: Ty, right: Ty) -> Option<Ty> {
        if left == right {
            return Some(left);
        }
        if self.types.may_reference(left) && self.types.may_reference(right) {
            return None;
        }
        match self.types.join(left, right) {
            wide if wide == left => Some(right),
            wide if wide == right => Some(left),
            _ => None,
        }
    }

    fn intersection(&mut self, parts: &[Ty]) -> Option<Ty> {
        let mut primitive: Option<Ty> = None;
        let mut fields: Vec<ObjectProp> = Vec::new();
        for &part in parts {
            if self.types.kind(part).scalar().is_some() || part == Ty::SYMBOL {
                primitive = Some(match primitive {
                    Some(other) => self.narrower(part, other)?,
                    None => part,
                });
            }
        }
        if primitive.is_some() {
            return primitive;
        }
        for &part in parts {
            let (props, None) = self.declared_fields(part)? else {
                return None;
            };
            for field in self.types.object_slice(props).to_vec() {
                let Some(shared) = fields.iter_mut().find(|other| other.name == field.name) else {
                    fields.push(field);
                    continue;
                };
                shared.ty = self.narrower(shared.ty, field.ty)?;
                shared.optional &= field.optional;
                shared.readonly &= field.readonly;
            }
        }
        Some(self.types.object(&fields, None))
    }
}

fn record_utility(name: &str) -> bool {
    matches!(
        name,
        "Partial" | "Required" | "Pick" | "Omit" | hir_compat::INTERSECTION
    )
}

fn selects_type(name: &str) -> bool {
    matches!(
        name,
        "Readonly" | "Exclude" | "Extract" | "NonNullable" | "WitInput"
    )
}
