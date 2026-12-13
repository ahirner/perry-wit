//! Single-pass boundary indexing over Perry HIR.
use super::BitSet;
use super::plans::{ExprIdx, LoopSite};
use super::solve::SiteResolution;
pub(crate) use super::types::LocalFlags;
use super::types::{
    BindingSpan, CaptureSpan, ClassId, Idx, IdxVec, LocId, LocalIdx, LocalInfo, LocalStorage, Pool,
    TemplateId, Ty, TypeTable,
};
use crate::hir_compat;
use crate::source::{ClassHome, MemberKind, NamedMember};
use perry_hir::{
    ir::{Expr, Function, Param, Stmt},
    types::{FuncId, LocalId},
    walker::{stmt_any_expr, walk_expr_children},
};
use pliron::context::Context;
use std::collections::{BTreeSet, HashMap};

mod table;
pub(crate) use table::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum PromiseSiteKind {
    New,
    Await,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PromiseSite {
    pub(crate) index: ExprIdx,
    pub(crate) offset: u32,
    pub(crate) kind: PromiseSiteKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TemplateKind {
    ModuleInit,
    Builtin(&'static Builtin),
    /// A call without `new` of the global constructor of a row with a `call`.
    BuiltinCall(&'static Builtin),
    Function,
    FieldInitializers(ClassId),
    ClassConstructor(ClassId),
    ClassMember(ClassId, MemberKind),
    Closure(ExprIdx),
    PromiseResolve(PromiseSite),
    PromiseReject(PromiseSite),
}

impl TemplateKind {
    pub(crate) fn shared_function(self) -> bool {
        matches!(self, Self::Function | Self::Builtin(_))
    }

    pub(super) fn is_class_member(self) -> bool {
        matches!(self, Self::ClassMember(..))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ParameterUse {
    Typed,
    Dynamic,
    Unused,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ArgumentsUse {
    Count(LocalId),
    Object(LocalId),
}

pub(crate) struct TemplateView<'h> {
    pub(crate) kind: TemplateKind,
    pub(super) freezes_objects: bool,
    /// Whether the body reads class environment slots or calls a `super` method.
    uses_class_environment: bool,
    pub(crate) name: std::borrow::Cow<'h, str>,
    /// The ECMAScript `Function.prototype.name` for boxed function objects.
    pub(crate) js_name: std::borrow::Cow<'h, str>,
    pub(crate) func_id: FuncId,
    pub(crate) params: &'h [Param],
    capture_start: usize,
    pub(crate) result: Ty,
    pub(crate) body: &'h [Stmt],
    pub(crate) captures: &'h [LocalId],
    pub(crate) type_params: &'h [perry_hir::types::TypeParam],
    pub(crate) is_async: bool,
    pub(crate) is_generator: bool,
    pub(crate) constructible: bool,
    pub(crate) captures_this: bool,
    pub(crate) arguments: Option<ArgumentsUse>,
    pub(super) uses_this: bool,
    pub(crate) generator_controls: Option<[LocalId; 5]>,
    /// Whether the body makes generator objects: a generator function.
    pub(crate) generator: Option<super::builtins::GeneratorKind>,
    pub(crate) explicit_return: bool,
}

impl<'h> TemplateView<'h> {
    pub(crate) fn function_prototype(&self) -> &'static str {
        use super::builtins::GeneratorKind;
        match self.generator {
            Some(GeneratorKind::Sync) => "%GeneratorFunction%",
            Some(GeneratorKind::Async) => "%AsyncGeneratorFunction%",
            None if self.is_async => "%AsyncFunction%",
            None => "Function",
        }
    }

    pub(super) fn takes_receiver(&self) -> bool {
        !self.captures_this && self.uses_this
    }

    /// Whether each evaluation of this generator function expression makes its own function
    /// properties, which its environment holds ([crate::engine::EnvironmentField]); another
    /// generator function has one set, in a global.
    pub(crate) fn generator_environment(&self) -> Option<super::builtins::GeneratorKind> {
        self.generator
            .filter(|_| matches!(self.kind, TemplateKind::Closure(_)))
    }

    fn call_params(&self) -> impl DoubleEndedIterator<Item = &'h Param> + use<'h> {
        self.params.iter().take(self.capture_start)
    }

    pub(crate) fn source_params(&self) -> impl DoubleEndedIterator<Item = &'h Param> {
        self.call_params()
            .filter(|param| param.arguments_object.is_none())
    }

    pub(crate) fn class_capture(&self, position: usize) -> Option<u32> {
        position.checked_sub(self.capture_start).map(|i| i as u32)
    }

    pub(crate) fn class_environment(&self) -> Option<ClassId> {
        use TemplateKind::*;
        match self.kind {
            ClassConstructor(id) | FieldInitializers(id) | ClassMember(id, _)
                if self.uses_class_environment =>
            {
                Some(id)
            }
            _ => None,
        }
    }

    pub(crate) fn display_name(&self, locations: &hir_compat::Locations) -> String {
        if self.name.is_empty() {
            let raw = self.raw_name();
            hir_compat::function_label(locations.display_function_name(&raw)).to_owned()
        } else {
            locations.display_function_name(&self.name).to_owned()
        }
    }

    pub(crate) fn raw_name(&self) -> String {
        if self.name.is_empty() {
            format!("callback_{}", self.func_id)
        } else {
            self.name.to_string()
        }
    }

    fn synthetic(kind: TemplateKind, name: &'h str) -> Self {
        Self {
            kind,
            freezes_objects: matches!(kind, TemplateKind::Builtin(b) if matches!(b.action, BoxedBuiltin::SetIntegrity(_))),
            uses_class_environment: false,
            name: name.into(),
            js_name: match kind {
                TemplateKind::Builtin(b) | TemplateKind::BuiltinCall(b) => b.key.js_name(),
                _ => "".into(),
            },
            func_id: 0,
            params: &[],
            capture_start: 0,
            result: Ty::VOID,
            body: &[],
            captures: &[],
            type_params: &[],
            is_async: false,
            is_generator: false,
            constructible: false,
            captures_this: false,
            arguments: None,
            uses_this: false,
            generator_controls: None,
            generator: None,
            explicit_return: !matches!(kind, TemplateKind::ModuleInit),
        }
    }

    fn from_function(
        kind: TemplateKind,
        f: &'h Function,
        explicit_return: bool,
        scan: &mut ScanCtx<'h, '_>,
    ) -> Self {
        let signature = hir_compat::Signature::function(f);
        let body = crate::source::authored_body(&f.params, &f.body);
        Self {
            js_name: "".into(),
            func_id: f.id,
            params: &f.params,
            result: scan.types.intern_hir(scan.ctx, signature.result, true),
            body,
            captures: &f.captures,
            type_params: signature.type_params,
            generator: signature.generator,
            is_async: f.is_async,
            is_generator: f.is_generator,
            constructible: matches!(kind, TemplateKind::Function) && !f.is_async && !f.is_generator,
            explicit_return,
            ..Self::synthetic(kind, &f.name)
        }
    }
}

pub(crate) struct ClassInfo<'h> {
    pub(crate) declaration: &'h perry_hir::ir::Class,
    pub(crate) ty: Ty,
    pub(crate) field_init: Option<TemplateId>,
    pub(crate) ctor: Option<TemplateId>,
    pub(super) direct_constructor: bool,
    pub(super) parent: Option<ClassId>,
    pub(super) hierarchy: bool,
    pub(super) fields: Vec<(&'h perry_hir::ir::ClassField, Ty)>,
    pub(super) members: Vec<(NamedMember<'h>, TemplateId)>,
    pub(super) static_fields: super::types::LocationSpan,
    /// Whether a function defines the class, anew on each call.
    pub(super) per_evaluation: bool,
}

impl<'h> ClassInfo<'h> {
    pub(super) fn identity_template(&self) -> Option<TemplateId> {
        self.ctor.or(self.field_init)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Binding<'h> {
    Parameter(&'h Param),
    Local(&'h str),
}
#[derive(Clone, Copy, Default)]
struct TemplateLayout {
    bindings: BindingSpan,
    promises: super::types::PromiseSpan,
    captures: CaptureSpan,
    module_references: CaptureSpan,
    activation_slots: u32,
    closure_owner: Option<TemplateId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum GenericOwner {
    Function(TemplateId),
    Class(ClassId),
}

#[derive(Default)]
pub(crate) struct ModuleIndex<'h> {
    pub(super) type_slots: HashMap<(GenericOwner, crate::shapes::TypeName), usize>,
    pub(super) expressions: super::plans::Expressions<'h>,
    pub(crate) views: IdxVec<TemplateId, TemplateView<'h>>,
    builtin_templates_end: usize,
    runtime_functions: HashMap<&'h str, TemplateId>,
    pub(super) functions: Vec<Option<TemplateId>>,
    layouts: IdxVec<TemplateId, TemplateLayout>,
    pub(super) call_offsets: super::plans::SiteRows<u32>,
    promises: Pool<super::types::PromiseSpan, (ExprIdx, PromiseSiteKind, TemplateId, TemplateId)>,
    bindings: Pool<BindingSpan, (LocalIdx, Binding<'h>)>,
    capture_pool: Pool<CaptureSpan, LocalIdx>,
    pub(crate) classes: indexmap::IndexMap<ClassId, ClassInfo<'h>>,
    pub(crate) locals: hir_compat::Locals<'h>,
    pub(crate) capture_free_templates: BitSet,
    pub(crate) returns_empty_list: BitSet,
    pub(crate) location_types: IdxVec<LocId, Ty>,
    pub(crate) max_func_id: FuncId,
}

mod build;
mod scan;

impl<'h> ModuleIndex<'h> {
    pub(super) fn runtime_template(&self, name: &str) -> perry_wit_diagnostics::Result<TemplateId> {
        self.runtime_functions.get(name).copied().ok_or_else(|| {
            perry_wit_diagnostics::Diagnostic::internal(format!("runtime.ts has no {name}"))
        })
    }

    pub(super) fn builtins(&self) -> impl Iterator<Item = TemplateId> + use<'h> {
        self.views
            .ids()
            .take(self.builtin_templates_end)
            .skip(TemplateId::INIT.index() + 1)
    }

    pub(super) fn hierarchy_annotation(
        &self,
        decls: &crate::shapes::Declarations<'_>,
        kind: super::types::TyKind,
    ) -> bool {
        kind.nominal()
            .and_then(|(name, _)| decls.symbol(name)?.class_id())
            .is_some_and(|id| self.class(id).hierarchy)
    }

    pub(super) fn builtin(&self, expr: &Expr) -> Option<TemplateId> {
        let Expr::PropertyGet {
            object, property, ..
        } = expr
        else {
            return None;
        };
        if hir_compat::global_receiver(object) {
            return self.global_builtin(property);
        }
        let class = hir_compat::global_name(object)?;
        let homes = Home::statics(class);
        if homes.is_empty() || self.global_builtin(class).is_some() {
            return None;
        }
        // A constructor without a boxed value can still supply its frozen static functions.
        self.script_template(homes, BuiltinKey::Name(property))
    }

    pub(super) fn builtin_at(&self, homes: Homes, name: &str) -> Option<TemplateId> {
        self.builtins().find(|&id| {
            matches!(self.view(id).kind, TemplateKind::Builtin(b) if b.homes().intersects(homes) && b.matches(&|key| key.named(name)))
        })
    }

    pub(super) fn script_template(&self, homes: &[Home], key: BuiltinKey) -> Option<TemplateId> {
        homes.iter().find_map(|&home| {
            self.builtins().find_map(|id| {
                let TemplateKind::Builtin(builtin) = self.views[id].kind else {
                    return None;
                };
                builtin.script(home, key).map(|_| id)
            })
        })
    }

    pub(super) fn prototype_function(&self, expr: &Expr) -> Option<TemplateId> {
        let (base, hir_compat::MemberKey::Named(key, _)) = hir_compat::member(expr)? else {
            return None;
        };
        self.script_template(
            Home::prototype(builtin_prototype(base)?),
            BuiltinKey::Name(key),
        )
    }

    /// The template of the call without `new` of the global constructor `row`, which
    /// [Self::build] adds after the rows.
    pub(super) fn call_template(&self, row: &Builtin) -> Option<TemplateId> {
        row.call?;
        (self.views.ids().skip(self.builtin_templates_end)).find(|&id| {
            matches!(self.views[id].kind, TemplateKind::BuiltinCall(call) if call.key == row.key)
        })
    }

    /// The row of the global function `name`.
    pub(super) fn global_builtin(&self, name: &str) -> Option<TemplateId> {
        self.builtins().find(|&id| {
            matches!(self.views[id].kind, TemplateKind::Builtin(b) if b.home == Home::Global)
                && self.views[id].name == name
        })
    }

    pub(crate) fn closure_owner(&self, t: TemplateId) -> Option<TemplateId> {
        self.layouts[t].closure_owner
    }

    fn enclosing_function(&self, mut template: TemplateId) -> &TemplateView<'h> {
        while let Some(owner) = self.closure_owner(template) {
            template = owner;
        }
        self.view(template)
    }

    pub(crate) fn in_runtime(&self, template: TemplateId) -> bool {
        crate::modules::runtime_member(&self.enclosing_function(template).name).is_some()
    }

    pub(super) fn captured_class(&self, template: TemplateId) -> Option<ClassId> {
        if !self.view(template).uses_class_environment {
            return None;
        }
        self.enclosing_function(self.closure_owner(template)?)
            .class_environment()
    }
    pub(super) fn parameter_use(&self, template: TemplateId, param: &Param) -> ParameterUse {
        let view = self.view(template);
        if matches!(view.kind, TemplateKind::Function | TemplateKind::Closure(_))
            && !param.is_rest
            && param.default.is_none()
            && view.arguments.is_none()
            && let Some(local) = self.local_idx(param.id)
        {
            let flags = self.locals.rows[local].flags;
            if flags.implicit_parameter(param)
                && !flags.contains(LocalFlags::TYPED_USE)
                && !flags.intersects(LocalFlags::WRITTEN)
                && !flags.contains(LocalFlags::CAPTURED)
            {
                return if flags.contains(LocalFlags::DYNAMIC_USE) {
                    ParameterUse::Dynamic
                } else {
                    ParameterUse::Unused
                };
            }
        }
        ParameterUse::Typed
    }

    pub(super) fn promises(
        &self,
        template: TemplateId,
    ) -> &[(ExprIdx, PromiseSiteKind, TemplateId, TemplateId)] {
        &self.promises[self.layouts[template].promises]
    }
    pub(super) fn bindings(&self, template: TemplateId) -> &[(LocalIdx, Binding<'h>)] {
        &self.bindings[self.layouts[template].bindings]
    }
    pub(crate) fn view(&self, id: TemplateId) -> &TemplateView<'h> {
        &self.views[id]
    }
    pub(crate) fn class(&self, id: ClassId) -> &ClassInfo<'h> {
        &self.classes[&id]
    }
    pub(crate) fn is_empty_object_expr(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Object(fields) => fields.is_empty(),
            Expr::New { args, .. } if args.is_empty() => self
                .expressions
                .literal(expr)
                .is_some_and(|fields| fields.is_empty()),
            _ => false,
        }
    }
    pub(crate) fn template_captures(&self, t: TemplateId) -> &[LocalIdx] {
        &self.capture_pool[self.layouts[t].captures]
    }
    pub(super) fn share_module_bindings(&mut self, template: TemplateId) {
        for &local in &self.capture_pool[self.layouts[template].module_references] {
            self.locals.rows[local]
                .flags
                .insert(LocalFlags::GLOBAL_SLOT);
        }
    }

    pub(super) fn closure_references(
        &self,
        template: TemplateId,
    ) -> impl Iterator<Item = LocalIdx> + '_ {
        self.template_captures(template)
            .iter()
            .chain(&self.capture_pool[self.layouts[template].module_references])
            .copied()
    }

    pub(super) fn activation_slots(&self, t: TemplateId) -> usize {
        self.layouts[t].activation_slots as usize
    }
    pub(crate) fn template_of_func(&self, id: FuncId) -> Option<TemplateId> {
        self.functions.get(id as usize).copied().flatten()
    }
    pub(crate) fn ancestry(&self, class: ClassId) -> impl Iterator<Item = ClassId> + '_ {
        std::iter::successors(Some(class), |id| self.class(*id).parent).take(self.classes.len())
    }
    /// The nearest descriptor shadows both halves of any inherited accessor.
    fn class_members<'a>(
        &'a self,
        class: ClassId,
        home: ClassHome,
        name: &'a str,
    ) -> impl Iterator<Item = (MemberKind, TemplateId)> + 'a {
        self.ancestry(class)
            .find_map(|id| {
                let mut matching = self
                    .class(id)
                    .members
                    .iter()
                    .filter(move |(member, _)| {
                        !member.private() && member.home == home && member.name == name
                    })
                    .peekable();
                matching.peek()?;
                Some(matching)
            })
            .into_iter()
            .flatten()
            .map(|(member, template)| (member.kind, *template))
    }

    pub(super) fn prototype_member(
        &self,
        class: ClassId,
        name: &str,
        kind: MemberKind,
    ) -> Option<TemplateId> {
        self.class_members(class, ClassHome::Prototype, name)
            .find_map(|(member, template)| (member == kind).then_some(template))
    }

    pub(super) fn static_member(
        &self,
        class: ClassId,
        name: &str,
    ) -> Option<(MemberKind, TemplateId)> {
        self.class_members(class, ClassHome::Constructor, name)
            .next()
    }

    pub(crate) fn local_idx(&self, id: LocalId) -> Option<LocalIdx> {
        self.locals.index(id)
    }

    fn set_func_template(&mut self, id: FuncId, template: TemplateId) {
        let index = id as usize;
        if let Some(slot) = self.functions.get_mut(index) {
            *slot = Some(template);
        } else {
            self.functions.resize(index, None);
            self.functions.push(Some(template));
        }
    }

    /// Start with the count alone. Scanning can require the complete arguments object.
    fn add_template(&mut self, mut view: TemplateView<'h>) -> TemplateId {
        // Perry appends constructor captures after `arguments` in environment slot order
        // and prepends their rebinding assignments in that same order.
        view.capture_start = view.params.len();
        if matches!(view.kind, TemplateKind::ClassConstructor(_))
            && let Some(Stmt::Expr(Expr::LocalSet(id, value))) = view.body.first()
            && matches!(value.as_ref(), Expr::ClassCaptureValue { index: 0, .. })
        {
            view.capture_start = view.params.iter().take_while(|p| p.id != *id).count();
        }
        view.arguments = view
            .call_params()
            .next_back()
            .filter(|hidden| hidden.arguments_object.is_some())
            .map(|hidden| ArgumentsUse::Count(hidden.id));
        self.layouts.push(TemplateLayout::default());
        self.views.push(view)
    }

    fn register_type_params(
        &mut self,
        ctx: &Context,
        owner: GenericOwner,
        params: &[perry_hir::types::TypeParam],
    ) {
        for (index, p) in params.iter().enumerate() {
            let name = crate::shapes::TypeName::new(ctx, p.name.clone());
            self.type_slots.insert((owner, name), index);
        }
    }

    fn register_member(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        kind: TemplateKind,
        func: &'h Function,
        explicit_return: bool,
    ) -> TemplateId {
        self.max_func_id = self.max_func_id.max(func.id);
        let mut view = TemplateView::from_function(kind, func, explicit_return, scan);
        // Perry makes a method of an object literal that captures nothing a module function.
        view.constructible &= !scan.declarations.is_method_at(func.byte_offset)
            && !scan.locations.is_namespace_method(func.byte_offset);
        let tid = self.add_template(view);
        self.set_func_template(func.id, tid);
        self.scan_params(scan, &func.params, tid);
        self.scan_stmts(scan, self.view(tid).body, tid);
        tid
    }

    fn add_location(&mut self, initial: Ty) -> LocId {
        self.location_types.push(initial)
    }

    fn ensure_local(
        &mut self,
        id: LocalId,
        owner: TemplateId,
        declared: Ty,
        flags: LocalFlags,
    ) -> LocalIdx {
        if let Some(existing) = self.locals.index(id) {
            return existing;
        }
        let storage = if flags.contains(LocalFlags::MODULE) {
            LocalStorage::Module(self.add_location(Ty::BOTTOM))
        } else {
            let layout = &mut self.layouts[owner];
            let slot = layout.activation_slots;
            layout.activation_slots += 1;
            LocalStorage::Activation(slot)
        };
        self.locals.insert(LocalInfo {
            iteration: None,
            element: None,
            span: None,
            id,
            owner,
            declared,
            annotation: declared,
            storage,
            flags,
        })
    }

    pub(super) fn param_local(&self, param: &Param) -> perry_wit_diagnostics::Result<LocalIdx> {
        self.local_idx(param.id).ok_or_else(|| {
            perry_wit_diagnostics::internal!("missing indexed parameter {}", param.name)
        })
    }
}

struct ScanCtx<'h, 'a> {
    locations: &'a hir_compat::Locations<'a>,
    static_uses: Vec<(ExprIdx, &'h str, &'h str)>,
    static_home: Option<&'h str>,
    /// The classes that a function defines on each call.
    per_evaluation: Vec<&'h str>,
    /// Fields of object-literal classes by name, the only identity `new` has for them. These
    /// classes have no [`ClassId`]; each `new` site records its fields by site.
    literals: HashMap<&'h str, &'h [perry_hir::ir::ClassField]>,
    decls: &'a crate::shapes::Declarations<'h>,
    strings: crate::source::ConstantStrings<'h>,
    regex_constructors: Vec<(ExprIdx, crate::source::RegExpArguments<'h>)>,
    ctx: &'a Context,
    declarations: &'h crate::source::ModuleDeclarations,
    types: &'a mut TypeTable,
    promise_sites: Vec<(TemplateId, PromiseSite)>,
    bindings: IdxVec<TemplateId, Vec<(LocalIdx, Binding<'h>)>>,
    defined_locals: BitSet,
    pending_captures: Vec<(LocalId, bool, bool)>,
    external_uses: Vec<(TemplateId, LocalId)>,
    checked_globals: Vec<LocalId>,
}
