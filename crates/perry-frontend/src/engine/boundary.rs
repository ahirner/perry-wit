//! Single-pass boundary indexing over Perry HIR.
use super::BitSet;
mod expressions;
use super::types::ExprIdx;
pub(crate) use super::types::LocalFlags;
use super::types::{
    BindingSpan, Capture, CaptureSpan, ClassId, Idx, IdxVec, InitialValue, LocId, LocalAccess,
    LocalAddress, LocalIdx, LocalInfo, LocalStorage, Pool, Rebinding, Sharing, TemplateId,
    TypeTable,
};
use super::{
    decisions::{SiteResolution, SiteRows},
    types::Property,
};
use crate::hir_compat;
use crate::source::{ClassHome, MemberKind, NamedMember};
pub(crate) use expressions::Expressions;
use perry_hir::{
    ir::{Expr, Function, Param, Stmt},
    types::{FuncId, LocalId, Type as HirType},
    walker::{stmt_any_expr, walk_expr_children},
};
use pliron::context::Context;
use rustc_hash::FxHashMap;
use std::collections::{BTreeSet, HashMap, HashSet};

use perry_input::builtin::*;

#[derive(Clone, Copy)]
pub(super) enum PropertyCall {
    Get,
    Set,
    Assign,
    MapGet,
    MapSet,
    SetAdd,
}

impl Property {
    pub(in crate::engine) fn symbol(types: &mut TypeTable, expr: &Expr) -> Self {
        match expr.known_symbol() {
            Some(name) => Self::Symbol(types.intern_name(&name)),
            None => Self::AnySymbol,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TemplateKind {
    ModuleInit,
    Builtin(&'static Builtin),
    Function,
    FieldInitializers(ClassId),
    ClassConstructor(ClassId),
    ClassMember(ClassId, MemberKind),
    Closure(ExprIdx),
    Settler {
        site: ExprIdx,
        kind: perry_mir::SettleKind,
        offset: u32,
    },
}

impl TemplateKind {
    pub(super) fn resolve_site(self) -> Option<ExprIdx> {
        match self {
            Self::Settler {
                kind: perry_mir::SettleKind::Fulfill,
                site,
                ..
            } => Some(site),
            _ => None,
        }
    }

    pub(crate) fn shared_function(self) -> bool {
        matches!(self, Self::Function | Self::Builtin(_))
    }

    pub(super) fn constructs_instance(self) -> bool {
        matches!(self, Self::ClassConstructor(_) | Self::FieldInitializers(_))
    }

    pub(super) fn is_class_member(self) -> bool {
        matches!(self, Self::ClassMember(..))
    }

    pub(super) fn is_accessor(self) -> bool {
        match self {
            Self::Builtin(builtin) => {
                builtin.key.is_getter() || matches!(builtin.key, BuiltinKey::Setter(_))
            }
            Self::ClassMember(_, kind) => kind != MemberKind::Method,
            _ => false,
        }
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
    pub(super) property_call: Option<PropertyCall>,
    /// Whether the body reads class environment slots or calls a `super` method.
    uses_class_environment: bool,
    pub(crate) name: std::borrow::Cow<'h, str>,
    /// The ECMAScript `Function.prototype.name` for boxed function objects.
    pub(crate) js_name: std::borrow::Cow<'h, str>,
    pub(crate) func_id: FuncId,
    pub(crate) params: &'h [Param],
    capture_start: usize,
    pub(crate) result: &'h HirType,
    pub(crate) body: &'h [Stmt],
    pub(crate) type_params: &'h [perry_hir::types::TypeParam],
    pub(crate) is_async: bool,
    pub(crate) is_generator: bool,
    pub(crate) constructible: bool,
    pub(crate) captures_this: bool,
    pub(crate) arguments: Option<ArgumentsUse>,
    pub(super) uses_this: bool,
    pub(crate) generator_controls: Option<[LocalId; 4]>,
    /// Whether the body makes generator objects: a generator function.
    pub(crate) generator: Option<super::types::GeneratorKind>,
    pub(crate) explicit_return: bool,
    embedded: bool,
}

impl<'h> TemplateView<'h> {
    pub(crate) fn function_prototype(&self) -> &'static str {
        use super::types::GeneratorKind;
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
    pub(crate) fn generator_environment(&self) -> Option<super::types::GeneratorKind> {
        self.generator
            .filter(|_| matches!(self.kind, TemplateKind::Closure(_)))
    }

    fn call_params(&self) -> impl DoubleEndedIterator<Item = &'h Param> + use<'h> {
        self.params.iter().take(self.capture_start)
    }

    pub(crate) fn next_only(&self) -> bool {
        self.generator_controls.is_some() && self.params.len() == 1
    }

    pub(super) fn input_arity(&self) -> usize {
        match self.kind {
            TemplateKind::Settler { .. } => 1,
            _ => self.params.len(),
        }
    }

    pub(crate) fn source_params(&self) -> impl DoubleEndedIterator<Item = &'h Param> {
        self.call_params()
            .filter(|param| param.arguments_object.is_none())
    }

    pub(super) fn variadic(&self) -> bool {
        self.arguments.is_some() || self.source_params().any(|p| p.is_rest)
    }

    pub(super) fn accepted_inputs<'i, T>(&self, inputs: &'i [T]) -> &'i [T] {
        if self.variadic() {
            inputs
        } else {
            &inputs[..inputs.len().min(self.fixed_params())]
        }
    }

    pub(super) fn fixed_params(&self) -> usize {
        if matches!(self.kind, TemplateKind::Settler { .. }) {
            return self.input_arity();
        }
        self.source_params()
            .take_while(|param| !param.is_rest)
            .count()
    }

    /// Array built-ins infer each argument independently. A bound on its type parameter
    /// relates it to the receiver element, including the list alternative of `T | T[]`.
    pub(super) fn argument_bound(&self, position: usize) -> Option<&HirType> {
        let (_, param) = self
            .source_params()
            .enumerate()
            .find(|(i, param)| param.is_rest || *i == position)?;
        let ty = match &param.ty {
            HirType::Array(item) if param.is_rest => item.as_ref(),
            ty => ty,
        };
        let (HirType::TypeVar(name) | HirType::Named(name)) = ty else {
            return None;
        };
        self.type_params
            .iter()
            .find(|var| var.name == *name)?
            .constraint
            .as_deref()
    }

    pub(crate) fn class_capture(&self, position: usize) -> Option<u32> {
        position.checked_sub(self.capture_start).map(|i| i as u32)
    }

    pub(super) fn takes_captures(&self) -> bool {
        self.capture_start < self.params.len()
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
            property_call: None,
            freezes_objects: matches!(kind, TemplateKind::Builtin(b) if matches!(b.action, BoxedBuiltin::SetIntegrity(_))),
            uses_class_environment: false,
            name: name.into(),
            js_name: match kind {
                TemplateKind::Builtin(b) => b.key.js_name(),
                _ => "".into(),
            },
            func_id: 0,
            params: &[],
            capture_start: 0,
            result: &HirType::Void,
            body: &[],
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
            embedded: false,
        }
    }

    fn from_function(kind: TemplateKind, f: &'h Function) -> Self {
        let signature = hir_compat::Signature::function(f);
        Self {
            js_name: "".into(),
            func_id: f.id,
            params: &f.params,
            result: signature.result,
            body: &f.body,
            type_params: signature.type_params,
            generator: signature.generator,
            is_async: f.is_async,
            is_generator: f.is_generator,
            constructible: matches!(kind, TemplateKind::Function) && !f.is_async && !f.is_generator,
            explicit_return: false,
            ..Self::synthetic(kind, &f.name)
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct BuiltinEntry {
    pub(super) template: TemplateId,
    pub(super) home: Home,
    pub(super) key: BuiltinKey<'static>,
    pub(super) property: Property,
    pub(super) is_data: bool,
    pub(super) primary: bool,
}

type Descriptor = smallvec::SmallVec<[(MemberKind, TemplateId); 1]>;

pub(crate) struct ClassInfo<'h> {
    pub(crate) declaration: &'h perry_hir::ir::Class,
    pub(crate) field_init: Option<TemplateId>,
    pub(crate) ctor: Option<TemplateId>,
    pub(super) direct_constructor: bool,
    pub(super) parent: Option<ClassId>,
    pub(super) hierarchy: bool,
    pub(super) members: Vec<(NamedMember<'h>, TemplateId)>,
    descriptors: [FxHashMap<&'h str, Descriptor>; 2],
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
    captures: CaptureSpan,
    module_references: CaptureSpan,
    activation_slots: u32,
    closure_owner: Option<TemplateId>,
}

#[derive(Default)]
pub(crate) struct ModuleIndex<'h> {
    pub(super) expressions: Expressions<'h>,
    pub(super) global_keys: FxHashMap<ExprIdx, Vec<&'h str>>,
    pub(crate) views: IdxVec<TemplateId, TemplateView<'h>>,
    runtime_functions: HashMap<&'h str, TemplateId>,
    pub(super) functions: Vec<Option<TemplateId>>,
    layouts: IdxVec<TemplateId, TemplateLayout>,
    pub(super) call_offsets: SiteRows<u32>,
    pub(super) settlers: SiteRows<[TemplateId; 2]>,
    bindings: Pool<BindingSpan, (LocalIdx, Binding<'h>)>,
    capture_pool: Pool<CaptureSpan, LocalIdx>,
    pub(crate) classes: indexmap::IndexMap<ClassId, ClassInfo<'h>>,
    pub(super) has_class_inheritance: bool,
    pub(super) builtins_by_name: FxHashMap<&'static str, Vec<BuiltinEntry>>,
    pub(super) global_builtins: FxHashMap<&'static str, TemplateId>,
    pub(super) builtins_by_symbol: FxHashMap<&'static str, Vec<BuiltinEntry>>,
    pub(super) builtin_members: Vec<BuiltinEntry>,
    pub(super) class_methods_by_name: FxHashMap<&'h str, Vec<TemplateId>>,
    pub(super) all_public_class_methods: Vec<TemplateId>,
    pub(super) numeric_class_methods: Vec<TemplateId>,
    pub(super) class_member_activation: FxHashMap<TemplateId, (ClassId, ClassHome)>,
    pub(crate) locals: crate::engine::iteration::Locals<'h>,
    pub(crate) capture_free_templates: BitSet,
    pub(super) locations: IdxVec<LocId, ()>,
    pub(super) receivers: BitSet,
    pub(crate) max_func_id: FuncId,
}

mod build;
mod scan;

impl<'h> ModuleIndex<'h> {
    pub(super) fn local(&self, id: LocalIdx) -> LocalInfo<'h> {
        self.locals[id]
    }
    pub(super) fn runtime_template(&self, name: &str) -> perry_wit_diagnostics::Result<TemplateId> {
        self.runtime_functions.get(name).copied().ok_or_else(|| {
            perry_wit_diagnostics::Diagnostic::internal(format!("runtime.ts has no {name}"))
        })
    }

    pub(super) fn builtins(&self) -> impl Iterator<Item = (TemplateId, &'static Builtin)> {
        self.views
            .iter_enumerated()
            .skip(TemplateId::INIT.index() + 1)
            .map_while(|(id, view)| match view.kind {
                TemplateKind::Builtin(row) => Some((id, row)),
                _ => None,
            })
    }

    pub(super) fn builtin(&self, expr: &Expr) -> Option<TemplateId> {
        let Expr::PropertyGet {
            object, property, ..
        } = expr
        else {
            return None;
        };
        if hir_compat::global_receiver(object) {
            return self.builtin_at(Homes::of(&[Home::Global]), property);
        }
        let class = hir_compat::global_name(object)?;
        let homes = Home::statics(class);
        if homes.is_empty() || self.global_builtin(class).is_some() {
            return None;
        }
        // Reading a frozen method does not expose its entire namespace.
        self.method_template(homes, BuiltinKey::Name(property))
    }

    pub(super) fn builtin_at(&self, homes: Homes, name: &str) -> Option<TemplateId> {
        self.builtins_by_name.get(name)?.iter().find_map(|entry| {
            homes
                .intersects(Homes::of(&[entry.home]))
                .then_some(entry.template)
        })
    }

    pub(super) fn method_template(&self, homes: &[Home], key: BuiltinKey) -> Option<TemplateId> {
        let entries = match key {
            BuiltinKey::Name(name) | BuiltinKey::Getter(name) | BuiltinKey::Setter(name) => {
                self.builtins_by_name.get(name)?
            }
            BuiltinKey::Symbol(name) | BuiltinKey::SymbolGetter(name) => {
                self.builtins_by_symbol.get(name)?
            }
            BuiltinKey::Field(_) => return None,
        };
        homes.iter().find_map(|&home| {
            entries.iter().find_map(|entry| {
                (!entry.is_data && entry.home == home && entry.key == key).then_some(entry.template)
            })
        })
    }

    pub(super) fn prototype_function(&self, expr: &Expr) -> Option<TemplateId> {
        let (base, hir_compat::MemberKey::Named(key, _)) = hir_compat::member(expr)? else {
            return None;
        };
        self.method_template(
            Home::prototype(builtin_prototype(base)?),
            BuiltinKey::Name(key),
        )
    }

    /// The row of the global function `name`.
    pub(super) fn global_builtin(&self, name: &str) -> Option<TemplateId> {
        self.global_builtins.get(name).copied()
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

    pub(super) fn keeps_originals(&self, template: TemplateId) -> bool {
        self.enclosing_function(template).embedded && !self.in_runtime(template)
    }

    pub(crate) fn in_runtime(&self, template: TemplateId) -> bool {
        perry_input::names::runtime_member(&self.enclosing_function(template).name).is_some()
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
            let info = self.locals[local];
            let flags = info.flags;
            if (info.implicit_parameter()
                || flags.contains(LocalFlags::INPUT_ONLY_TYPE)
                    && !flags.contains(LocalFlags::DYNAMIC_USE))
                && !flags.contains(LocalFlags::TYPED_USE)
                && !info.reassigned()
                && !info.captured()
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

    pub(super) fn bindings(&self, template: TemplateId) -> &[(LocalIdx, Binding<'h>)] {
        &self.bindings[self.layouts[template].bindings]
    }
    pub(crate) fn view(&self, id: TemplateId) -> &TemplateView<'h> {
        &self.views[id]
    }
    pub(crate) fn class(&self, id: ClassId) -> &ClassInfo<'h> {
        &self.classes[&id]
    }
    pub(crate) fn template_captures(&self, t: TemplateId) -> &[LocalIdx] {
        &self.capture_pool[self.layouts[t].captures]
    }
    pub(super) fn share_bindings(&mut self, template: TemplateId, escapes: bool) {
        let layout = &self.layouts[template];
        for &local in &self.capture_pool[layout.module_references] {
            self.locals[local].share();
        }
        if escapes {
            for &local in &self.capture_pool[layout.captures] {
                let binding = &mut self.locals[local];
                if binding.capture == Capture::BeforeDeclaration || binding.reassigned() {
                    binding.share();
                }
            }
        }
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
    pub(super) fn class_members(
        &self,
        class: ClassId,
        home: ClassHome,
        name: &str,
    ) -> impl Iterator<Item = (MemberKind, TemplateId)> + '_ {
        self.ancestry(class)
            .find_map(|owner| self.class(owner).descriptors[home as usize].get(name))
            .into_iter()
            .flatten()
            .copied()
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

    fn register_member(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        kind: TemplateKind,
        func: &'h Function,
    ) -> TemplateId {
        self.max_func_id = self.max_func_id.max(func.id);
        let mut view = TemplateView::from_function(kind, func);
        // Perry makes a method of an object literal that captures nothing a module function.
        view.constructible &= !scan.declarations.is_method_at(func.byte_offset);
        view.embedded = scan.locations.is_embedded(func.byte_offset);
        let tid = self.add_template(view);
        self.set_func_template(func.id, tid);
        self.scan_params(scan, &func.params, tid);
        self.scan_stmts(scan, self.view(tid).body, tid);
        tid
    }

    fn ensure_local(
        &mut self,
        id: LocalId,
        owner: TemplateId,
        written: &'h HirType,
        flags: LocalFlags,
    ) -> LocalIdx {
        if let Some(existing) = self.locals.index(id) {
            return existing;
        }
        let storage = if flags.contains(LocalFlags::MODULE) {
            LocalStorage::Module(self.locations.push(()))
        } else {
            let layout = &mut self.layouts[owner];
            let slot = layout.activation_slots;
            layout.activation_slots += 1;
            LocalStorage::Activation(slot)
        };
        self.locals.insert(LocalInfo {
            sharing: Sharing::Direct,
            rebinding: Rebinding::Never,
            capture: Capture::None,
            initial: InitialValue::Supplied,
            role: None,
            element: None,
            span: None,
            id,
            address: LocalAddress { owner, storage },
            written,
            initializer: None,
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
    globals: scan::GlobalReceivers<'h>,
    locations: &'a hir_compat::Locations<'a>,
    static_uses: Vec<(ExprIdx, &'h str, &'h str)>,
    static_home: Option<&'h str>,
    /// The classes that a function defines on each call.
    per_evaluation: Vec<&'h str>,
    class_captures: crate::engine::iteration::ClassCaptures<'h>,
    /// Fields of object-literal classes by name, the only identity `new` has for them. These
    /// classes have no [`ClassId`]; each `new` site records its fields by site.
    literals: HashMap<&'h str, &'h [perry_hir::ir::ClassField]>,
    decls: &'a crate::shapes::Declarations<'h>,
    ctx: &'a Context,
    declarations: &'h crate::source::ModuleDeclarations,
    types: &'a mut TypeTable,
    bindings: IdxVec<TemplateId, Vec<(LocalIdx, Binding<'h>)>>,
    defined_locals: BitSet,
    external_uses: Vec<(TemplateId, LocalId, LocalAccess, bool)>,
}
