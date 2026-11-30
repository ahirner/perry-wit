//! Single-pass boundary indexing over Perry HIR.
use super::BitSet;
use super::plans::{ExprIdx, Expressions, SiteRows};
use super::solve::SiteResolution;
pub(crate) use super::types::LocalFlags;
use super::types::{
    BindingSpan, CaptureSpan, ClassId, Idx, IdxVec, LocId, LocalIdx, LocalInfo, LocalStorage, Pool,
    RegionId, TemplateId, Ty, TypeTable,
};
use crate::completion::FALLTHROUGH;
use crate::hir_compat;
use crate::source::{CallerKind, ConstructorSites};
use perry_hir::{
    ir::{Expr, Function, Param, Stmt},
    types::{FuncId, LocalId},
    walker::{stmt_any_expr, walk_expr_children},
};
use pliron::context::Context;
use std::collections::{BTreeMap, HashMap};

pub(super) type Origins = IdxVec<TemplateId, Vec<(super::BodyOwner, CallerKind, Option<FuncId>)>>;

use perry_mir::Intrinsic;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BoxedBuiltin {
    Intrinsic(Intrinsic, Inputs),
    Call,
    Apply,
    Array,
    MapArray,
    Resume(u8),
    IteratorSelf,
    Freeze,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Inputs {
    First,
    DefaultString,
    ErrorOptions,
    BytesReceiver,
    StringIndex,
    ReceiverPacked,
    ReceiverFirst,
    Three,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BuiltinKey {
    Name(&'static str),
    Getter(&'static str),
    Symbol(&'static str),
}

impl BuiltinKey {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Name(s) | Self::Getter(s) | Self::Symbol(s) => s,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Builtin {
    pub(crate) home: &'static str,
    pub(crate) key: BuiltinKey,
    pub(crate) length: usize,
    pub(crate) constructible: bool,
    pub(crate) action: BoxedBuiltin,
}

pub(crate) const TYPED_ARRAY_CHAIN: [&str; 2] = ["Uint8Array", "%TypedArray%"];
const TYPED_ARRAY: &str = "%TypedArray%.prototype";
use BoxedBuiltin::Intrinsic as Op;
use BuiltinKey::{Getter, Name, Symbol};
use Inputs::*;
use Intrinsic::*;
macro_rules! builtins {
    ($( $home:expr, $key:expr, $length:literal, $constructible:literal, $action:expr; )*) => {
        &[$(Builtin {home: $home, key: $key, length: $length, constructible: $constructible, action: $action}),*]
    };
}
const BUILTINS: &[Builtin] = builtins! {
    "", Name("Number"), 1, false, Op(JsonToNumber, DefaultString);
    "", Name("String"), 1, false, Op(JsonDisplay, DefaultString);
    "", Name("Error"), 1, true, Op(JsonNewError, ErrorOptions);
    "", Name("Object"), 1, true, Op(JsonToObject, First);
    "", Name(TYPED_ARRAY_CHAIN[0]), 3, true, Op(JsonBytesNew, Three);
    "Number", Name("isFinite"), 1, false, Op(JsonIsFinite, First);
    TYPED_ARRAY, Getter("buffer"), 0, false, Op(BytesBuffer, BytesReceiver);
    TYPED_ARRAY, Getter("byteOffset"), 0, false, Op(BytesOffset, BytesReceiver);
    TYPED_ARRAY, Getter("byteLength"), 0, false, Op(BytesLength, BytesReceiver);
    TYPED_ARRAY, Getter("length"), 0, false, Op(BytesLength, BytesReceiver);
    "", Name("Array"), 1, true, BoxedBuiltin::Array;
    "Array", Name("isArray"), 1, false, Op(JsonIsArray, First);
    "Object", Name("freeze"), 1, false, BoxedBuiltin::Freeze;
    "Array.prototype", Name("map"), 1, false, BoxedBuiltin::MapArray;
    "Array.prototype", Name("push"), 1, false, Op(JsonArrayPush, ReceiverPacked);
    "Array.prototype", Name("join"), 1, false, Op(JsonArrayJoin, ReceiverFirst);
    "String.prototype", Name("charCodeAt"), 1, false, Op(StringCharCodeAt, Inputs::StringIndex);
    "Generator.prototype", Symbol("iterator"), 0, false, BoxedBuiltin::IteratorSelf;
    "Generator.prototype", Name("next"), 1, false, BoxedBuiltin::Resume(0);
    "Generator.prototype", Name("return"), 1, false, BoxedBuiltin::Resume(1);
    "Generator.prototype", Name("throw"), 1, false, BoxedBuiltin::Resume(2);
    "Function.prototype", Name("call"), 1, false, BoxedBuiltin::Call;
    "Function.prototype", Name("apply"), 2, false, BoxedBuiltin::Apply;
    "Object.prototype", Name("propertyIsEnumerable"), 1, false, Op(JsonEnumerableProperty, ReceiverFirst);
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TemplateKind {
    ModuleInit,
    Builtin(&'static Builtin),
    Function,
    FieldInitializers(ClassId),
    ClassConstructor(ClassId),
    ClassMethod(ClassId),
    ClassStaticMethod(ClassId),
    ClassGetter(ClassId),
    ClassSetter(ClassId),
    Closure(ExprIdx),
    PromiseResolve(ExprIdx),
    PromiseReject(ExprIdx),
}

impl TemplateKind {
    pub(super) fn is_class_member(self) -> bool {
        matches!(
            self,
            Self::ClassMethod(_)
                | Self::ClassStaticMethod(_)
                | Self::ClassGetter(_)
                | Self::ClassSetter(_)
        )
    }
}

pub(crate) struct TemplateView<'h> {
    pub(crate) kind: TemplateKind,
    pub(crate) name: std::borrow::Cow<'h, str>,
    pub(crate) func_id: FuncId,
    pub(crate) params: &'h [Param],
    pub(crate) result: Ty,
    pub(crate) body: &'h [Stmt],
    pub(crate) captures: &'h [LocalId],
    pub(crate) type_params: &'h [perry_hir::types::TypeParam],
    pub(crate) is_async: bool,
    pub(crate) is_generator: bool,
    pub(crate) constructible: bool,
    pub(crate) captures_this: bool,
    pub(crate) captures_new_target: bool,
    pub(crate) argc: Option<LocalId>,
    pub(crate) uses_this: bool,
    pub(crate) generator_controls: Option<[LocalId; 5]>,
    pub(crate) explicit_return: bool,
}

impl<'h> TemplateView<'h> {
    pub(crate) fn class_capture(&self, local: LocalId) -> Option<u32> {
        if !matches!(self.kind, TemplateKind::ClassConstructor(_)) {
            return None;
        }
        self.body.iter().find_map(|stmt| match stmt {
            Stmt::Expr(Expr::LocalSet(id, expr))
                if *id == local
                    && let Expr::ClassCaptureValue { index, .. } = expr.as_ref() =>
            {
                Some(*index)
            }
            _ => None,
        })
    }

    pub(crate) fn class_environment(&self) -> Option<ClassId> {
        use TemplateKind::*;
        let id = match self.kind {
            ClassConstructor(id)
            | ClassMethod(id)
            | ClassStaticMethod(id)
            | ClassGetter(id)
            | ClassSetter(id) => id,
            _ => return None,
        };
        self.body
            .iter()
            .any(|stmt| {
                stmt_any_expr(stmt, &mut |expr| {
                    matches!(expr, Expr::ClassEnvGet { .. } | Expr::ClassEnvSet { .. })
                })
            })
            .then_some(id)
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
            name: name.into(),
            func_id: 0,
            params: &[],
            result: Ty::VOID,
            body: &[],
            captures: &[],
            type_params: &[],
            is_async: false,
            is_generator: false,
            constructible: false,
            captures_this: false,
            captures_new_target: false,
            argc: None,
            uses_this: false,
            generator_controls: None,
            explicit_return: !matches!(kind, TemplateKind::ModuleInit),
        }
    }

    fn from_function(
        kind: TemplateKind,
        f: &'h Function,
        explicit_return: bool,
        result: Ty,
    ) -> Self {
        let body = crate::source::authored_body(&f.params, &f.body);
        Self {
            func_id: f.id,
            params: &f.params,
            result,
            body,
            captures: &f.captures,
            type_params: &f.type_params,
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
    pub(super) implicit_params: bool,
    pub(super) direct_constructor: bool,
    pub(super) parent: Option<ClassId>,
    pub(super) fields: Vec<(&'h perry_hir::ir::ClassField, Ty)>,
}

impl<'h> ClassInfo<'h> {
    pub(crate) fn prototype_members(
        &self,
    ) -> impl Iterator<Item = (&'h str, &'h Function, crate::source::MemberKind)> {
        use crate::source::MemberKind::*;
        let class = self.declaration;
        class
            .methods
            .iter()
            .map(|func| (func.name.as_str(), func, Method))
            .chain(
                [(&class.getters, Getter), (&class.setters, Setter)]
                    .into_iter()
                    .flat_map(|(methods, kind)| {
                        methods
                            .iter()
                            .map(move |(name, func)| (name.as_str(), func, kind))
                    }),
            )
    }

    pub(super) fn identity_template(&self) -> Option<TemplateId> {
        self.ctor.or(self.field_init)
    }
}

#[derive(Clone, Copy)]
pub(super) struct SourceLocal<'h> {
    pub(super) local: LocalIdx,
    pub(super) name: &'h str,
}
#[derive(Clone, Copy, Default)]
struct TemplateLayout {
    bindings: BindingSpan,
    promises: super::types::PromiseSpan,
    captures: CaptureSpan,
    references: CaptureSpan,
    activation_slots: u32,
    closure_owner: Option<TemplateId>,
    /// How the body can complete, as [`crate::completion`] flags.
    exits: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum GenericOwner {
    Function(TemplateId),
    Class(ClassId),
}

/// The expression sites one template registers while scanning a statement list or a test.
pub(super) struct SourceRegion {
    pub(super) template: TemplateId,
    pub(super) sites: std::ops::Range<ExprIdx>,
}

/// Source regions whose writes end narrowing guards. A test is keyed by its expression. A
/// statement list is keyed by its anchor, the first expression the index scans directly in one of
/// its statements, which no other list holds directly. A list without an anchor holds no
/// expression outside its nested lists, so their regions cover its writes.
#[derive(Default)]
pub(crate) struct Regions {
    pub(super) rows: IdxVec<RegionId, SourceRegion>,
    bodies: SiteRows<RegionId>,
    tests: SiteRows<RegionId>,
}

/// What the index scans for a statement outside its nested statement lists: an expression, or
/// else the lists that hold all of the statement's expressions.
enum Scanned<'a> {
    Expression(&'a Expr),
    Lists([&'a [Stmt]; 3]),
}

impl<'a> Scanned<'a> {
    fn of(locals: &hir_compat::Locals<'_>, stmt: &'a Stmt) -> Self {
        if let Some(branch) = locals.dense_statements(stmt) {
            return Self::Lists([branch, &[], &[]]);
        }
        let expression = match stmt {
            Stmt::Let { init: value, .. } | Stmt::Return(value, _) => value.as_ref(),
            Stmt::Throw(value) => Some(value),
            Stmt::If { condition, .. }
            | Stmt::While { condition, .. }
            | Stmt::DoWhile { condition, .. } => Some(condition),
            Stmt::Switch { discriminant, .. } => Some(discriminant),
            Stmt::For {
                init,
                condition,
                update,
                body,
            } => match condition.as_ref().or(update.as_ref()) {
                Some(test) => Some(test),
                None => {
                    let init = init.as_deref().map(std::slice::from_ref);
                    return Self::Lists([init.unwrap_or_default(), body, &[]]);
                }
            },
            Stmt::Try {
                body,
                catch,
                finally,
                ..
            } => {
                let catch = catch.as_ref().map(|catch| catch.body.as_slice());
                let finally = finally.as_deref();
                return Self::Lists([body, catch.unwrap_or_default(), finally.unwrap_or_default()]);
            }
            Stmt::Labeled { body, .. } => {
                return Self::Lists([std::slice::from_ref(body), &[], &[]]);
            }
            Stmt::Break
            | Stmt::Continue
            | Stmt::LabeledBreak(_)
            | Stmt::LabeledContinue(_)
            | Stmt::ReleaseBoxes(_) => None,
            other => {
                let mut first = None;
                stmt_any_expr(other, &mut |expr| {
                    first = Some(expr);
                    true
                });
                first
            }
        };
        expression.map_or(Self::Lists([&[]; 3]), Self::Expression)
    }
}

impl Regions {
    fn anchor(
        locals: &hir_compat::Locals<'_>,
        expressions: &Expressions<'_>,
        body: &[Stmt],
    ) -> Option<ExprIdx> {
        body.iter()
            .find_map(|stmt| match Scanned::of(locals, stmt) {
                Scanned::Expression(expr) => expressions.index(expr),
                Scanned::Lists(_) => None,
            })
    }

    /// Calls `found` with the regions that hold the writes of `body` and of each of `tests`.
    pub(crate) fn of<'t>(
        &self,
        locals: &hir_compat::Locals<'_>,
        expressions: &Expressions<'_>,
        body: &[Stmt],
        tests: impl IntoIterator<Item = &'t Expr>,
        found: &mut impl FnMut(RegionId),
    ) {
        match Self::anchor(locals, expressions, body) {
            Some(anchor) => {
                if let Some(&region) = self.bodies.get(anchor) {
                    found(region);
                }
            }
            None => {
                for stmt in body {
                    if let Scanned::Lists(lists) = Scanned::of(locals, stmt) {
                        for list in lists {
                            self.of(locals, expressions, list, [], found);
                        }
                    }
                }
            }
        }
        for test in tests {
            if let Some(&region) = expressions
                .index(test)
                .and_then(|site| self.tests.get(site))
            {
                found(region);
            }
        }
    }
}

fn reads_arguments_value(expr: &Expr, local: LocalId) -> bool {
    match expr {
        Expr::PropertyGet {
            object, property, ..
        } if property == "length" && matches!(&**object, Expr::LocalGet(id) if *id == local) => {
            false
        }
        Expr::LocalGet(id) | Expr::LocalSet(id, _) | Expr::Update { id, .. } if *id == local => {
            true
        }
        Expr::Closure {
            captures,
            mutable_captures,
            ..
        } => captures.contains(&local) || mutable_captures.contains(&local),
        _ => {
            let mut used = false;
            walk_expr_children(expr, &mut |child| {
                used |= reads_arguments_value(child, local)
            });
            used
        }
    }
}

#[derive(Default)]
pub(crate) struct ModuleIndex<'h> {
    pub(crate) freezes_objects: bool,
    pub(super) regions: Regions,
    /// Whether each arm of an `if` statement falls through, by the statement's condition.
    arms: SiteRows<[bool; 2]>,
    pub(super) type_slots: HashMap<(GenericOwner, crate::shapes::TypeName), usize>,
    pub(super) external_uses: Vec<(TemplateId, LocalId)>,
    pub(super) expressions: super::plans::Expressions<'h>,
    pub(crate) views: IdxVec<TemplateId, TemplateView<'h>>,
    pub(super) functions: Vec<Option<TemplateId>>,
    pub(super) literal_params: IdxVec<TemplateId, BitSet>,
    layouts: IdxVec<TemplateId, TemplateLayout>,
    pub(super) events: Vec<((TemplateId, ExprIdx), &'h Expr)>,
    promises: Pool<super::types::PromiseSpan, (ExprIdx, TemplateId, TemplateId)>,
    bindings: Pool<BindingSpan, SourceLocal<'h>>,
    capture_pool: Pool<CaptureSpan, LocalId>,
    pub(crate) classes: indexmap::IndexMap<ClassId, ClassInfo<'h>>,
    pub(crate) locals: hir_compat::Locals<'h>,
    pub(crate) capture_free_templates: BitSet,
    pub(crate) returns_empty_list: BitSet,
    pub(crate) location_types: IdxVec<LocId, Ty>,
    pub(crate) max_func_id: FuncId,
}

mod build;

impl<'h> ModuleIndex<'h> {
    pub(super) fn builtins(&self) -> impl Iterator<Item = TemplateId> + use<'h> {
        self.views
            .ids()
            .skip(TemplateId::INIT.index() + 1)
            .take(BUILTINS.len())
    }

    pub(super) fn builtin(&self, expr: &Expr) -> Option<TemplateId> {
        let Expr::PropertyGet {
            object, property, ..
        } = expr
        else {
            return None;
        };
        if !hir_compat::global_receiver(object) {
            return None;
        }
        self.builtins().find(|&id| {
            matches!(self.views[id].kind, TemplateKind::Builtin(b) if b.home.is_empty())
                && self.views[id].name == property.as_str()
        })
    }

    fn test_parameter(&mut self, owner: TemplateId, expr: &Expr) {
        if let Expr::LocalGet(local) = expr
            && let Some(i) = self.view(owner).params.iter().position(|p| p.id == *local)
        {
            self.literal_params[owner].insert(i);
        }
    }
    pub(crate) fn closure_owner(&self, t: TemplateId) -> Option<TemplateId> {
        self.layouts[t].closure_owner
    }
    pub(super) fn promises(&self, template: TemplateId) -> &[(ExprIdx, TemplateId, TemplateId)] {
        &self.promises[self.layouts[template].promises]
    }
    pub(super) fn bindings(&self, template: TemplateId) -> &[SourceLocal<'h>] {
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
    pub(crate) fn is_non_global_local(&self, id: LocalId) -> bool {
        self.local_idx(id)
            .is_some_and(|li| !self.locals.rows[li].flags.contains(LocalFlags::MODULE))
    }
    pub(crate) fn template_captures(&self, t: TemplateId) -> &[LocalId] {
        &self.capture_pool[self.layouts[t].captures]
    }
    pub(crate) fn closure_references(&self, template: TemplateId) -> &[LocalId] {
        &self.capture_pool[self.layouts[template].references]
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
    pub(super) fn instance_method(&self, class: ClassId, name: &str) -> Option<TemplateId> {
        self.ancestry(class)
            .find_map(|id| self.method_template(&self.class(id).declaration.methods, name))
    }
    pub(super) fn method_template(&self, methods: &[Function], name: &str) -> Option<TemplateId> {
        let method = methods.iter().find(|m| m.name == name)?;
        self.template_of_func(method.id)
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

    fn add_template(&mut self, mut view: TemplateView<'h>) -> TemplateId {
        if let Some((hidden, formals)) = view.params.split_last()
            && hidden.arguments_object.is_some()
            && !formals
                .iter()
                .filter_map(|p| p.default.as_ref())
                .any(|e| reads_arguments_value(e, hidden.id))
            && !view
                .body
                .iter()
                .any(|stmt| stmt_any_expr(stmt, &mut |e| reads_arguments_value(e, hidden.id)))
        {
            view.argc = Some(hidden.id);
        }
        self.literal_params.push(BitSet::default());
        self.layouts.push(TemplateLayout {
            exits: FALLTHROUGH,
            ..TemplateLayout::default()
        });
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
        let result = scan.types.intern_hir(scan.ctx, &func.return_type, true);
        self.max_func_id = self.max_func_id.max(func.id);
        let tid = self.add_template(TemplateView::from_function(
            kind,
            func,
            explicit_return,
            result,
        ));
        self.set_func_template(func.id, tid);
        self.scan_params(scan, &func.params, tid);
        self.layouts[tid].exits = self.scan_stmts(scan, self.view(tid).body, tid);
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

    fn scan_params(&mut self, scan: &mut ScanCtx<'h, '_>, params: &'h [Param], owner: TemplateId) {
        self.register_type_params(
            scan.ctx,
            GenericOwner::Function(owner),
            self.view(owner).type_params,
        );
        for param in params {
            let mut flags = hir_compat::declaration_flags(scan.declarations, param.id);
            let annotation = scan.types.intern_hir(scan.ctx, &param.ty, true);
            let declared = if flags.contains(LocalFlags::PARAM_ANNOTATED) {
                annotation
            } else {
                scan.types.intern_hir(scan.ctx, &param.ty, false)
            };
            flags.insert(LocalFlags::PARAM);
            let local = self.ensure_local(param.id, owner, declared, flags);
            self.locals.rows[local].annotation = annotation;
        }
        for param in params {
            scan.defined_locals.insert(param.id as usize);
            if let Some(default) = &param.default {
                self.scan_expr(scan, default, owner);
            }
        }
    }

    /// Whether the body of `template` can complete in one of the `mask` ways.
    pub(super) fn has_exit(&self, template: TemplateId, mask: u8) -> bool {
        self.layouts[template].exits & mask != 0
    }

    /// Whether each arm of the `if` statement testing `condition` falls through.
    pub(super) fn arms_fall_through(
        &self,
        condition: &Expr,
    ) -> perry_wit_diagnostics::Result<[bool; 2]> {
        self.expressions
            .index(condition)
            .and_then(|site| self.arms.get(site))
            .copied()
            .ok_or_else(|| perry_wit_diagnostics::internal!("unindexed if statement"))
    }

    fn record_region(&mut self, template: TemplateId, start: ExprIdx) -> RegionId {
        let sites = start..self.expressions.end();
        self.regions.rows.push(SourceRegion { template, sites })
    }

    fn scan_stmts(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        stmts: &'h [Stmt],
        owner: TemplateId,
    ) -> u8 {
        use crate::completion::*;
        let start = self.expressions.end();
        let module_root = owner == TemplateId::INIT && std::ptr::eq(stmts, self.view(owner).body);
        let mut exits = FALLTHROUGH;
        for stmt in stmts {
            let next = match stmt {
                Stmt::Let {
                    id,
                    ty,
                    init,
                    mutable,
                    name,
                    ..
                } => {
                    let mut flags = hir_compat::declaration_flags(scan.declarations, *id);
                    if module_root {
                        flags.insert(LocalFlags::MODULE);
                    }
                    let declared = scan.types.intern_hir(scan.ctx, ty, flags.is_explicit());
                    let local = self.ensure_local(*id, owner, declared, flags);
                    self.locals.bind(local, name, init.as_ref());
                    self.locals.rows[local].annotation = if flags.is_explicit() {
                        declared
                    } else {
                        scan.types.intern_hir(scan.ctx, ty, true)
                    };
                    if !flags.contains(LocalFlags::FOR_OF) {
                        scan.bindings.push((owner, SourceLocal { local, name }));
                    }
                    if let Some(init) = init {
                        if matches!(init, Expr::Null | Expr::Undefined) {
                            self.locals.rows[local]
                                .flags
                                .insert(LocalFlags::NULLISH_INIT);
                        }
                        if !mutable {
                            scan.strings.bind(local, init);
                        }
                        self.scan_expr(scan, init, owner);
                    }
                    scan.defined_locals.insert(*id as usize);
                    FALLTHROUGH
                }
                Stmt::Return(Some(val), _) => {
                    if matches!(val, Expr::Array(items, _) if items.is_empty()) {
                        self.returns_empty_list.insert(owner.index());
                    }
                    self.scan_expr(scan, val, owner);
                    if matches!(val, Expr::Undefined) {
                        RETURN | EMPTY_RETURN
                    } else {
                        RETURN
                    }
                }
                Stmt::Return(None, _) => RETURN | EMPTY_RETURN,
                Stmt::Break => BREAK,
                Stmt::Continue => CONTINUE,
                Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => LABELLED,
                Stmt::Throw(value) => {
                    self.scan_expr(scan, value, owner);
                    RETURN
                }
                _ if let Some(branch) = self.locals.dense_statements(stmt) => {
                    self.scan_stmts(scan, branch, owner)
                }
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    self.expressions.control(condition);
                    let test = self.scan_test(scan, condition, owner);
                    let then_exits = self.scan_stmts(scan, then_branch, owner);
                    let else_exits = else_branch
                        .as_ref()
                        .map_or(FALLTHROUGH, |b| self.scan_stmts(scan, b, owner));
                    let arms = [then_exits, else_exits].map(|exits| exits & FALLTHROUGH != 0);
                    self.arms.set(test, arms);
                    then_exits | else_exits
                }
                Stmt::While { condition, body } | Stmt::DoWhile { condition, body } => {
                    self.scan_test(scan, condition, owner);
                    loop_exits(
                        self.scan_stmts(scan, body, owner),
                        matches!(condition, Expr::Bool(true)),
                    )
                }
                Stmt::For {
                    init,
                    condition,
                    update,
                    body,
                } => {
                    if let Some(i) = init {
                        self.scan_stmts(scan, std::slice::from_ref(i), owner);
                    }
                    if let Some(c) = condition {
                        self.scan_test(scan, c, owner);
                    }
                    if let Some(u) = update {
                        self.scan_test(scan, u, owner);
                    }
                    let infinite = self.locals.for_of(init.as_deref()).is_none()
                        && condition
                            .as_ref()
                            .is_none_or(|c| matches!(c, Expr::Bool(true)));
                    loop_exits(self.scan_stmts(scan, body, owner), infinite)
                }
                Stmt::Try {
                    body,
                    catch,
                    finally,
                    byte_offset,
                    ..
                } => {
                    let mut exits = self.scan_stmts(scan, body, owner);
                    if let Some(catch) = catch {
                        if let Some((id, _)) = &catch.param {
                            let err_ty = scan.types.named(scan.ctx, "Error");
                            self.ensure_local(
                                *id,
                                owner,
                                err_ty,
                                hir_compat::declaration_flags(scan.declarations, *id),
                            );
                        }
                        let caught = self.scan_stmts(scan, &catch.body, owner);
                        // Perry's using finalizer rethrows the completion saved by this catch.
                        if finally.is_none() || !scan.declarations.using_sites.contains(byte_offset)
                        {
                            exits |= caught;
                        }
                    }
                    let cleanup = finally
                        .as_ref()
                        .map_or(FALLTHROUGH, |f| self.scan_stmts(scan, f, owner));
                    sequence(cleanup, exits)
                }
                Stmt::Switch {
                    discriminant,
                    cases,
                    ..
                } => {
                    self.test_parameter(owner, discriminant);
                    self.scan_expr(scan, discriminant, owner);
                    let mut branches = FALLTHROUGH;
                    let mut has_default = false;
                    for case in cases {
                        has_default |= case.test.is_none();
                        if let Some(t) = &case.test {
                            self.expressions.control(t);
                            self.scan_expr(scan, t, owner);
                        }
                        branches =
                            (branches & !FALLTHROUGH) | self.scan_stmts(scan, &case.body, owner);
                    }
                    if !has_default || branches & BREAK != 0 {
                        branches |= FALLTHROUGH;
                    }
                    branches & !BREAK
                }
                Stmt::Labeled { body, .. } => {
                    FALLTHROUGH
                        | (self.scan_stmts(scan, std::slice::from_ref(body), owner) & EMPTY_RETURN)
                }
                Stmt::ReleaseBoxes(ids) => {
                    self.external_uses.extend(ids.iter().map(|&id| (owner, id)));
                    FALLTHROUGH
                }
                other => {
                    stmt_any_expr(other, &mut |e| {
                        self.scan_expr(scan, e, owner);
                        false
                    });
                    FALLTHROUGH
                }
            };
            exits = sequence(exits, next);
        }
        if !stmts.is_empty() {
            self.locals.index_elements(stmts, |index, position| {
                let site = self.expressions.register(index);
                self.expressions.tuple_positions.set(site, position);
            });
            if let Some(anchor) = Regions::anchor(&self.locals, &self.expressions, stmts) {
                let region = self.record_region(owner, start);
                self.regions.bodies.set(anchor, region);
            }
        }
        exits
    }

    fn scan_test(
        &mut self,
        scan: &mut ScanCtx<'h, '_>,
        expr: &'h Expr,
        owner: TemplateId,
    ) -> ExprIdx {
        let start = self.expressions.end();
        self.scan_expr(scan, expr, owner);
        let region = self.record_region(owner, start);
        let site = self.expressions.register(expr);
        self.regions.tests.set(site, region);
        site
    }

    fn scan_expr(&mut self, scan: &mut ScanCtx<'h, '_>, expr: &'h Expr, owner: TemplateId) {
        self.freezes_objects |=
            matches!(expr, Expr::ObjectFreeze(_)) || hir_compat::global_receiver(expr);
        if owner != TemplateId::INIT
            && let Expr::LocalGet(id)
            | Expr::LocalSet(id, _)
            | Expr::Update { id, .. }
            | Expr::ArrayPush { array_id: id, .. }
            | Expr::ArrayPushSpread { array_id: id, .. }
            | Expr::ArrayUnshift { array_id: id, .. }
            | Expr::ArraySplice { array_id: id, .. }
            | Expr::ArrayCopyWithin { array_id: id, .. }
            | Expr::ArrayPop(id)
            | Expr::ArrayShift(id)
            | Expr::SetAdd { set_id: id, .. } = expr
            && self
                .local_idx(*id)
                .is_none_or(|i| self.locals.rows[i].owner != owner)
        {
            self.external_uses.push((owner, *id));
        }
        let site = self.expressions.register(expr);
        let name = match expr {
            Expr::ExternFuncRef { name, .. }
            | Expr::StaticFieldSet {
                class_name: name, ..
            }
            | Expr::StaticFieldGet {
                class_name: name, ..
            }
            | Expr::RegisterClassCaptures {
                class_name: name, ..
            }
            | Expr::New {
                class_name: name, ..
            } => Some(name.as_str()),
            expr if let Some((name, _)) = hir_compat::class_op(expr) => Some(name),
            _ => crate::source::SourceCall::of(expr).and_then(|call| match call.callee {
                crate::source::Callee::Static { class, .. } => Some(class),
                _ => None,
            }),
        };
        if let Some(name) = name {
            let id = crate::shapes::TypeName::new(scan.ctx, name.into());
            self.expressions.symbols.set(site, id);
        }
        match expr {
            Expr::New { class_name, .. }
                if let Some(&fields) = scan.literals.get(class_name.as_str()) =>
            {
                self.expressions.literals.set(site, fields)
            }
            Expr::PropertyGet {
                object,
                property,
                byte_offset,
                ..
            } if let Expr::ExternFuncRef { name, .. } = object.as_ref()
                && scan.locations.is_javascript(*byte_offset)
                && let Some(resource) = scan.decls.resource(
                    scan.ctx,
                    crate::shapes::TypeName::new(scan.ctx, name.into()),
                )
                && scan.decls.world.absent_static(resource, property) =>
            {
                self.expressions
                    .declare(site, SiteResolution::Literal(&Expr::Undefined));
            }
            Expr::JsonParseTyped { ty, .. } => self
                .expressions
                .annotations
                .set(site, scan.types.intern_hir(scan.ctx, ty, true)),
            _ if let Some(constructor) = self.expressions.collection(expr)
                && !constructor.types.is_empty() =>
            {
                let args: Vec<_> = constructor
                    .types
                    .iter()
                    .map(|ty| scan.types.intern_hir(scan.ctx, ty, true))
                    .collect();
                let base = crate::shapes::TypeName::new(scan.ctx, constructor.kind.name().into());
                self.expressions.declare(
                    site,
                    SiteResolution::CollectionNew(scan.types.generic(base, &args)),
                );
            }
            Expr::NativeMethodCall { .. } => self.locals.index_iterator_value(expr),
            _ => {}
        }
        if let Some(method) = crate::methods::StaticMethod::select(expr, scan.types) {
            self.expressions
                .declare(site, SiteResolution::Static(method));
        }
        if let Expr::RegExp { pattern, flags } = expr {
            let literal = perry_mir::RegexLiteral::intern(scan.ctx, pattern.clone(), flags.clone());
            self.expressions
                .declare(site, SiteResolution::Regex(Some(literal)));
        } else if let Some(args) = self.expressions.regexp(expr) {
            scan.regex_constructors.push((site, args));
        }
        match expr {
            Expr::Call { .. }
            | Expr::CallSpread { .. }
            | Expr::StaticMethodCall { .. }
            | Expr::FuncRef(_)
            | Expr::Closure { .. }
            | Expr::LocalSet(..)
            | Expr::Update { .. } => {
                self.events.push(((owner, site), expr));
            }
            Expr::New { class_name, .. } if class_name == "Promise" => {
                scan.promise_sites.push((owner, site));
            }
            _ => {}
        }
        match expr {
            Expr::Logical { left, right, .. } => {
                self.scan_test(scan, left, owner);
                self.scan_expr(scan, right, owner);
                return;
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                self.scan_test(scan, condition, owner);
                self.scan_expr(scan, then_expr, owner);
                self.scan_expr(scan, else_expr, owner);
                return;
            }
            Expr::This => self.views[owner].uses_this = true,
            Expr::LocalGet(id) => self.record_local_use(*id, owner, false),
            Expr::LocalSet(id, _) => {
                self.record_local_use(*id, owner, true);
            }
            Expr::Update { id, .. } => {
                self.record_local_use(*id, owner, true);
            }
            Expr::ScopedTemp { id, .. } => {
                self.ensure_local(
                    *id,
                    owner,
                    Ty::OPEN,
                    hir_compat::declaration_flags(scan.declarations, *id),
                );
            }
            Expr::Closure {
                func_id,
                type_params,
                params,
                return_type,
                body,
                captures,
                mutable_captures,
                is_async,
                is_generator,
                is_arrow,
                captures_this,
                captures_new_target,
                ..
            } => {
                self.max_func_id = self.max_func_id.max(*func_id);
                let exp_ret = !matches!(
                    return_type,
                    perry_hir::types::Type::Any | perry_hir::types::Type::Unknown
                );
                let body = crate::source::authored_body(params, body);
                let tid = self.add_template(TemplateView {
                    name: scan
                        .declarations
                        .closure_name(*func_id)
                        .unwrap_or("")
                        .into(),
                    func_id: *func_id,
                    params: params.as_slice(),
                    result: scan.types.intern_hir(scan.ctx, return_type, true),
                    body,
                    captures: captures.as_slice(),
                    type_params,
                    is_async: *is_async,
                    is_generator: *is_generator,
                    constructible: !is_arrow && !is_async && !is_generator,

                    captures_this: *captures_this,
                    captures_new_target: *captures_new_target,
                    explicit_return: exp_ret,
                    ..TemplateView::synthetic(TemplateKind::Closure(site), "")
                });
                self.layouts[tid].closure_owner = Some(owner);
                self.set_func_template(*func_id, tid);
                for &cap in captures {
                    let forward = !scan.defined_locals.contains(cap as usize);
                    scan.pending_captures.push((cap, false, forward));
                }
                for &cap in mutable_captures {
                    let forward = !scan.defined_locals.contains(cap as usize);
                    scan.pending_captures.push((cap, true, forward));
                }
                self.scan_params(scan, params, tid);
                self.layouts[tid].exits = self.scan_stmts(scan, body, tid);
                let lexical_this = *captures_this || (*is_arrow && self.views[tid].uses_this);
                self.views[tid].captures_this = lexical_this;
                self.views[owner].uses_this |= lexical_this;
                return;
            }
            _ => {}
        }
        if let Expr::IndexGet { object, index, .. } = expr
            && self.expressions.is_dispose_key(index)
        {
            self.scan_expr(scan, object, owner);
        } else {
            walk_expr_children(expr, &mut |child| self.scan_expr(scan, child, owner));
        }
        if let Expr::LinkGeneratorPrototype {
            obj,
            fixed_state: true,
            ..
        } = expr
            && let Expr::Closure {
                func_id, captures, ..
            } = obj.as_ref()
            && let Some(tid) = self.template_of_func(*func_id)
            && let Some(controls) = captures.get(..5).and_then(|c| c.try_into().ok())
        {
            self.views[tid].generator_controls = Some(controls);
            scan.pending_captures
                .extend(controls.map(|id| (id, true, false)));
        }
        match expr {
            Expr::StaticFieldGet {
                class_name,
                field_name,
            }
            | Expr::StaticFieldSet {
                class_name,
                field_name,
                ..
            } => {
                scan.static_uses.push((site, class_name, field_name));
            }
            _ => {
                let member = match expr {
                    Expr::PropertyUpdate {
                        object, property, ..
                    } => Some((object.as_ref(), property.as_str())),
                    _ => hir_compat::member(expr)
                        .or_else(|| hir_compat::member_assignment(expr).map(|(o, k, _)| (o, k)))
                        .and_then(|(o, k)| Some((o, k.name()?))),
                };
                if let Some((object @ Expr::ClassRef(class), field)) = member {
                    scan.static_uses
                        .push((self.expressions.register(object), class, field));
                }
            }
        }
        if let Some(binding) = crate::wit::BoundMember::at(scan.ctx, expr, scan.decls, |key| {
            self.expressions.is_dispose_key(key)
        }) {
            match binding {
                crate::wit::BoundMember::Static(id) => self
                    .expressions
                    .declare(site, SiteResolution::ResourceCall(id)),
                crate::wit::BoundMember::Receiver(object, group) => {
                    let id = self.expressions.register(object);
                    self.expressions.receivers.set(id, group);
                }
            }
        }
    }

    fn record_local_use(&mut self, id: LocalId, user_template: TemplateId, is_write: bool) {
        if let Some(lidx) = self.local_idx(id) {
            let user_is_closure =
                is_write && matches!(self.view(user_template).kind, TemplateKind::Closure(_));
            let local = &mut self.locals.rows[lidx];
            if is_write {
                local.flags.insert(LocalFlags::REASSIGNED);
            }
            if local.owner != user_template {
                local.flags.insert(LocalFlags::CAPTURED);
                if user_is_closure {
                    local.flags.insert(LocalFlags::WRITTEN_FROM_CLOSURE);
                }
            }
        }
    }
}

struct ScanCtx<'h, 'a> {
    locations: &'a hir_compat::Locations<'a>,
    static_uses: Vec<(ExprIdx, &'h str, &'h str)>,
    /// Fields of object-literal classes by name, the only identity `new` has for them. These
    /// classes have no [`ClassId`]; each `new` site records its fields by site.
    literals: HashMap<&'h str, &'h [perry_hir::ir::ClassField]>,
    decls: &'a crate::shapes::Declarations<'h>,
    strings: crate::source::ConstantStrings<'h>,
    regex_constructors: Vec<(ExprIdx, crate::source::RegExpArguments<'h>)>,
    ctx: &'a Context,
    declarations: &'h crate::source::ModuleDeclarations,
    types: &'a mut TypeTable,
    promise_sites: Vec<(TemplateId, ExprIdx)>,
    bindings: Vec<(TemplateId, SourceLocal<'h>)>,
    defined_locals: BitSet,
    pending_captures: Vec<(LocalId, bool, bool)>,
}
