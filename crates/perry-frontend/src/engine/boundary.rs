//! Single-pass boundary indexing over Perry HIR.
use super::BitSet;
use super::plans::{ExprIdx, Expressions, SiteRows};
use super::solve::SiteResolution;
pub(crate) use super::types::LocalFlags;
use super::types::{
    BindingSpan, CaptureSpan, ClassId, Idx, IdxVec, LocId, LocalIdx, LocalInfo, LocalStorage, Pool,
    RegionId, TemplateId, Ty, TypeTable,
};
use crate::hir_compat;
use crate::source::{CallerKind, MemberKind};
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
    /// A method of the catalog, lowered from the receiver and arguments as a static call is.
    Method(crate::methods::Method),
    Call,
    Apply,
    Array,
    MapArray,
    Resume(u8),
    IteratorSelf,
    ArrayIterator(u32),
    BytesIterator(u32),
    StringIterator,
    CollectionIterator,
    IterNext(u32),
    Freeze,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Inputs {
    First,
    DefaultString,
    ErrorOptions,
    /// A byte view receiver and the first argument.
    BytesFirst,
    ReceiverPacked,
    ReceiverFirst,
    ReceiverOnly,
    /// The receiver and `undefined`: a method that takes no argument calling one that does.
    ReceiverUndefined,
    OwnProperty,
    Three,
}

/// The key of a function that a dynamic read can name: a built-in row's, or a static method's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BuiltinKey<'k> {
    Name(&'k str),
    Getter(&'k str),
    Symbol(&'k str),
    SymbolGetter(&'k str),
}

impl<'k> BuiltinKey<'k> {
    pub(crate) fn name(self) -> &'k str {
        match self {
            Self::Name(s) | Self::Getter(s) | Self::Symbol(s) | Self::SymbolGetter(s) => s,
        }
    }

    /// Whether a string property key `name` selects this key.
    pub(crate) fn named(self, name: &str) -> bool {
        matches!(self, Self::Name(s) | Self::Getter(s) if s == name)
    }

    pub(crate) fn is_symbol(self) -> bool {
        matches!(self, Self::Symbol(_) | Self::SymbolGetter(_))
    }

    pub(crate) fn is_getter(self) -> bool {
        matches!(self, Self::Getter(_) | Self::SymbolGetter(_))
    }

    pub(crate) fn symbol_named(self, name: &str) -> bool {
        matches!(self, Self::Symbol(s) | Self::SymbolGetter(s) if s == name)
    }

    /// The ECMAScript `Function.prototype.name` of this built-in key.
    pub(crate) fn js_name(self) -> std::borrow::Cow<'k, str> {
        match self {
            Self::Name(s) => s.into(),
            Self::Getter(s) => format!("get {s}").into(),
            Self::Symbol(s) => format!("[Symbol.{s}]").into(),
            Self::SymbolGetter(s) => format!("get [Symbol.{s}]").into(),
        }
    }
}

/// The object that holds a built-in function: the global object, a constructor or a prototype.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Home {
    Global,
    NumberConstructor,
    ArrayConstructor,
    ObjectConstructor,
    ObjectPrototype,
    ArrayPrototype,
    StringPrototype,
    FunctionPrototype,
    GeneratorPrototype,
    IteratorPrototype,
    ArrayIteratorPrototype,
    StringIteratorPrototype,
    CollectionIteratorPrototype,
    MapPrototype,
    SetPrototype,
    DatePrototype,
    TypedArrayPrototype,
    ArrayBufferPrototype,
}

impl Home {
    /// The home's path from the global object, where the runtime installs its functions.
    pub(crate) fn path(self) -> &'static str {
        match self {
            Self::Global => "",
            Self::NumberConstructor => "Number",
            Self::ArrayConstructor => "Array",
            Self::ObjectConstructor => "Object",
            Self::ObjectPrototype => "Object.prototype",
            Self::ArrayPrototype => "Array.prototype",
            Self::StringPrototype => "String.prototype",
            Self::FunctionPrototype => "Function.prototype",
            Self::GeneratorPrototype => "Generator.prototype",
            Self::IteratorPrototype => "%Iterator%.prototype",
            Self::ArrayIteratorPrototype => "%ArrayIterator%.prototype",
            Self::StringIteratorPrototype => "%StringIterator%.prototype",
            Self::CollectionIteratorPrototype => "%CollectionIterator%.prototype",
            Self::MapPrototype => "Map.prototype",
            Self::SetPrototype => "Set.prototype",
            Self::DatePrototype => "Date.prototype",
            Self::TypedArrayPrototype => "%TypedArray%.prototype",
            Self::ArrayBufferPrototype => "ArrayBuffer.prototype",
        }
    }
}

/// A set of [Home]s.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Homes(u32);

impl Homes {
    pub(crate) const ALL: Self = Self(u32::MAX);

    pub(crate) fn of(homes: &[Home]) -> Self {
        Self(homes.iter().fold(0, |bits, &home| bits | 1 << home as u32))
    }

    pub(crate) fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub(crate) fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    /// The homes that an instance of the built-in class `name` reaches.
    pub(crate) fn instance(name: &str) -> Self {
        Self::of(match name {
            "Date" => &[Home::DatePrototype],
            "Map" => &[Home::MapPrototype],
            "Set" => &[Home::SetPrototype],
            // A byte view's `buffer` is an `ArrayBuffer`.
            "Uint8Array" | "%TypedArray%" => {
                &[Home::TypedArrayPrototype, Home::ArrayBufferPrototype]
            }
            "ArrayBuffer" => &[Home::ArrayBufferPrototype],
            _ => &[],
        })
    }

    /// The homes that the global binding `name` reaches: its instances', and as a function
    /// `Function.prototype` and a constructor's own functions. The global object reaches every
    /// home.
    pub(crate) fn binding(name: &str) -> Self {
        let own: &[Home] = match name {
            "globalThis" => return Self::ALL,
            "Number" => &[Home::NumberConstructor],
            "Object" => &[Home::ObjectConstructor],
            "Array" => &[Home::ArrayConstructor],
            _ => &[],
        };
        let mut homes = Self::instance(name);
        homes.insert(Self::of(own));
        homes.insert(Self::of(&[Home::FunctionPrototype]));
        homes
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Builtin {
    pub(crate) home: Home,
    /// Other prototypes that hold the same function object.
    pub(crate) also: &'static [Home],
    pub(crate) key: BuiltinKey<'static>,
    /// Additional property keys (e.g. `Symbol.iterator` aliasing `values`) bound to the same function object.
    pub(crate) alias: &'static [BuiltinKey<'static>],
    pub(crate) length: usize,
    pub(crate) constructible: bool,
    pub(crate) action: BoxedBuiltin,
}

impl Builtin {
    /// The objects that hold this function.
    pub(crate) fn homes(&self) -> Homes {
        let mut homes = Homes::of(self.also);
        homes.insert(Homes::of(&[self.home]));
        homes
    }

    /// Whether `read` matches this built-in's primary key or alias.
    pub(crate) fn matches(&self, read: &impl Fn(BuiltinKey) -> bool) -> bool {
        read(self.key) || self.alias.iter().copied().any(read)
    }
}

pub(crate) const TYPED_ARRAY_CHAIN: [&str; 2] = ["Uint8Array", "%TypedArray%"];
use crate::methods::Method as M;
use BoxedBuiltin::{Intrinsic as Op, Method};
use BuiltinKey::{Getter, Name, Symbol, SymbolGetter};
use Home::*;
use Inputs::*;
use Intrinsic::*;
macro_rules! builtins {
    ($( $home:expr, $key:expr, $length:literal, $constructible:literal, $action:expr $(, also $also:expr)? $(, alias $alias:expr)?; )*) => {
        &[$(Builtin {home: $home, also: &[$($also)?], key: $key, alias: &[$($alias)?], length: $length, constructible: $constructible, action: $action}),*]
    };
}
const BUILTINS: &[Builtin] = builtins! {
    Global, Name("Number"), 1, false, Op(JsonNumberCall, DefaultString);
    Global, Name("String"), 1, false, Op(JsonString, DefaultString);
    Global, Name("Error"), 1, true, Op(JsonNewError, ErrorOptions);
    Global, Name("Object"), 1, true, Op(JsonToObject, First);
    Global, Name(TYPED_ARRAY_CHAIN[0]), 3, true, Op(JsonBytesNew, Three);
    NumberConstructor, Name("isFinite"), 1, false, Op(JsonIsFinite, First);
    TypedArrayPrototype, Getter("buffer"), 0, false, Method(M::BytesBuffer);
    TypedArrayPrototype, Getter("byteOffset"), 0, false, Method(M::BytesOffset);
    TypedArrayPrototype, Getter("byteLength"), 0, false, Method(M::BytesLength);
    TypedArrayPrototype, Getter("length"), 0, false, Method(M::BytesLength);
    TypedArrayPrototype, Name("slice"), 2, false, Method(M::BytesSlice);
    TypedArrayPrototype, Name("fill"), 1, false, Method(M::BytesFill);
    TypedArrayPrototype, Name("subarray"), 2, false, Op(JsonBytesSubarray, ReceiverPacked);
    TypedArrayPrototype, Name("set"), 1, false, Op(JsonBytesSet, ReceiverPacked);
    TypedArrayPrototype, Name("join"), 1, false, Op(JsonArrayJoin, BytesFirst);
    TypedArrayPrototype, Name("values"), 0, false, BoxedBuiltin::BytesIterator(0), alias Symbol("iterator");
    TypedArrayPrototype, Name("keys"), 0, false, BoxedBuiltin::BytesIterator(1);
    TypedArrayPrototype, Name("entries"), 0, false, BoxedBuiltin::BytesIterator(2);
    TypedArrayPrototype, SymbolGetter("toStringTag"), 0, false, Op(JsonBytesToStringTag, ReceiverOnly);
    ArrayBufferPrototype, Getter("byteLength"), 0, false, Method(M::BufferLength);
    DatePrototype, Name("toJSON"), 1, false, Method(M::DateToJSON);
    DatePrototype, Name("valueOf"), 0, false, Method(M::DateGetTime);
    DatePrototype, Name("getTime"), 0, false, Method(M::DateGetTime);
    DatePrototype, Name("toISOString"), 0, false, Method(M::DateToISOString);
    DatePrototype, Name("getUTCFullYear"), 0, false, Method(M::DateGetFullYear);
    DatePrototype, Name("getFullYear"), 0, false, Method(M::DateGetFullYear);
    DatePrototype, Name("getUTCMonth"), 0, false, Method(M::DateGetMonth);
    DatePrototype, Name("getMonth"), 0, false, Method(M::DateGetMonth);
    DatePrototype, Name("getUTCDate"), 0, false, Method(M::DateGetDate);
    DatePrototype, Name("getDate"), 0, false, Method(M::DateGetDate);
    DatePrototype, Name("getUTCDay"), 0, false, Method(M::DateGetDay);
    DatePrototype, Name("getDay"), 0, false, Method(M::DateGetDay);
    DatePrototype, Name("getUTCHours"), 0, false, Method(M::DateGetHours);
    DatePrototype, Name("getHours"), 0, false, Method(M::DateGetHours);
    DatePrototype, Name("getUTCMinutes"), 0, false, Method(M::DateGetMinutes);
    DatePrototype, Name("getMinutes"), 0, false, Method(M::DateGetMinutes);
    DatePrototype, Name("getUTCSeconds"), 0, false, Method(M::DateGetSeconds);
    DatePrototype, Name("getSeconds"), 0, false, Method(M::DateGetSeconds);
    DatePrototype, Name("getUTCMilliseconds"), 0, false, Method(M::DateGetMilliseconds);
    DatePrototype, Name("getMilliseconds"), 0, false, Method(M::DateGetMilliseconds);
    DatePrototype, Name("getTimezoneOffset"), 0, false, Method(M::DateGetTimezoneOffset);
    Global, Name("Array"), 1, true, BoxedBuiltin::Array;
    ArrayConstructor, Name("isArray"), 1, false, Op(JsonIsArray, First);
    ObjectConstructor, Name("freeze"), 1, false, BoxedBuiltin::Freeze;
    ArrayPrototype, Name("map"), 1, false, BoxedBuiltin::MapArray;
    ArrayPrototype, Name("push"), 1, false, Op(JsonArrayPush, ReceiverPacked);
    ArrayPrototype, Name("join"), 1, false, Op(JsonArrayJoin, ReceiverFirst);
    ArrayPrototype, Name("toString"), 0, false, Op(JsonArrayJoin, ReceiverUndefined), also TypedArrayPrototype;
    ArrayPrototype, Name("values"), 0, false, BoxedBuiltin::ArrayIterator(0), alias Symbol("iterator");
    ArrayPrototype, Name("keys"), 0, false, BoxedBuiltin::ArrayIterator(1);
    ArrayPrototype, Name("entries"), 0, false, BoxedBuiltin::ArrayIterator(2);
    StringPrototype, Name("charAt"), 1, false, Method(M::StringCharAt);
    StringPrototype, Name("charCodeAt"), 1, false, Method(M::StringCharCodeAt);
    StringPrototype, Name("codePointAt"), 1, false, Method(M::StringCodePointAt);
    StringPrototype, Name("at"), 1, false, Method(M::StringAt);
    StringPrototype, Name("padStart"), 1, false, Method(M::StringPadStart);
    StringPrototype, Name("padEnd"), 1, false, Method(M::StringPadEnd);
    StringPrototype, Name("slice"), 2, false, Method(M::StringSlice);
    StringPrototype, Name("substring"), 2, false, Method(M::StringSubstring);
    StringPrototype, Name("indexOf"), 1, false, Method(M::StringIndexOf);
    StringPrototype, Name("lastIndexOf"), 1, false, Method(M::StringLastIndexOf);
    StringPrototype, Name("includes"), 1, false, Method(M::StringIncludes);
    StringPrototype, Name("startsWith"), 1, false, Method(M::StringStartsWith);
    StringPrototype, Name("endsWith"), 1, false, Method(M::StringEndsWith);
    StringPrototype, Name("trim"), 0, false, Method(M::StringTrim);
    StringPrototype, Name("trimStart"), 0, false, Method(M::StringTrimStart);
    StringPrototype, Name("trimEnd"), 0, false, Method(M::StringTrimEnd);
    StringPrototype, Name("toLowerCase"), 0, false, Method(M::StringToLowerCase);
    StringPrototype, Name("toLocaleLowerCase"), 0, false, Method(M::StringToLowerCase);
    StringPrototype, Name("toUpperCase"), 0, false, Method(M::StringToUpperCase);
    StringPrototype, Name("toLocaleUpperCase"), 0, false, Method(M::StringToUpperCase);
    StringPrototype, Name("repeat"), 1, false, Method(M::StringRepeat);
    StringPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::StringIterator;
    MapPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::CollectionIterator;
    SetPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::CollectionIterator;
    IteratorPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::IteratorSelf;
    ArrayIteratorPrototype, Name("next"), 0, false, BoxedBuiltin::IterNext(0);
    StringIteratorPrototype, Name("next"), 0, false, BoxedBuiltin::IterNext(1);
    CollectionIteratorPrototype, Name("next"), 0, false, BoxedBuiltin::IterNext(2);
    GeneratorPrototype, Name("next"), 1, false, BoxedBuiltin::Resume(0);
    GeneratorPrototype, Name("return"), 1, false, BoxedBuiltin::Resume(1);
    GeneratorPrototype, Name("throw"), 1, false, BoxedBuiltin::Resume(2);
    FunctionPrototype, Name("call"), 1, false, BoxedBuiltin::Call;
    FunctionPrototype, Name("apply"), 2, false, BoxedBuiltin::Apply;
    ObjectPrototype, Name("toString"), 0, false, Op(JsonObjectToString, ReceiverOnly);
    ObjectPrototype, Name("hasOwnProperty"), 1, false, Op(JsonHasProperty, OwnProperty);
    ObjectPrototype, Name("propertyIsEnumerable"), 1, false, Op(JsonEnumerableProperty, ReceiverFirst);
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PromiseSite {
    pub(crate) index: ExprIdx,
    pub(crate) offset: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TemplateKind {
    ModuleInit,
    Builtin(&'static Builtin),
    Function,
    FieldInitializers(ClassId),
    ClassConstructor(ClassId),
    ClassMember(ClassId, MemberKind),
    ClassStaticMethod(ClassId),
    Closure(ExprIdx),
    PromiseResolve(PromiseSite),
    PromiseReject(PromiseSite),
}

impl TemplateKind {
    pub(super) fn is_class_member(self) -> bool {
        matches!(self, Self::ClassMember(..) | Self::ClassStaticMethod(_))
    }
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
        match self.kind {
            ClassConstructor(id) | ClassMember(id, _) | ClassStaticMethod(id)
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
            freezes_objects: matches!(kind, TemplateKind::Builtin(b) if b.action == BoxedBuiltin::Freeze),
            uses_class_environment: false,
            name: name.into(),
            js_name: match kind {
                TemplateKind::Builtin(b) => b.key.js_name(),
                _ => "".into(),
            },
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
            js_name: "".into(),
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
    pub(super) hierarchy: bool,
    pub(super) fields: Vec<(&'h perry_hir::ir::ClassField, Ty)>,
    pub(super) members: Vec<(&'h str, MemberKind, TemplateId)>,
    /// Static methods and the locations of static fields. Once the class is a value, its
    /// constructor object holds both.
    pub(super) statics: Vec<(&'h str, TemplateId)>,
    pub(super) static_fields: Vec<LocId>,
}

impl<'h> ClassInfo<'h> {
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

/// Source regions whose writes end narrowing guards. Statement slices refer to the indexed HIR.
#[derive(Default)]
pub(crate) struct Regions {
    bodies: Vec<((*const Stmt, usize), RegionId)>,
    tests: SiteRows<RegionId>,
}

impl Regions {
    pub(crate) fn of<'t>(
        &self,
        expressions: &Expressions<'_>,
        body: &[Stmt],
        tests: impl IntoIterator<Item = &'t Expr>,
        found: &mut impl FnMut(RegionId),
    ) {
        if !body.is_empty() {
            let key = (body.as_ptr(), body.len());
            let Some(&region) = super::plans::lookup(&self.bodies, key) else {
                panic!("every statement body is indexed");
            };
            found(region);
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

#[derive(Default)]
pub(crate) struct ModuleIndex<'h> {
    pub(super) regions: Regions,
    pub(super) source_regions: IdxVec<RegionId, SourceRegion>,
    pub(super) type_slots: HashMap<(GenericOwner, crate::shapes::TypeName), usize>,
    external_uses: Vec<(TemplateId, LocalId)>,
    pub(super) expressions: super::plans::Expressions<'h>,
    pub(crate) views: IdxVec<TemplateId, TemplateView<'h>>,
    pub(super) functions: Vec<Option<TemplateId>>,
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
mod scan;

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
            matches!(self.views[id].kind, TemplateKind::Builtin(b) if b.home == Home::Global)
                && self.views[id].name == property.as_str()
        })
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
    pub(super) fn prototype_member(
        &self,
        class: ClassId,
        name: &str,
        kind: MemberKind,
    ) -> Option<TemplateId> {
        self.class(class)
            .members
            .iter()
            .find_map(|&(key, member, template)| {
                (key == name && member == kind).then_some(template)
            })
    }
    pub(super) fn static_method(&self, class: ClassId, name: &str) -> Option<TemplateId> {
        self.ancestry(class).find_map(|id| {
            self.class(id)
                .statics
                .iter()
                .find_map(|&(key, template)| (key == name).then_some(template))
        })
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

    /// Add a template. Scanning its body clears `argc` when it uses the `arguments` value.
    fn add_template(&mut self, mut view: TemplateView<'h>) -> TemplateId {
        view.argc = view
            .params
            .last()
            .filter(|hidden| hidden.arguments_object.is_some())
            .map(|hidden| hidden.id);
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
    bindings: Vec<(TemplateId, SourceLocal<'h>)>,
    defined_locals: BitSet,
    pending_captures: Vec<(LocalId, bool, bool)>,
}
