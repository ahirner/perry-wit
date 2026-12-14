//! The built-in members a dynamic value can reach, by the object that holds them.

use crate::engine::builtins::GeneratorKind;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BoxedBuiltin {
    Resume(GeneratorKind, u8),
    StringIterator,
    /// `Object.preventExtensions`, `Object.seal` or `Object.freeze`, by the node flag of its
    /// integrity level.
    SetIntegrity(u32),
    /// A data property, which is no function.
    Data(Constant),
    /// A function that throws a `TypeError` with this message: a member Perry does not
    /// implement, or the abstract `%TypedArray%`.
    Throws(&'static str),
    /// The function of this name in `builtins.ts`, which runs as source code does; a `this`
    /// parameter takes the receiver.
    Script(&'static str),
}

pub(crate) const FUNCTION_BIND: &str = "functionBind";
pub(crate) const MAP_SET: &str = "mapSet";
pub(crate) const MAP_GET: &str = "mapGet";
pub(crate) const SET_ADD: &str = "setAdd";

/// The value of a built-in data property.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Constant {
    MaxValue,
    MinValue,
    NaN,
    NegativeInfinity,
    PositiveInfinity,
    MaxSafeInteger,
    MinSafeInteger,
    Epsilon,
    /// `Error.stackTraceLimit`, which is enumerable.
    StackTraceLimit,
    BytesPerElement,
    Undefined,
}

impl Constant {
    /// The number, or `None` for `undefined`.
    pub(crate) fn number(self) -> Option<f64> {
        Some(match self {
            Self::MaxValue => f64::MAX,
            Self::MinValue => f64::from_bits(1),
            Self::NaN => f64::NAN,
            Self::NegativeInfinity => f64::NEG_INFINITY,
            Self::PositiveInfinity => f64::INFINITY,
            Self::MaxSafeInteger => 9_007_199_254_740_991.0,
            Self::MinSafeInteger => -9_007_199_254_740_991.0,
            Self::Epsilon => f64::EPSILON,
            Self::StackTraceLimit => 10.0,
            Self::BytesPerElement => 1.0,
            Self::Undefined => return None,
        })
    }

    /// The attributes before any freeze: the numbers are read-only and permanent, the hooks
    /// `Error.prepareStackTrace` and the enumerable `Error.stackTraceLimit` are writable.
    pub(crate) fn flags(self) -> u32 {
        use perry_mir::property_flags::{ENUMERABLE, PERMANENT, READ_ONLY};
        match self {
            Self::StackTraceLimit => ENUMERABLE,
            Self::Undefined => 0,
            _ => READ_ONLY | PERMANENT,
        }
    }
}

/// The key of a function that a dynamic read can name: a built-in row's, or a static method's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BuiltinKey<'k> {
    Name(&'k str),
    Getter(&'k str),
    /// A native instance field read by its TypeScript accessor on a typed receiver.
    Field(&'k str),
    Symbol(&'k str),
    SymbolGetter(&'k str),
}

impl<'k> BuiltinKey<'k> {
    pub(crate) fn name(self) -> &'k str {
        match self {
            Self::Name(s)
            | Self::Getter(s)
            | Self::Field(s)
            | Self::Symbol(s)
            | Self::SymbolGetter(s) => s,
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
            Self::Name(s) | Self::Field(s) => s.trim_matches('%').into(),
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
    MapConstructor,
    ArrayConstructor,
    ObjectConstructor,
    ErrorConstructor,
    StringConstructor,
    Uint8ArrayConstructor,
    TypedArrayConstructor,
    DateConstructor,
    ObjectPrototype,
    ArrayPrototype,
    StringPrototype,
    NumberPrototype,
    BigIntPrototype,
    RegExpPrototype,
    FunctionPrototype,
    GeneratorPrototype,
    IteratorPrototype,
    ArrayIteratorPrototype,
    StringIteratorPrototype,
    MapIteratorPrototype,
    SetIteratorPrototype,
    MapPrototype,
    SetPrototype,
    WeakMapPrototype,
    WeakSetPrototype,
    DatePrototype,
    Uint8ArrayPrototype,
    TypedArrayPrototype,
    ArrayBufferPrototype,
    DataViewPrototype,
    ErrorPrototype,
    // The remaining homes have no direct global binding.
    TemporalNow,
    InstantConstructor,
    PlainDateConstructor,
    PlainDateTimeConstructor,
    InstantPrototype,
    PlainDatePrototype,
    PlainDateTimePrototype,
    StatsPrototype,
    TextEncoderPrototype,
    TextDecoderPrototype,
    URLPrototype,
    URLSearchParamsPrototype,
    AbortControllerPrototype,
    AbortSignalPrototype,
    HeadersPrototype,
    RequestPrototype,
    ResponsePrototype,
    WritableStreamPrototype,
    WritableStreamDefaultWriterPrototype,
    ReadableStreamPrototype,
    ReadableStreamDefaultReaderPrototype,
    ReadableStreamBYOBReaderPrototype,
    ReadableStreamReadResultPrototype,
    PromisePrototype,
    AsyncGeneratorPrototype,
    AsyncIteratorPrototype,
    AsyncFunctionPrototype,
    GeneratorFunctionPrototype,
    AsyncGeneratorFunctionPrototype,
}

impl Home {
    /// The built-in prototypes that an instance of the built-in class `name` inherits methods
    /// from, nearest first.
    pub(crate) fn prototype(name: &str) -> &'static [Self] {
        match name {
            "Stats" | "fs.Stats" => &[Self::StatsPrototype],
            "Function" => &[Self::FunctionPrototype],
            "%AsyncFunction%" => &[Self::AsyncFunctionPrototype],
            "%GeneratorFunction%" => &[Self::GeneratorFunctionPrototype],
            "%AsyncGeneratorFunction%" => &[Self::AsyncGeneratorFunctionPrototype],
            "TextEncoder" => &[Self::TextEncoderPrototype],
            "TextDecoder" => &[Self::TextDecoderPrototype],
            "URL" => &[Self::URLPrototype],
            "URLSearchParams" => &[Self::URLSearchParamsPrototype],
            "AbortController" => &[Self::AbortControllerPrototype],
            "AbortSignal" => &[Self::AbortSignalPrototype],
            "Headers" => &[Self::HeadersPrototype],
            "Request" => &[Self::RequestPrototype],
            "Response" => &[Self::ResponsePrototype],
            "WritableStream" => &[Self::WritableStreamPrototype],
            "WritableStreamDefaultWriter" => &[Self::WritableStreamDefaultWriterPrototype],
            "ReadableStream" => &[Self::ReadableStreamPrototype],
            "ReadableStreamDefaultReader" => &[Self::ReadableStreamDefaultReaderPrototype],
            "ReadableStreamBYOBReader" => &[Self::ReadableStreamBYOBReaderPrototype],
            "ReadableStreamReadResult" => &[Self::ReadableStreamReadResultPrototype],
            "Array" => &[Self::ArrayPrototype],
            "Number" => &[Self::NumberPrototype],
            "Object" => &[Self::ObjectPrototype],
            "String" => &[Self::StringPrototype],
            "BigInt" => &[Self::BigIntPrototype],
            "RegExp" => &[Self::RegExpPrototype],
            "Generator" => &[Self::GeneratorPrototype, Self::IteratorPrototype],
            "Array Iterator" => &[Self::ArrayIteratorPrototype],
            "String Iterator" => &[Self::StringIteratorPrototype],
            "Map Iterator" => &[Self::MapIteratorPrototype],
            "Set Iterator" => &[Self::SetIteratorPrototype],
            "Promise" => &[Self::PromisePrototype],
            "AsyncGenerator" => &[Self::AsyncGeneratorPrototype, Self::AsyncIteratorPrototype],
            "Date" => &[Self::DatePrototype],
            "WeakMap" => &[Self::WeakMapPrototype],
            "WeakSet" => &[Self::WeakSetPrototype],
            "Map" | "ReadonlyMap" => &[Self::MapPrototype],
            "Set" | "ReadonlySet" => &[Self::SetPrototype],
            "Uint8Array" => &[Self::Uint8ArrayPrototype, Self::TypedArrayPrototype],
            "Int32Array" | TYPED_ARRAY => &[Self::TypedArrayPrototype],
            "ArrayBuffer" => &[Self::ArrayBufferPrototype],
            "DataView" => &[Self::DataViewPrototype],
            "Temporal.Instant" => &[Self::InstantPrototype],
            "Temporal.PlainDate" => &[Self::PlainDatePrototype],
            "Temporal.PlainDateTime" => &[Self::PlainDateTimePrototype],
            name if NATIVE_ERRORS.contains(&name) => &[Self::ErrorPrototype],
            _ => perry_mir::iteration::IteratorView::from_name(name)
                .map_or(&[], |view| Self::iterator(view)),
        }
    }

    pub(in crate::engine) fn iterator(
        view: perry_mir::iteration::IteratorView,
    ) -> &'static [Self; 1] {
        use perry_mir::iteration::{CollectionKind, IteratorView};
        match view {
            IteratorView::Array(_) => &[Self::ArrayIteratorPrototype],
            IteratorView::Collection(view) => match view.source() {
                CollectionKind::Map => &[Self::MapIteratorPrototype],
                CollectionKind::Set => &[Self::SetIteratorPrototype],
            },
        }
    }

    /// The homes of the statics of the global constructor `name`, its own first.
    pub(crate) fn statics(name: &str) -> &'static [Self] {
        match name {
            "Number" => &[Self::NumberConstructor],
            "Object" => &[Self::ObjectConstructor],
            "Array" => &[Self::ArrayConstructor],
            "Map" => &[Self::MapConstructor],
            "String" => &[Self::StringConstructor],
            "Uint8Array" => &[Self::Uint8ArrayConstructor, Self::TypedArrayConstructor],
            "Date" => &[Self::DateConstructor],
            "Temporal.Now" => &[Self::TemporalNow],
            "Temporal.Instant" => &[Self::InstantConstructor],
            "Temporal.PlainDate" => &[Self::PlainDateConstructor],
            "Temporal.PlainDateTime" => &[Self::PlainDateTimeConstructor],
            name if NATIVE_ERRORS.contains(&name) => &[Self::ErrorConstructor],
            _ => &[],
        }
    }

    /// The global constructor whose own properties this home holds.
    pub(crate) fn constructor(self) -> Option<&'static str> {
        match self {
            Self::NumberConstructor
            | Self::MapConstructor
            | Self::ArrayConstructor
            | Self::ObjectConstructor
            | Self::ErrorConstructor
            | Self::StringConstructor
            | Self::Uint8ArrayConstructor
            | Self::TypedArrayConstructor
            | Self::DateConstructor
            | Self::TemporalNow
            | Self::InstantConstructor
            | Self::PlainDateConstructor
            | Self::PlainDateTimeConstructor => Some(self.path()),
            _ => None,
        }
    }

    /// The home's path from the global object, where the runtime installs its functions;
    /// `%TypedArray%` is the constructor of its prototype.
    pub(crate) fn path(self) -> &'static str {
        match self {
            Self::StatsPrototype => "Stats.prototype",
            Self::TextEncoderPrototype => "TextEncoder.prototype",
            Self::TextDecoderPrototype => "TextDecoder.prototype",
            Self::URLPrototype => "URL.prototype",
            Self::URLSearchParamsPrototype => "URLSearchParams.prototype",
            Self::AbortControllerPrototype => "AbortController.prototype",
            Self::AbortSignalPrototype => "AbortSignal.prototype",
            Self::HeadersPrototype => "Headers.prototype",
            Self::RequestPrototype => "Request.prototype",
            Self::ResponsePrototype => "Response.prototype",
            Self::WritableStreamPrototype => "WritableStream.prototype",
            Self::WritableStreamDefaultWriterPrototype => "WritableStreamDefaultWriter.prototype",
            Self::ReadableStreamPrototype => "ReadableStream.prototype",
            Self::ReadableStreamDefaultReaderPrototype => "ReadableStreamDefaultReader.prototype",
            Self::ReadableStreamBYOBReaderPrototype => "ReadableStreamBYOBReader.prototype",
            Self::ReadableStreamReadResultPrototype => "ReadableStreamReadResult.prototype",
            Self::Global => "",
            Self::NumberConstructor => "Number",
            Self::MapConstructor => "Map",
            Self::ArrayConstructor => "Array",
            Self::ObjectConstructor => "Object",
            Self::ErrorConstructor => NATIVE_ERRORS[0],
            Self::StringConstructor => "String",
            Self::Uint8ArrayConstructor => "Uint8Array",
            Self::TypedArrayConstructor => TYPED_ARRAY,
            Self::DateConstructor => "Date",
            Self::ObjectPrototype => "Object.prototype",
            Self::ArrayPrototype => "Array.prototype",
            Self::StringPrototype => "String.prototype",
            Self::NumberPrototype => "Number.prototype",
            Self::BigIntPrototype => "BigInt.prototype",
            Self::RegExpPrototype => "RegExp.prototype",
            Self::FunctionPrototype => "Function.prototype",
            Self::AsyncFunctionPrototype => "%AsyncFunction%.prototype",
            Self::GeneratorFunctionPrototype => "%GeneratorFunction%.prototype",
            Self::AsyncGeneratorFunctionPrototype => "%AsyncGeneratorFunction%.prototype",
            Self::PromisePrototype => "Promise.prototype",
            Self::AsyncGeneratorPrototype => "AsyncGenerator.prototype",
            Self::AsyncIteratorPrototype => "%AsyncIterator%.prototype",
            Self::GeneratorPrototype => "Generator.prototype",
            Self::IteratorPrototype => "%Iterator%.prototype",
            Self::ArrayIteratorPrototype => "Array Iterator.prototype",
            Self::StringIteratorPrototype => "String Iterator.prototype",
            Self::MapIteratorPrototype => "Map Iterator.prototype",
            Self::SetIteratorPrototype => "Set Iterator.prototype",
            Self::MapPrototype => "Map.prototype",
            Self::SetPrototype => "Set.prototype",
            Self::WeakMapPrototype => "WeakMap.prototype",
            Self::WeakSetPrototype => "WeakSet.prototype",
            Self::DatePrototype => "Date.prototype",
            Self::Uint8ArrayPrototype => "Uint8Array.prototype",
            Self::TypedArrayPrototype => "%TypedArray%.prototype",
            Self::ArrayBufferPrototype => "ArrayBuffer.prototype",
            Self::DataViewPrototype => "DataView.prototype",
            Self::ErrorPrototype => "Error.prototype",
            Self::TemporalNow => "Temporal.Now",
            Self::InstantConstructor => "Temporal.Instant",
            Self::PlainDateConstructor => "Temporal.PlainDate",
            Self::PlainDateTimeConstructor => "Temporal.PlainDateTime",
            Self::InstantPrototype => "Temporal.Instant.prototype",
            Self::PlainDatePrototype => "Temporal.PlainDate.prototype",
            Self::PlainDateTimePrototype => "Temporal.PlainDateTime.prototype",
        }
    }
}

/// A set of [Home]s.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Homes(u64);

impl Homes {
    pub(crate) const ALL: Self = Self(u64::MAX);
    /// Homes reachable by a computed global name. Indirect constructors such as
    /// %AsyncFunction% require an instance of their own kind.
    pub(crate) const GLOBAL: Self = Self((1 << Home::TemporalNow as u64) - 1);

    pub(crate) fn of(homes: &[Home]) -> Self {
        Self(homes.iter().fold(0, |bits, &home| bits | 1 << home as u64))
    }

    pub(crate) fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub(crate) fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    /// The prototype homes reachable through a built-in value and its own fields.
    pub(crate) fn instance(name: &str) -> Self {
        Self::reachable(Home::prototype(name))
    }

    pub(crate) fn reachable(prototypes: &[Home]) -> Self {
        let mut homes = Self::of(prototypes);
        if homes.intersects(Self::of(&[Home::ReadableStreamReadResultPrototype])) {
            homes.insert(Self::of(Home::prototype("Uint8Array")));
        }
        if homes.intersects(Self::of(&[
            Home::TypedArrayPrototype,
            Home::DataViewPrototype,
        ])) {
            homes.insert(Self::of(&[Home::ArrayBufferPrototype]));
        }
        homes
    }

    /// The homes that the global binding `name` reaches: its instances', and those of
    /// [Self::constructor]. The global object reaches [Self::GLOBAL].
    pub(crate) fn binding(name: &str) -> Self {
        if name == "globalThis" {
            return Self::GLOBAL;
        }
        let mut homes = Self::instance(name);
        homes.insert(Self::constructor(name));
        homes
    }

    /// The homes that the global binding `name` reaches as a function: `Function.prototype` and
    /// `Object.prototype`, and the statics of a constructor and of the one it inherits from.
    pub(crate) fn constructor(name: &str) -> Self {
        let mut homes = Self::of(Home::statics(name));
        homes.insert(Self::of(&[Home::FunctionPrototype, Home::ObjectPrototype]));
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
    /// What `new` runs, and for a function that is no constructor what a call runs.
    pub(crate) action: BoxedBuiltin,
    /// The `builtins.ts` function that a call without `new` runs, for a constructor whose call
    /// differs from `new`, as `Date()` gives a string.
    pub(crate) call: Option<&'static str>,
}

impl Builtin {
    pub(super) fn script(&self, home: Home, key: BuiltinKey) -> Option<&'static str> {
        let Script(function) = self.action else {
            return None;
        };
        ((self.home == home || self.also.contains(&home))
            && self.matches(&|k| k == key || matches!((k, key), (BuiltinKey::Field(field), BuiltinKey::Getter(name)) if field == name)))
            .then_some(function)
    }

    /// The objects that hold this function; a constructor's prototype holds it as its
    /// `constructor`.
    pub(crate) fn homes(&self) -> Homes {
        if self.home == Home::Global && self.key.name().starts_with('%') {
            return Homes::instance(self.key.name());
        }
        let mut homes = Homes::of(self.also);
        homes.insert(Homes::of(&[self.home]));
        if self.is_global_constructor() {
            homes.insert(Homes::instance(self.key.name()));
        }
        homes
    }

    /// Whether a call writes the receiver, which may be a built-in object.
    pub(crate) fn writes_receiver(&self) -> bool {
        self.action == BoxedBuiltin::Script("arrayPush")
    }

    /// Whether `read` matches this built-in's primary key or alias, or a constructor's
    /// `constructor` key.
    pub(crate) fn matches(&self, read: &impl Fn(BuiltinKey) -> bool) -> bool {
        read(self.key)
            || self.alias.iter().copied().any(&read)
            || self.is_global_constructor() && read(BuiltinKey::Name("constructor"))
    }

    fn is_global_constructor(&self) -> bool {
        self.home == Home::Global && !Home::prototype(self.key.name()).is_empty()
    }

    /// The global constructor whose statics this one inherits as its prototype: `Error` for the
    /// other native errors, `%TypedArray%` for `Uint8Array`.
    pub(crate) fn parent(&self) -> Option<&'static str> {
        if !self.is_global_constructor() {
            return None;
        }
        match self.key.name() {
            "Uint8Array" => Some(TYPED_ARRAY),
            "%AsyncFunction%" | "%GeneratorFunction%" | "%AsyncGeneratorFunction%" => {
                Some("Function")
            }
            name if name != NATIVE_ERRORS[0] && NATIVE_ERRORS.contains(&name) => {
                Some(NATIVE_ERRORS[0])
            }
            _ => None,
        }
    }

    /// Whether the row is a data property, installed with its value and never boxed.
    pub(crate) fn data(&self) -> Option<Constant> {
        match self.action {
            BoxedBuiltin::Data(constant) => Some(constant),
            _ => None,
        }
    }
}

/// The row of the global function that the `extends` clause `parent` of a class names. A
/// built-in constructor's `prototype` is fixed, so the class links to it with no check.
pub(crate) fn global_parent(parent: &perry_hir::ir::Expr) -> Option<&'static Builtin> {
    let name = crate::hir_compat::global_name(parent)?;
    (BUILTINS.iter()).find(|row| row.home == Home::Global && row.key == BuiltinKey::Name(name))
}

/// The built-in class whose `prototype` `expr` reads from its global constructor: the object
/// its instances inherit from, which the runtime holds under the class name.
pub(crate) fn builtin_prototype(expr: &perry_hir::ir::Expr) -> Option<&str> {
    let (object, crate::hir_compat::MemberKey::Named("prototype", _)) =
        crate::hir_compat::member(expr)?
    else {
        return None;
    };
    let name = crate::hir_compat::global_name(object)?;
    // A prototype can exist independently of a first-class constructor.
    (!Home::prototype(name).is_empty()).then_some(name)
}

/// Whether evaluating `expr` has no effect: a read of a built-in global binding, a data
/// property, such as a bundler leaves of a declaration it removed.
pub(crate) fn inert(expr: &perry_hir::ir::Expr) -> bool {
    crate::hir_compat::global_name(expr)
        .is_some_and(|name| global_property(name) || !Home::prototype(name).is_empty())
}

/// Whether the global object holds a built-in function under `name`.
pub(crate) fn global_property(name: &str) -> bool {
    let global = Homes::of(&[Home::Global]);
    BUILTINS
        .iter()
        .any(|row| row.homes().intersects(global) && row.key.named(name))
}

/// The `builtins.ts` function of the member `key` of the first of `homes` that holds one.
pub(in crate::engine) fn script_member(homes: &[Home], key: BuiltinKey) -> Option<&'static str> {
    homes
        .iter()
        .find_map(|&home| BUILTINS.iter().find_map(|row| row.script(home, key)))
}

/// The `builtins.ts` function that a typed call of the static `name` of the global constructor
/// `class` runs. The statics of the other constructors take their arguments boxed, so a typed
/// call keeps its native lowering.
pub(crate) fn static_function(class: &str, name: &str) -> Option<&'static str> {
    match (class, name) {
        ("Promise", "allSettled") => return Some("promiseAllSettled"),
        ("Array", "from") => return Some("arrayFromItems"),
        ("Uint8Array", "from") => return Some("bytesFrom"),
        ("Uint8Array", "of") => return Some("bytesOfItems"),
        ("Object", "groupBy") => return script_member(Home::statics(class), Name(name)),
        _ => {}
    }
    matches!(
        class,
        "Uint8Array"
            | "Map"
            | "String"
            | "Temporal.Now"
            | "Temporal.Instant"
            | "Temporal.PlainDate"
            | "Temporal.PlainDateTime"
    )
    .then(|| script_member(Home::statics(class), Name(name)))
    .flatten()
}

/// Whether a `builtins.ts` row of a prototype implements the method `name`.
pub(crate) fn prototype_method(name: &str) -> bool {
    BUILTINS.iter().any(|row| {
        matches!(row.action, Script(_))
            && row.home != Home::Global
            && row.home.constructor().is_none()
            && row.matches(&|key| key == BuiltinKey::Name(name))
    })
}

const TYPED_ARRAY: &str = "%TypedArray%";
/// The native error classes, whose instances inherit from `Error.prototype`.
const NATIVE_ERRORS: [&str; 5] = [
    "Error",
    "TypeError",
    "RangeError",
    "ReferenceError",
    "SyntaxError",
];
use BoxedBuiltin::{Data, Script, Throws};
use BuiltinKey::{Field, Getter, Name, Symbol, SymbolGetter};
use Home::*;
use perry_mir::integrity;
macro_rules! builtins {
    ($( $home:expr, $key:expr, $length:literal, $constructible:literal, $action:expr $(, also $also:expr)? $(, alias $alias:expr)* $(, call $call:literal)?; )*) => {
        &[$(Builtin {home: $home, also: &[$($also)?], key: $key, alias: &[$($alias),*], length: $length, constructible: $constructible, action: $action, call: [$(Some($call),)? None][0]}),*]
    };
}
pub(super) const BUILTINS: &[Builtin] = builtins! {
    StatsPrototype, Field("size"), 0, false, Script("statsSize");
    StatsPrototype, Name("isFile"), 0, false, Script("statsIsFile");
    StatsPrototype, Name("isDirectory"), 0, false, Script("statsIsDirectory");
    TextEncoderPrototype, Getter("encoding"), 0, false, Script("codecEncoding"), also TextDecoderPrototype;
    TextEncoderPrototype, Name("encode"), 0, false, Script("encoderEncode");
    TextDecoderPrototype, Getter("fatal"), 0, false, Script("decoderFatal");
    TextDecoderPrototype, Getter("ignoreBOM"), 0, false, Script("decoderIgnoreBom");
    TextDecoderPrototype, Name("decode"), 0, false, Script("decoderDecode");
    URLPrototype, Name("toString"), 0, false, Script("urlString"), alias Name("toJSON");
    URLSearchParamsPrototype, Name("get"), 1, false, Script("searchParamsGet");
    URLSearchParamsPrototype, Name("getAll"), 1, false, Script("searchParamsGetAll");
    URLSearchParamsPrototype, Name("append"), 2, false, Script("searchParamsAppend");
    AbortControllerPrototype, Getter("signal"), 0, false, Script("abortSignal");
    AbortSignalPrototype, Getter("aborted"), 0, false, Script("abortAborted");
    AbortControllerPrototype, Name("abort"), 0, false, Script("abortAbort");
    ErrorPrototype, Field("error"), 0, false, Script("suppressedError");
    ErrorPrototype, Field("suppressed"), 0, false, Script("suppressedPrior");
    ErrorPrototype, Field("cause"), 0, false, Script("exceptionCause");
    ErrorPrototype, Field("name"), 0, false, Script("exceptionName");
    ErrorPrototype, Field("message"), 0, false, Script("exceptionMessage");
    ErrorPrototype, Field("stack"), 0, false, Script("exceptionStack");
    HeadersPrototype, Name("append"), 2, false, Script("headersAppend");
    HeadersPrototype, Name("set"), 2, false, Script("headersSet");
    HeadersPrototype, Name("delete"), 1, false, Script("headersDelete");
    HeadersPrototype, Name("get"), 1, false, Script("headersGet");
    HeadersPrototype, Name("has"), 1, false, Script("headersHas");
    ResponsePrototype, Getter("status"), 0, false, Script("responseStatus");
    ResponsePrototype, Getter("statusText"), 0, false, Script("responseStatusText");
    ResponsePrototype, Getter("ok"), 0, false, Script("responseOk");
    ResponsePrototype, Getter("headers"), 0, false, Script("responseHeaders");
    ResponsePrototype, Getter("body"), 0, false, Script("responseBody");
    ResponsePrototype, Getter("bodyUsed"), 0, false, Script("responseBodyUsed");
    ResponsePrototype, Name("bytes"), 0, false, Script("responseBytes");
    ResponsePrototype, Name("text"), 0, false, Script("responseText");
    ResponsePrototype, Name("json"), 0, false, Script("responseJson");
    RequestPrototype, Getter("method"), 0, false, Script("requestVerb");
    RequestPrototype, Getter("url"), 0, false, Script("requestUrl");
    RequestPrototype, Getter("headers"), 0, false, Script("requestHeaders");
    RequestPrototype, Getter("body"), 0, false, Script("requestBody");
    RequestPrototype, Getter("bodyUsed"), 0, false, Script("requestBodyUsed");
    RequestPrototype, Name("bytes"), 0, false, Script("requestBytes");
    RequestPrototype, Name("text"), 0, false, Script("requestText");
    RequestPrototype, Name("json"), 0, false, Script("requestJson");
    WritableStreamPrototype, Getter("locked"), 0, false, Script("writableLocked");
    WritableStreamPrototype, Name("getWriter"), 0, false, Script("writableGetWriter");
    WritableStreamDefaultWriterPrototype, Name("write"), 1, false, Script("writerWrite");
    WritableStreamDefaultWriterPrototype, Name("close"), 0, false, Script("writerClose");
    WritableStreamDefaultWriterPrototype, Name("releaseLock"), 0, false, Script("writerReleaseLock");
    ReadableStreamPrototype, Symbol("asyncIterator"), 0, false, Script("readableValues");
    ReadableStreamPrototype, Getter("locked"), 0, false, Script("readableLocked");
    ReadableStreamPrototype, Name("getReader"), 0, false, Script("readableGetReader");
    ReadableStreamPrototype, Name("cancel"), 0, false, Script("readableCancel");
    ReadableStreamDefaultReaderPrototype, Name("read"), 0, false, Script("readerRead");
    ReadableStreamBYOBReaderPrototype, Name("read"), 1, false, Script("readerReadByob");
    ReadableStreamDefaultReaderPrototype, Name("cancel"), 0, false, Script("readerCancel"), also ReadableStreamBYOBReaderPrototype;
    ReadableStreamDefaultReaderPrototype, Name("releaseLock"), 0, false, Script("readerReleaseLock"), also ReadableStreamBYOBReaderPrototype;
    ReadableStreamReadResultPrototype, Field("done"), 0, false, Script("readDone");
    ReadableStreamReadResultPrototype, Field("value"), 0, false, Script("readValue");
    Global, Name("Function"), 1, true, Script("functionNew");
    Global, Name("%AsyncFunction%"), 1, true, Script("asyncFunctionNew");
    Global, Name("%GeneratorFunction%"), 1, true, Script("generatorFunctionNew");
    Global, Name("%AsyncGeneratorFunction%"), 1, true, Script("asyncGeneratorFunctionNew");
    Global, Name("Number"), 1, false, Script("numberCall");
    Global, Name("String"), 1, false, Script("stringCall");
    Global, Name(NATIVE_ERRORS[0]), 1, true, Script("errorCall");
    Global, Name(NATIVE_ERRORS[1]), 1, true, Script("typeErrorCall");
    Global, Name(NATIVE_ERRORS[2]), 1, true, Script("rangeErrorCall");
    Global, Name(NATIVE_ERRORS[3]), 1, true, Script("referenceErrorCall");
    Global, Name(NATIVE_ERRORS[4]), 1, true, Script("syntaxErrorCall");
    ErrorPrototype, Name("toString"), 0, false, Script("errorPrototypeToString");
    Global, Name("Object"), 1, true, Script("objectCall");
    // Not a global binding: the constructor of `%TypedArray%.prototype`.
    Global, Name(TYPED_ARRAY), 0, true, Throws("Abstract class TypedArray not directly constructable");
    Global, Name("Uint8Array"), 3, true, Script("uint8ArrayNew"), call "uint8ArrayCall";
    Global, Name("Date"), 7, true, Script("dateNew"), call "dateCall";
    // The statics of each constructor, in Node's order.
    NumberConstructor, Name("isFinite"), 1, false, Script("numberIsFinite");
    NumberConstructor, Name("isInteger"), 1, false, Script("numberIsInteger");
    NumberConstructor, Name("isNaN"), 1, false, Script("numberIsNaN");
    NumberConstructor, Name("isSafeInteger"), 1, false, Script("numberIsSafeInteger");
    NumberConstructor, Name("parseFloat"), 1, false, Script("parseFloat"), also Global;
    NumberConstructor, Name("parseInt"), 2, false, Script("parseInt"), also Global;
    NumberConstructor, Name("MAX_VALUE"), 0, false, Data(Constant::MaxValue);
    NumberConstructor, Name("MIN_VALUE"), 0, false, Data(Constant::MinValue);
    NumberConstructor, Name("NaN"), 0, false, Data(Constant::NaN);
    NumberConstructor, Name("NEGATIVE_INFINITY"), 0, false, Data(Constant::NegativeInfinity);
    NumberConstructor, Name("POSITIVE_INFINITY"), 0, false, Data(Constant::PositiveInfinity);
    NumberConstructor, Name("MAX_SAFE_INTEGER"), 0, false, Data(Constant::MaxSafeInteger);
    NumberConstructor, Name("MIN_SAFE_INTEGER"), 0, false, Data(Constant::MinSafeInteger);
    NumberConstructor, Name("EPSILON"), 0, false, Data(Constant::Epsilon);
    ErrorConstructor, Name("captureStackTrace"), 2, false, Script("captureStackTrace");
    ErrorConstructor, Name("prepareStackTrace"), 0, false, Data(Constant::Undefined);
    ErrorConstructor, Name("isError"), 1, false, Script("errorIsError");
    ErrorConstructor, Name("stackTraceLimit"), 0, false, Data(Constant::StackTraceLimit);
    StringConstructor, Name("fromCharCode"), 1, false, Script("fromCharCode");
    StringConstructor, Name("fromCodePoint"), 1, false, Script("fromCodePoint");
    StringConstructor, Name("raw"), 1, false, Throws("String.raw is not supported");
    Uint8ArrayConstructor, Name("BYTES_PER_ELEMENT"), 0, false, Data(Constant::BytesPerElement);
    Uint8ArrayConstructor, Name("fromBase64"), 1, false, Script("bytesFromBase64");
    Uint8ArrayConstructor, Name("fromHex"), 1, false, Throws("Uint8Array.fromHex is not supported");
    TypedArrayConstructor, Name("of"), 0, false, Script("typedArrayOfCall");
    TypedArrayConstructor, Name("from"), 1, false, Script("typedArrayFromCall");
    TypedArrayConstructor, SymbolGetter("species"), 0, false, Script("receiverOf");
    DateConstructor, Name("now"), 0, false, Script("dateNow");
    DateConstructor, Name("parse"), 1, false, Script("dateParse");
    DateConstructor, Name("UTC"), 7, false, Script("dateUTC");
    TemporalNow, Name("instant"), 0, false, Script("temporalNowInstant");
    TemporalNow, Name("timeZoneId"), 0, false, Script("temporalNowTimeZoneId");
    TemporalNow, Name("plainDateISO"), 0, false, Script("temporalNowPlainDateISO");
    TemporalNow, Name("plainDateTimeISO"), 0, false, Script("temporalNowPlainDateTimeISO");
    InstantConstructor, Name("from"), 1, false, Script("instantFrom");
    InstantConstructor, Name("fromEpochMilliseconds"), 1, false, Script("instantFromEpochMilliseconds");
    PlainDateConstructor, Name("from"), 1, false, Script("plainDateFrom");
    PlainDateConstructor, Name("compare"), 2, false, Script("plainDateCompare");
    PlainDateTimeConstructor, Name("from"), 1, false, Script("plainDateTimeFrom");
    InstantPrototype, Getter("epochMilliseconds"), 0, false, Script("instantEpochMilliseconds");
    InstantPrototype, Name("toString"), 0, false, Script("instantToString");
    InstantPrototype, Name("toJSON"), 0, false, Script("instantToString");
    InstantPrototype, Name("valueOf"), 0, false, Script("instantValueOf");
    PlainDatePrototype, Getter("calendarId"), 0, false, Script("plainDateCalendarId");
    PlainDatePrototype, Getter("year"), 0, false, Script("plainDateYear");
    PlainDatePrototype, Getter("month"), 0, false, Script("plainDateMonth");
    PlainDatePrototype, Getter("day"), 0, false, Script("plainDateDay");
    PlainDatePrototype, Getter("dayOfWeek"), 0, false, Script("plainDateDayOfWeek");
    PlainDatePrototype, Name("toString"), 0, false, Script("plainDateToString");
    PlainDatePrototype, Name("toJSON"), 0, false, Script("plainDateToString");
    PlainDatePrototype, Name("valueOf"), 0, false, Script("plainDateValueOf");
    PlainDatePrototype, Name("equals"), 1, false, Script("plainDateEquals");
    PlainDatePrototype, Name("until"), 1, false, Script("plainDateUntil");
    PlainDatePrototype, Name("since"), 1, false, Script("plainDateSince");
    PlainDatePrototype, Name("add"), 1, false, Script("plainDateAdd");
    PlainDatePrototype, Name("subtract"), 1, false, Script("plainDateSubtract");
    PlainDateTimePrototype, Getter("calendarId"), 0, false, Script("plainDateTimeCalendarId");
    PlainDateTimePrototype, Getter("year"), 0, false, Script("plainDateTimeYear");
    PlainDateTimePrototype, Getter("month"), 0, false, Script("plainDateTimeMonth");
    PlainDateTimePrototype, Getter("day"), 0, false, Script("plainDateTimeDay");
    PlainDateTimePrototype, Getter("dayOfWeek"), 0, false, Script("plainDateTimeDayOfWeek");
    PlainDateTimePrototype, Getter("hour"), 0, false, Script("plainDateTimeHour");
    PlainDateTimePrototype, Getter("minute"), 0, false, Script("plainDateTimeMinute");
    PlainDateTimePrototype, Getter("second"), 0, false, Script("plainDateTimeSecond");
    PlainDateTimePrototype, Getter("millisecond"), 0, false, Script("plainDateTimeMillisecond");
    PlainDateTimePrototype, Getter("microsecond"), 0, false, Script("plainDateTimeMicrosecond");
    PlainDateTimePrototype, Getter("nanosecond"), 0, false, Script("plainDateTimeNanosecond");
    PlainDateTimePrototype, Name("toString"), 0, false, Script("plainDateTimeToString");
    PlainDateTimePrototype, Name("toJSON"), 0, false, Script("plainDateTimeToString");
    PlainDateTimePrototype, Name("valueOf"), 0, false, Script("plainDateTimeValueOf");
    PlainDateTimePrototype, Name("add"), 1, false, Script("plainDateTimeAdd");
    PlainDateTimePrototype, Name("subtract"), 1, false, Script("plainDateTimeSubtract");
    Uint8ArrayPrototype, Name("toBase64"), 0, false, Script("bytesToBase64");
    Uint8ArrayPrototype, Name("setFromBase64"), 1, false, Script("bytesSetFromBase64");
    TypedArrayPrototype, Getter("buffer"), 0, false, Script("bytesBuffer");
    TypedArrayPrototype, Getter("byteOffset"), 0, false, Script("bytesByteOffset");
    TypedArrayPrototype, Getter("byteLength"), 0, false, Script("bytesByteLength");
    TypedArrayPrototype, Getter("length"), 0, false, Script("bytesLength");
    TypedArrayPrototype, Name("slice"), 2, false, Script("bytesSlice");
    TypedArrayPrototype, Name("fill"), 1, false, Script("bytesFill");
    TypedArrayPrototype, Name("subarray"), 2, false, Script("bytesSubarray");
    TypedArrayPrototype, Name("set"), 1, false, Script("bytesSet");
    TypedArrayPrototype, Name("every"), 1, false, Script("bytesEvery");
    TypedArrayPrototype, Name("join"), 1, false, Script("bytesJoin");
    TypedArrayPrototype, Name("values"), 0, false, Script("bytesValues"), alias Symbol("iterator");
    TypedArrayPrototype, Name("keys"), 0, false, Script("bytesKeys");
    TypedArrayPrototype, Name("entries"), 0, false, Script("bytesEntries");
    TypedArrayPrototype, SymbolGetter("toStringTag"), 0, false, Script("bytesToStringTag");
    ArrayBufferPrototype, Getter("byteLength"), 0, false, Script("bufferByteLength");
    DataViewPrototype, Getter("buffer"), 0, false, Script("viewBuffer");
    DataViewPrototype, Getter("byteLength"), 0, false, Script("viewByteLength");
    DataViewPrototype, Getter("byteOffset"), 0, false, Script("viewByteOffset");
    DataViewPrototype, Name("getInt32"), 1, false, Script("viewGetInt32");
    DataViewPrototype, Name("getUint32"), 1, false, Script("viewGetUint32");
    DataViewPrototype, Name("setUint32"), 2, false, Script("viewSetUint32");
    DataViewPrototype, Name("setFloat64"), 2, false, Script("viewSetFloat64");
    NumberPrototype, Name("toString"), 1, false, Script("numberToString");
    NumberPrototype, Name("toFixed"), 1, false, Script("numberToFixed");
    BigIntPrototype, Name("toString"), 0, false, Script("bigintToString");
    DatePrototype, Name("toJSON"), 1, false, Script("dateToJSON");
    DatePrototype, Name("valueOf"), 0, false, Script("dateGetTime");
    DatePrototype, Name("getTime"), 0, false, Script("dateGetTime");
    DatePrototype, Name("toISOString"), 0, false, Script("dateToISOString");
    DatePrototype, Name("toString"), 0, false, Script("dateToString");
    DatePrototype, Name("toDateString"), 0, false, Script("dateToDateString");
    DatePrototype, Name("toTimeString"), 0, false, Script("dateToTimeString");
    DatePrototype, Name("toUTCString"), 0, false, Script("dateToUTCString");
    DatePrototype, Name("getUTCFullYear"), 0, false, Script("dateGetFullYear");
    DatePrototype, Name("getFullYear"), 0, false, Script("dateGetFullYear");
    DatePrototype, Name("getUTCMonth"), 0, false, Script("dateGetMonth");
    DatePrototype, Name("getMonth"), 0, false, Script("dateGetMonth");
    DatePrototype, Name("getUTCDate"), 0, false, Script("dateGetDate");
    DatePrototype, Name("getDate"), 0, false, Script("dateGetDate");
    DatePrototype, Name("getUTCDay"), 0, false, Script("dateGetDay");
    DatePrototype, Name("getDay"), 0, false, Script("dateGetDay");
    DatePrototype, Name("getUTCHours"), 0, false, Script("dateGetHours");
    DatePrototype, Name("getHours"), 0, false, Script("dateGetHours");
    DatePrototype, Name("getUTCMinutes"), 0, false, Script("dateGetMinutes");
    DatePrototype, Name("getMinutes"), 0, false, Script("dateGetMinutes");
    DatePrototype, Name("getUTCSeconds"), 0, false, Script("dateGetSeconds");
    DatePrototype, Name("getSeconds"), 0, false, Script("dateGetSeconds");
    DatePrototype, Name("getUTCMilliseconds"), 0, false, Script("dateGetMilliseconds");
    DatePrototype, Name("getMilliseconds"), 0, false, Script("dateGetMilliseconds");
    DatePrototype, Name("getTimezoneOffset"), 0, false, Script("dateGetTimezoneOffset");
    DatePrototype, Name("setUTCFullYear"), 3, false, Script("dateSetFullYear");
    DatePrototype, Name("setFullYear"), 3, false, Script("dateSetFullYear");
    DatePrototype, Name("setUTCMonth"), 2, false, Script("dateSetMonth");
    DatePrototype, Name("setMonth"), 2, false, Script("dateSetMonth");
    DatePrototype, Name("setUTCDate"), 1, false, Script("dateSetDate");
    DatePrototype, Name("setDate"), 1, false, Script("dateSetDate");
    DatePrototype, Name("setUTCHours"), 4, false, Script("dateSetHours");
    DatePrototype, Name("setHours"), 4, false, Script("dateSetHours");
    DatePrototype, Name("setUTCMinutes"), 3, false, Script("dateSetMinutes");
    DatePrototype, Name("setMinutes"), 3, false, Script("dateSetMinutes");
    DatePrototype, Name("setUTCSeconds"), 2, false, Script("dateSetSeconds");
    DatePrototype, Name("setSeconds"), 2, false, Script("dateSetSeconds");
    DatePrototype, Name("setUTCMilliseconds"), 1, false, Script("dateSetMilliseconds");
    DatePrototype, Name("setMilliseconds"), 1, false, Script("dateSetMilliseconds");
    DatePrototype, Name("setTime"), 1, false, Script("dateSetTime");
    Global, Name("Array"), 1, true, Script("arrayCall");
    ArrayConstructor, Name("isArray"), 1, false, Script("arrayIsArray");
    ArrayConstructor, Name("from"), 1, false, Script("arrayFromCall");
    ArrayConstructor, Name("fromAsync"), 1, false, Throws("Array.fromAsync is not supported");
    ArrayConstructor, Name("of"), 0, false, Script("arrayOfCall");
    ArrayConstructor, SymbolGetter("species"), 0, false, Script("receiverOf");
    ObjectConstructor, Name("assign"), 2, false, Script("objectAssign");
    ObjectConstructor, Name("getOwnPropertyDescriptor"), 2, false, Script("objectGetOwnPropertyDescriptor");
    ObjectConstructor, Name("getOwnPropertyDescriptors"), 1, false, Script("objectGetOwnPropertyDescriptors");
    ObjectConstructor, Name("getOwnPropertyNames"), 1, false, Script("objectGetOwnPropertyNames");
    ObjectConstructor, Name("getOwnPropertySymbols"), 1, false, Script("objectGetOwnPropertySymbols");
    ObjectConstructor, Name("hasOwn"), 2, false, Script("objectHasOwn");
    ObjectConstructor, Name("is"), 2, false, Script("is");
    ObjectConstructor, Name("preventExtensions"), 1, false, BoxedBuiltin::SetIntegrity(integrity::NON_EXTENSIBLE);
    ObjectConstructor, Name("seal"), 1, false, BoxedBuiltin::SetIntegrity(integrity::SEALED);
    ObjectConstructor, Name("create"), 2, false, Script("objectCreate");
    ObjectConstructor, Name("defineProperties"), 2, false, Script("objectDefineProperties");
    ObjectConstructor, Name("defineProperty"), 3, false, Script("objectDefineProperty");
    ObjectConstructor, Name("freeze"), 1, false, BoxedBuiltin::SetIntegrity(integrity::FROZEN);
    ObjectConstructor, Name("getPrototypeOf"), 1, false, Script("objectGetPrototypeOf");
    ObjectConstructor, Name("setPrototypeOf"), 2, false, Script("objectSetPrototypeOf");
    ObjectConstructor, Name("isExtensible"), 1, false, Script("objectIsExtensible");
    ObjectConstructor, Name("isFrozen"), 1, false, Script("objectIsFrozen");
    ObjectConstructor, Name("isSealed"), 1, false, Script("objectIsSealed");
    ObjectConstructor, Name("keys"), 1, false, Script("keys");
    ObjectConstructor, Name("entries"), 1, false, Script("entries");
    ObjectConstructor, Name("fromEntries"), 1, false, Script("fromEntries");
    ObjectConstructor, Name("values"), 1, false, Script("values");
    ObjectConstructor, Name("groupBy"), 2, false, Script("groupBy");
    ArrayPrototype, Field("index"), 0, false, Script("matchIndex");
    ArrayPrototype, Field("input"), 0, false, Script("matchInput");
    ArrayPrototype, Field("groups"), 0, false, Script("matchGroups");
    ArrayPrototype, Name("concat"), 1, false, Script("arrayConcat");
    ArrayPrototype, Name("reduce"), 1, false, Script("arrayReduce");
    ArrayPrototype, Name("reduceRight"), 1, false, Script("arrayReduceRight");
    ArrayPrototype, Name("flat"), 0, false, Script("arrayFlat");
    ArrayPrototype, Name("with"), 2, false, Script("arrayWith");
    ArrayPrototype, Name("pop"), 0, false, Script("arrayPop");
    ArrayPrototype, Name("shift"), 0, false, Script("arrayShift");
    ArrayPrototype, Name("splice"), 2, false, Script("arraySplice");
    ArrayPrototype, Name("map"), 1, false, Script("arrayMap");
    ArrayPrototype, Name("filter"), 1, false, Script("arrayFilter");
    ArrayPrototype, Name("flatMap"), 1, false, Script("arrayFlatMap");
    ArrayPrototype, Name("push"), 1, false, Script("arrayPush");
    ArrayPrototype, Name("join"), 1, false, Script("arrayJoin");
    ArrayPrototype, Name("slice"), 2, false, Script("arraySlice");
    ArrayPrototype, Name("fill"), 1, false, Script("arrayFill");
    ArrayPrototype, Name("at"), 1, false, Script("arrayAt");
    ArrayPrototype, Name("reverse"), 0, false, Script("arrayReverse");
    ArrayPrototype, Name("toReversed"), 0, false, Script("arrayToReversed");
    ArrayPrototype, Name("includes"), 1, false, Script("arrayIncludes");
    ArrayPrototype, Name("indexOf"), 1, false, Script("arrayIndexOf");
    ArrayPrototype, Name("lastIndexOf"), 1, false, Script("arrayLastIndexOf");
    ArrayPrototype, Name("find"), 1, false, Script("arrayFind");
    ArrayPrototype, Name("findIndex"), 1, false, Script("arrayFindIndex");
    ArrayPrototype, Name("findLast"), 1, false, Script("arrayFindLast");
    ArrayPrototype, Name("findLastIndex"), 1, false, Script("arrayFindLastIndex");
    ArrayPrototype, Name("forEach"), 1, false, Script("arrayForEach");
    ArrayPrototype, Name("sort"), 1, false, Script("arraySort");
    ArrayPrototype, Name("toSorted"), 1, false, Script("arrayToSorted");
    ArrayPrototype, Name("some"), 1, false, Script("arraySome");
    ArrayPrototype, Name("every"), 1, false, Script("arrayEvery");
    ArrayPrototype, Name("toString"), 0, false, Script("arrayToString"), also TypedArrayPrototype;
    ArrayPrototype, Name("values"), 0, false, Script("arrayValues"), alias Symbol("iterator");
    ArrayPrototype, Name("keys"), 0, false, Script("arrayKeys");
    ArrayPrototype, Name("entries"), 0, false, Script("arrayEntries");
    RegExpPrototype, Name("test"), 1, false, Script("regexTest");
    RegExpPrototype, Name("exec"), 1, false, Script("regexExec");
    RegExpPrototype, Getter("source"), 0, false, Script("regexSource");
    RegExpPrototype, Getter("flags"), 0, false, Script("regexFlags");
    StringPrototype, Name("charAt"), 1, false, Script("charAt");
    StringPrototype, Name("charCodeAt"), 1, false, Script("charCodeAt");
    StringPrototype, Name("codePointAt"), 1, false, Script("codePointAt");
    StringPrototype, Name("at"), 1, false, Script("at");
    StringPrototype, Name("padStart"), 1, false, Script("padStart");
    StringPrototype, Name("padEnd"), 1, false, Script("padEnd");
    StringPrototype, Name("slice"), 2, false, Script("stringSlice");
    StringPrototype, Name("substring"), 2, false, Script("substring");
    StringPrototype, Name("indexOf"), 1, false, Script("indexOf");
    StringPrototype, Name("lastIndexOf"), 1, false, Script("lastIndexOf");
    StringPrototype, Name("includes"), 1, false, Script("includes");
    StringPrototype, Name("startsWith"), 1, false, Script("startsWith");
    StringPrototype, Name("endsWith"), 1, false, Script("endsWith");
    StringPrototype, Name("trim"), 0, false, Script("trim");
    StringPrototype, Name("trimStart"), 0, false, Script("trimStart"), alias Name("trimLeft");
    StringPrototype, Name("trimEnd"), 0, false, Script("trimEnd"), alias Name("trimRight");
    StringPrototype, Name("toLowerCase"), 0, false, Script("toLowerCase");
    StringPrototype, Name("toLocaleLowerCase"), 0, false, Script("toLowerCase");
    StringPrototype, Name("toUpperCase"), 0, false, Script("toUpperCase");
    StringPrototype, Name("toLocaleUpperCase"), 0, false, Script("toUpperCase");
    StringPrototype, Name("repeat"), 1, false, Script("repeat");
    StringPrototype, Name("concat"), 1, false, Script("concat");
    StringPrototype, Name("localeCompare"), 1, false, Script("localeCompare");
    StringPrototype, Name("normalize"), 0, false, Script("normalize");
    StringPrototype, Name("split"), 2, false, Script("split");
    StringPrototype, Name("replace"), 2, false, Script("replace");
    StringPrototype, Name("replaceAll"), 2, false, Script("replaceAll");
    StringPrototype, Name("match"), 1, false, Script("stringMatch");
    StringPrototype, Name("search"), 1, false, Script("stringSearch");
    StringPrototype, Name("toString"), 0, false, Script("stringToString");
    StringPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::StringIterator;
    MapConstructor, Name("groupBy"), 2, false, Script("mapGroupBy");
    WeakMapPrototype, Name("get"), 1, false, Script("weakMapGet");
    WeakMapPrototype, Name("set"), 2, false, Script("weakMapSet");
    WeakMapPrototype, Name("delete"), 1, false, Script("weakMapDelete");
    WeakMapPrototype, Name("has"), 1, false, Script("weakMapHas");
    WeakSetPrototype, Name("add"), 1, false, Script("weakSetAdd");
    WeakSetPrototype, Name("delete"), 1, false, Script("weakSetDelete");
    WeakSetPrototype, Name("has"), 1, false, Script("weakSetHas");
    MapPrototype, Getter("size"), 0, false, Script("mapSize");
    SetPrototype, Getter("size"), 0, false, Script("setSize");
    MapPrototype, Name("set"), 2, false, Script(MAP_SET);
    SetPrototype, Name("add"), 1, false, Script(SET_ADD);
    MapPrototype, Name("delete"), 1, false, Script("mapDelete");
    SetPrototype, Name("delete"), 1, false, Script("setDelete");
    MapPrototype, Name("clear"), 0, false, Script("mapClear");
    SetPrototype, Name("clear"), 0, false, Script("setClear");
    MapPrototype, Name("get"), 1, false, Script(MAP_GET);
    MapPrototype, Name("has"), 1, false, Script("mapHas");
    SetPrototype, Name("difference"), 1, false, Script("setDifference");
    SetPrototype, Name("intersection"), 1, false, Script("setIntersection");
    SetPrototype, Name("union"), 1, false, Script("setUnion");
    SetPrototype, Name("symmetricDifference"), 1, false, Script("setSymmetricDifference");
    SetPrototype, Name("isSubsetOf"), 1, false, Script("setIsSubsetOf");
    SetPrototype, Name("isSupersetOf"), 1, false, Script("setIsSupersetOf");
    SetPrototype, Name("isDisjointFrom"), 1, false, Script("setIsDisjointFrom");
    SetPrototype, Name("has"), 1, false, Script("setHas");
    MapPrototype, Name("forEach"), 1, false, Script("mapForEach");
    SetPrototype, Name("forEach"), 1, false, Script("setForEach");
    MapPrototype, Name("entries"), 0, false, Script("mapEntries"), alias Symbol("iterator");
    MapPrototype, Name("values"), 0, false, Script("mapValues");
    MapPrototype, Name("keys"), 0, false, Script("mapKeys");
    SetPrototype, Name("values"), 0, false, Script("setValues"), alias Symbol("iterator"), alias Name("keys");
    SetPrototype, Name("entries"), 0, false, Script("setEntries");
    IteratorPrototype, Symbol("iterator"), 0, false, Script("receiverOf");
    ArrayIteratorPrototype, Name("next"), 0, false, Script("arrayIteratorNext");
    StringIteratorPrototype, Name("next"), 0, false, Script("stringIteratorNext");
    MapIteratorPrototype, Name("next"), 0, false, Script("mapIteratorNext");
    SetIteratorPrototype, Name("next"), 0, false, Script("setIteratorNext");
    PromisePrototype, Name("then"), 2, false, Script("promiseThen");
    PromisePrototype, Name("catch"), 1, false, Script("promiseCatch");
    PromisePrototype, Name("finally"), 1, false, Script("promiseFinally");
    AsyncIteratorPrototype, Symbol("asyncIterator"), 0, false, Script("receiverOf");
    AsyncGeneratorPrototype, Name("next"), 1, false, BoxedBuiltin::Resume(GeneratorKind::Async, 0);
    AsyncGeneratorPrototype, Name("throw"), 1, false, BoxedBuiltin::Resume(GeneratorKind::Async, 2);
    AsyncGeneratorPrototype, Name("return"), 1, false, BoxedBuiltin::Resume(GeneratorKind::Async, 1);
    GeneratorPrototype, Name("next"), 1, false, BoxedBuiltin::Resume(GeneratorKind::Sync, 0);
    GeneratorPrototype, Name("return"), 1, false, BoxedBuiltin::Resume(GeneratorKind::Sync, 1);
    GeneratorPrototype, Name("throw"), 1, false, BoxedBuiltin::Resume(GeneratorKind::Sync, 2);
    FunctionPrototype, Name("bind"), 1, false, Script(FUNCTION_BIND);
    FunctionPrototype, Name("call"), 1, false, Script("functionCall");
    FunctionPrototype, Name("apply"), 2, false, Script("functionApply");
    ObjectPrototype, Name("toString"), 0, false, Script("objectToString");
    ObjectPrototype, Name("isPrototypeOf"), 1, false, Script("objectIsPrototypeOf");
    ObjectPrototype, Name("hasOwnProperty"), 1, false, Script("objectHasOwnProperty");
    ObjectPrototype, Name("propertyIsEnumerable"), 1, false, Script("objectPropertyIsEnumerable");
};
