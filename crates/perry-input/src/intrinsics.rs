//! The built-in members a dynamic value can reach, by the object that holds them.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GeneratorKind {
    Sync,
    Async,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)]
pub enum GeneratorRequest {
    Next = 0,
    Return = 1,
    Throw = 2,
}

impl GeneratorRequest {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "next" => Some(Self::Next),
            "return" => Some(Self::Return),
            "throw" => Some(Self::Throw),
            _ => None,
        }
    }
}

impl GeneratorKind {
    pub(crate) fn from_name(name: &str) -> Option<Self> {
        use perry_mir::BuiltinHome;
        if name == BuiltinHome::GeneratorPrototype.name() {
            Some(Self::Sync)
        } else if name == BuiltinHome::AsyncGeneratorPrototype.name() {
            Some(Self::Async)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BoxedBuiltin {
    Resume(GeneratorKind, GeneratorRequest),
    Numeric(perry_mir::Intrinsic),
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

/// The value of a built-in data property.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Constant {
    Number(u64),
    /// `Error.stackTraceLimit`, which is enumerable.
    StackTraceLimit,
    Undefined,
}

const fn number(value: f64) -> BoxedBuiltin {
    BoxedBuiltin::Data(Constant::Number(value.to_bits()))
}

impl Constant {
    /// The number, or `None` for `undefined`.
    pub(crate) fn number(self) -> Option<f64> {
        Some(match self {
            Self::Number(bits) => f64::from_bits(bits),
            Self::StackTraceLimit => 10.0,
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

pub(crate) use perry_mir::BuiltinHome as Home;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Homes(u128);

impl Homes {
    pub(crate) const ALL: Self = Self::of(Home::ALL);
    pub(crate) const GLOBAL: Self = {
        let mut homes = Home::ALL;
        let mut bits = 0;
        while let [first, rest @ ..] = homes {
            if first.global() {
                bits |= Self::of(first.chain()).0;
            }
            homes = rest;
        }
        Self(bits)
    };

    pub(crate) const fn of(mut homes: &[Home]) -> Self {
        let mut bits = 0;
        while let [first, rest @ ..] = homes {
            bits |= 1 << *first as u8;
            homes = rest;
        }
        Self(bits)
    }

    pub(crate) fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub(crate) fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    pub(crate) fn iter(self) -> impl Iterator<Item = Home> {
        let mut bits = self.0;
        std::iter::from_fn(move || {
            if bits == 0 {
                return None;
            }
            let idx = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            Home::ALL.get(idx).copied()
        })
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
        if let Some(object) = Home::namespace(name) {
            return Self::of(&[object, Home::ObjectPrototype]);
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
    pub(crate) key: BuiltinKey<'static>,
    aliases: &'static [(Home, BuiltinKey<'static>)],
    pub(crate) length: usize,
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
        self.member(home, key).then_some(function)
    }

    pub(super) fn member(&self, home: Home, key: BuiltinKey) -> bool {
        self.keys_at(Homes::of(&[home])).any(|k| k == key || matches!((k, key), (BuiltinKey::Field(field), BuiltinKey::Getter(name)) if field == name))
    }

    pub(crate) fn properties(&self) -> impl Iterator<Item = (Home, BuiltinKey<'static>)> {
        self.prototype()
            .is_none_or(Home::global)
            .then_some((self.home, self.key))
            .into_iter()
            .chain(self.aliases.iter().copied())
    }

    pub(crate) fn keys_at(&self, homes: Homes) -> impl Iterator<Item = BuiltinKey<'static>> {
        self.properties()
            .filter_map(move |(home, key)| homes.intersects(Homes::of(&[home])).then_some(key))
    }

    /// Whether a call writes the receiver, which may be a built-in object.
    pub(crate) fn writes_receiver(&self) -> bool {
        self.action == BoxedBuiltin::Script("arrayPush")
    }

    fn prototype(&self) -> Option<Home> {
        match (self.home, self.aliases) {
            (Global, [(home, Name("constructor"))]) => Some(*home),
            _ => None,
        }
    }

    /// The global constructor whose statics this one inherits as its prototype: `Error` for the
    /// other native errors, `%TypedArray%` for `Uint8Array`.
    pub(crate) fn parent(&self) -> Option<&'static str> {
        self.prototype()?;
        Home::prototype_parent(self.key.name().as_bytes()).filter(|&p| p != ObjectPrototype.name())
    }

    /// Whether the row is a data property, installed with its value and never boxed.
    pub(crate) fn data(&self) -> Option<Constant> {
        match self.action {
            BoxedBuiltin::Data(constant) => Some(constant),
            _ => None,
        }
    }
}

/// The built-in class whose `prototype` `expr` reads from its global constructor: the object
/// Perry HIR keeps only the declared operands of these coercions and number operations.
pub(crate) fn drops_arguments(home: Home, name: &str, supplied: usize) -> bool {
    supplied > 1
        && BUILTINS.iter().any(|row| {
            supplied > row.length
                && (row.home == NumberConstructor
                    || row
                        .prototype()
                        .is_some_and(|p| p == ObjectPrototype || p.wraps_primitive()))
                && row.member(home, Name(name))
        })
}

pub(crate) fn host_function(name: &str) -> Option<&'static str> {
    match name {
        "atob" | "btoa" | "encodeURIComponent" | "fetch" => script_member(&[Global], Name(name)),
        _ => None,
    }
}

/// The `builtins.ts` function of the member `key` of the first of `homes` that holds one.
pub(crate) fn script_member(homes: &[Home], key: BuiltinKey) -> Option<&'static str> {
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
        (_, "from" | "of") if perry_hir::ir::typed_array_kind_for_name(class).is_some() => {
            return typed_array_static(class, name);
        }
        ("Reflect", "ownKeys") => return None,
        ("Object", "groupBy") => return script_member(Home::statics(class), Name(name)),
        _ => {}
    }
    matches!(
        class,
        "Uint8Array"
            | "Reflect"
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
            && !row.home.is_static()
            && row.member(row.home, Name(name))
    })
}

use BoxedBuiltin::{Data, Script, Throws};
use BuiltinKey::{Field, Getter, Name, Symbol, SymbolGetter};
use Home::*;
use perry_mir::integrity;
use std::f64::consts;

macro_rules! builtins {
    (
        math { $( $method:literal => $op:ident $(($($arg:ident),+))?; )* }
        arrays { $( $array:ident, $proto:ident, $ctor:ident, $width:literal, $native:ident; )* }
        accessors { $( $element:ident, $code:ident, $type:ident, $convert:ident; )* }
        variadic { $( $name:literal => $fold:ident $(, $spread:ident)?; )* }
        $($rows:tt)*
    ) => {
        pub(super) const BUILTINS: &[Builtin] = builtins! {
            $(Math, Name($method), perry_mir::Intrinsic::$op.arity(), BoxedBuiltin::Numeric(perry_mir::Intrinsic::$op);)*
            $(Math, Name($name), 2, BoxedBuiltin::Numeric(perry_mir::Intrinsic::$fold);)*
            // The common constructor must be installed before its children.
            Global, Class(TypedArrayPrototype), 0, Throws("Abstract class TypedArray not directly constructable");
            $(Global, Class($proto), 3, Script(concat!("new", stringify!($array))), call "typedArrayCall";
              $ctor, Name("BYTES_PER_ELEMENT"), 0, number($width), also $proto;)*
            $(DataViewPrototype, Name(concat!("get", stringify!($element))), 1, Script(concat!("viewGet", stringify!($element)));
              DataViewPrototype, Name(concat!("set", stringify!($element))), 2, Script(concat!("viewSet", stringify!($element)));)*
            $($rows)*
        };

        impl crate::Math {
            pub(super) fn named(key:&str)->Option<Self>{
                Some(match key{
                    $($method=>Self::$op,)*
                    "min"=>Self::MathMin,
                    "max"=>Self::MathMax,
                    _=>return None,
                })
            }

            pub fn project(e: &perry_hir::ir::Expr) -> Option<(Self, [Option<&perry_hir::ir::Expr>; 2])> {
                use perry_hir::ir::Expr;
                match e {
                    $(Expr::$op $(($($arg),+))? => Some((Self::$op, builtins!(@math $($($arg),+)?))),)*
                    _ => None,
                }
            }

            pub fn intrinsic(self) -> perry_mir::Intrinsic {
                match self {
                    $(Self::$op => perry_mir::Intrinsic::$op,)*
                    Self::MathMin => perry_mir::Intrinsic::MathMin,
                    Self::MathMax => perry_mir::Intrinsic::MathMax,
                }
            }
        }

        pub const VIEWS:&[(perry_mir::SignatureType,&str)]=&[
            (perry_mir::SignatureType::Bytes,"mapUint8Array"),
            $((perry_mir::SignatureType::$array,concat!("map",stringify!($array))),)*
        ];

        pub(crate) fn typed_array_constructor(kind: u8) -> Option<&'static str> {
            $(if perry_hir::ir::typed_array_kind_for_name(stringify!($array)) == Some(kind) {
                return Some(concat!("new", stringify!($array)));
            })*
            None
        }

        fn typed_array_static(class: &str, method: &str) -> Option<&'static str> {
            match (class, method) {
                $((stringify!($array), "from") => Some(concat!("from", stringify!($array))),
                  (stringify!($array), "of") => Some(concat!("of", stringify!($array))),)*
                _ => None,
            }
        }

        // These bindings supply the concrete return type and intrinsic at the
        // script boundary. Conversion, iteration and validation live in TypeScript.
        macro_rules! binary_bindings {
            () => {
                concat!(
                    $(
                        "declare function ", stringify!($native), "(buffer: ArrayBuffer | undefined, offset: number, length: number | undefined): ", stringify!($array), ";\n",
                        "export function new", stringify!($array), "(source, offset, length): ", stringify!($array), " {",
                        "return typedArrayNew(source, offset, length, ", stringify!($width), ", (b, o, n) => ", stringify!($native), "(b, o, n)); }\n",
                        "export function from", stringify!($array), "(source, map, self): ", stringify!($array), " {",
                        "return typedFrom(source, map, self, n => ", stringify!($native), "(undefined, 0, n)); }\n",
                        "export function map", stringify!($array), "(this: unknown, map, self): ", stringify!($array), " {",
                        "return typedMap(this, map, self, n => ", stringify!($native), "(undefined, 0, n)); }\n",
                        "export function of", stringify!($array), "(...items: unknown[]): ", stringify!($array), " {",
                        "return written(", stringify!($native), "(undefined, 0, items.length), items, items.length, copyElement, undefined); }\n",
                    )*
                    $(
                        "declare function data_view_get_", stringify!($code), "(view: DataView, offset: number, little: boolean, outside: string): ", stringify!($type), ";\n",
                        "declare function data_view_set_", stringify!($code), "(view: DataView, offset: number, value: ", stringify!($type), ", little: boolean, outside: string): void;\n",
                        "export function viewGet", stringify!($element), "(this: unknown, offset, little): ", stringify!($type), " {",
                        "return data_view_get_", stringify!($code), "(viewThis(this, 'DataView.prototype.get", stringify!($element), "'), numberOr(offset, 0), !!little, viewBoundsError()); }\n",
                        "export function viewSet", stringify!($element), "(this: unknown, offset, value, little): void {",
                        "data_view_set_", stringify!($code), "(viewThis(this, 'DataView.prototype.set", stringify!($element), "'), viewIndex(offset), ", stringify!($convert), "(value), !!little, viewBoundsError()); }\n",
                    )*
                )
            };
        }
        pub(crate) use binary_bindings;

    };
    (@math) => { [None,None] };
    (@math $a:ident) => { [Some($a),None] };
    (@math $a:ident,$b:ident) => { [Some($a),Some($b)] };
    (@call) => { None };
    (@call $name:literal) => { Some($name) };
    (@bindings Global, Class($proto:ident)) => { builtins!(@bindings Global, Class($proto, $proto.name())) };
    (@bindings Global, Class($proto:ident, $name:expr)) => { (Global, Name($name), &[($proto, Name("constructor"))]) };
    (@bindings $home:ident, $key:expr $(, also $also:expr)? $(, alias $alias:expr)*) => {
        ($home, $key, &[$(($also,$key),)? $(($home,$alias),)*])
    };
    ($( $home:ident, $key:ident $args:tt, $length:expr, $action:expr $(, also $also:expr)? $(, alias $alias:expr)* $(, call $call:literal)?; )*) => {
        &[$({
            let (home, key, aliases) = builtins!(@bindings $home, $key $args $(, also $also)? $(, alias $alias)*);
            Builtin { home, key, aliases, length: $length, action: $action, call: builtins!(@call $($call)?) }
        }),*]
    };
}
crate::operation::math! { builtins
    arrays {
        Uint8ClampedArray, Uint8ClampedArrayPrototype, Uint8ClampedArrayConstructor, 1.0, uint8_clamped_array_new;
        Int8Array, Int8ArrayPrototype, Int8ArrayConstructor, 1.0, int8_array_new;
        Uint16Array, Uint16ArrayPrototype, Uint16ArrayConstructor, 2.0, uint16_array_new;
        Int16Array, Int16ArrayPrototype, Int16ArrayConstructor, 2.0, int16_array_new;
        Uint32Array, Uint32ArrayPrototype, Uint32ArrayConstructor, 4.0, uint32_array_new;
        Int32Array, Int32ArrayPrototype, Int32ArrayConstructor, 4.0, int32_array_new;
        Float16Array, Float16ArrayPrototype, Float16ArrayConstructor, 2.0, float16_array_new;
        Float32Array, Float32ArrayPrototype, Float32ArrayConstructor, 4.0, float32_array_new;
        Float64Array, Float64ArrayPrototype, Float64ArrayConstructor, 8.0, float64_array_new;
        BigInt64Array, BigInt64ArrayPrototype, BigInt64ArrayConstructor, 8.0, bigint64_array_new;
        BigUint64Array, BigUint64ArrayPrototype, BigUint64ArrayConstructor, 8.0, biguint64_array_new;
    }
    accessors {
        Uint8, u8, number, toNumber;
        Int8, i8, number, toNumber;
        Uint16, u16, number, toNumber;
        Int16, i16, number, toNumber;
        Uint32, u32, number, toNumber;
        Int32, i32, number, toNumber;
        Float16, f16, number, toNumber;
        Float32, f32, number, toNumber;
        Float64, f64, number, toNumber;
        BigInt64, i64, bigint, elementBigInt;
        BigUint64, u64, bigint, elementBigInt;
    }
    variadic {
        "min" => MathMin, MathMinSpread;
        "max" => MathMax, MathMaxSpread;
        "hypot" => MathHypot;
    }
    StatsPrototype, Field("size"), 0, Script("statsSize");
    StatsPrototype, Name("isFile"), 0, Script("statsIsFile");
    StatsPrototype, Name("isDirectory"), 0, Script("statsIsDirectory");
    TextEncoderPrototype, Getter("encoding"), 0, Script("codecEncoding"), also TextDecoderPrototype;
    TextEncoderPrototype, Name("encode"), 0, Script("encoderEncode");
    TextDecoderPrototype, Getter("fatal"), 0, Script("decoderFatal");
    TextDecoderPrototype, Getter("ignoreBOM"), 0, Script("decoderIgnoreBom");
    TextDecoderPrototype, Name("decode"), 0, Script("decoderDecode");
    URLPrototype, Name("toString"), 0, Script("urlHref"), alias Name("toJSON");
    URLPrototype, Getter("href"), 0, Script("urlHref");
    URLPrototype, Getter("protocol"), 0, Script("urlProtocol");
    URLPrototype, Getter("pathname"), 0, Script("urlPathname");
    URLPrototype, Getter("username"), 0, Script("urlUsername");
    URLPrototype, Getter("password"), 0, Script("urlPassword");
    URLPrototype, Getter("hash"), 0, Script("urlHash");
    URLPrototype, Getter("search"), 0, Script("urlSearch");
    URLPrototype, Getter("host"), 0, Script("urlHost");
    URLPrototype, Getter("hostname"), 0, Script("urlHostname");
    URLPrototype, Getter("port"), 0, Script("urlPort");
    URLPrototype, Getter("origin"), 0, Script("urlOrigin");
    URLPrototype, Getter("searchParams"), 0, Script("urlSearchParams");
    URLSearchParamsPrototype, Name("get"), 1, Script("searchParamsGet");
    URLSearchParamsPrototype, Name("getAll"), 1, Script("searchParamsGetAll");
    URLSearchParamsPrototype, Name("append"), 2, Script("searchParamsAppend");
    AbortControllerPrototype, Getter("signal"), 0, Script("abortSignal");
    AbortSignalPrototype, Getter("aborted"), 0, Script("abortAborted");
    AbortControllerPrototype, Name("abort"), 0, Script("abortAbort");
    ErrorPrototype, Field("error"), 0, Script("suppressedError");
    ErrorPrototype, Field("suppressed"), 0, Script("suppressedPrior");
    ErrorPrototype, Field("cause"), 0, Script("exceptionCause");
    ErrorPrototype, Field("name"), 0, Script("exceptionName");
    ErrorPrototype, Field("message"), 0, Script("exceptionMessage");
    ErrorPrototype, Field("stack"), 0, Script("exceptionStack");
    HeadersPrototype, Name("append"), 2, Script("headersAppend");
    HeadersPrototype, Name("set"), 2, Script("headersSet");
    HeadersPrototype, Name("delete"), 1, Script("headersDelete");
    HeadersPrototype, Name("get"), 1, Script("headersGet");
    HeadersPrototype, Name("has"), 1, Script("headersHas");
    ResponsePrototype, Getter("status"), 0, Script("responseStatus");
    ResponsePrototype, Getter("statusText"), 0, Script("responseStatusText");
    ResponsePrototype, Getter("ok"), 0, Script("responseOk");
    ResponsePrototype, Getter("headers"), 0, Script("responseHeaders");
    ResponsePrototype, Getter("body"), 0, Script("responseBody");
    ResponsePrototype, Getter("bodyUsed"), 0, Script("responseBodyUsed");
    ResponsePrototype, Name("bytes"), 0, Script("responseBytes");
    ResponsePrototype, Name("text"), 0, Script("responseText");
    ResponsePrototype, Name("json"), 0, Script("responseJson");
    RequestPrototype, Getter("method"), 0, Script("requestVerb");
    RequestPrototype, Getter("url"), 0, Script("requestUrl");
    RequestPrototype, Getter("headers"), 0, Script("requestHeaders");
    RequestPrototype, Getter("body"), 0, Script("requestBody");
    RequestPrototype, Getter("bodyUsed"), 0, Script("requestBodyUsed");
    RequestPrototype, Name("bytes"), 0, Script("requestBytes");
    RequestPrototype, Name("text"), 0, Script("requestText");
    RequestPrototype, Name("json"), 0, Script("requestJson");
    WritableStreamPrototype, Getter("locked"), 0, Script("writableLocked");
    WritableStreamPrototype, Name("getWriter"), 0, Script("writableGetWriter");
    WritableStreamDefaultWriterPrototype, Name("write"), 1, Script("writerWrite");
    WritableStreamDefaultWriterPrototype, Name("close"), 0, Script("writerClose");
    WritableStreamDefaultWriterPrototype, Name("releaseLock"), 0, Script("writerReleaseLock");
    ReadableStreamPrototype, Symbol("asyncIterator"), 0, Script("readableValues");
    ReadableStreamPrototype, Getter("locked"), 0, Script("readableLocked");
    ReadableStreamPrototype, Name("getReader"), 0, Script("readableGetReader");
    ReadableStreamPrototype, Name("cancel"), 0, Script("readableCancel");
    ReadableStreamDefaultReaderPrototype, Name("read"), 0, Script("readerRead");
    ReadableStreamBYOBReaderPrototype, Name("read"), 1, Script("readerReadByob");
    ReadableStreamDefaultReaderPrototype, Name("cancel"), 0, Script("readerCancel"), also ReadableStreamBYOBReaderPrototype;
    ReadableStreamDefaultReaderPrototype, Name("releaseLock"), 0, Script("readerReleaseLock"), also ReadableStreamBYOBReaderPrototype;
    ReadableStreamReadResultPrototype, Field("done"), 0, Script("readDone");
    ReadableStreamReadResultPrototype, Field("value"), 0, Script("readValue");
    Global, Class(FunctionPrototype), 1, Script("functionNew");
    Global, Class(AsyncFunctionPrototype), 1, Script("asyncFunctionNew");
    Global, Class(GeneratorFunctionPrototype), 1, Script("generatorFunctionNew");
    Global, Class(AsyncGeneratorFunctionPrototype), 1, Script("asyncGeneratorFunctionNew");
    Global, Class(NumberPrototype), 1, Script("numberCall");
    Global, Class(StringPrototype), 1, Script("stringNew"), call "stringCall";
    Global, Class(BooleanPrototype), 1, Script("booleanCall");
    Global, Class(ErrorPrototype), 1, Script("errorCall");
    Global, Class(ErrorPrototype, "TypeError"), 1, Script("typeErrorCall");
    Global, Class(ErrorPrototype, "RangeError"), 1, Script("rangeErrorCall");
    Global, Class(ErrorPrototype, "ReferenceError"), 1, Script("referenceErrorCall");
    Global, Class(ErrorPrototype, "SyntaxError"), 1, Script("syntaxErrorCall");
    ErrorPrototype, Name("toString"), 0, Script("errorPrototypeToString");
    Global, Class(ObjectPrototype), 1, Script("objectCall");
    Global, Class(Uint8ArrayPrototype), 3, Script("uint8ArrayNew"), call "uint8ArrayCall";
    Global, Class(ArrayBufferPrototype), 1, Script("bufferNew"), call "bufferCall";
    ArrayBufferConstructor, Name("isView"), 1, Script("bufferIsView");
    Global, Class(DataViewPrototype), 1, Script("dataViewNew"), call "dataViewCall";
    Global, Class(WeakRefPrototype), 1, Script("weakRefNew"), call "weakRefCall";
    Global, Class(URLPrototype), 1, Script("urlNew"), call "urlCall";
    Global, Name("atob"), 1, Script("decodeBase64");
    Global, Name("fetch"), 1, Script("fetchRequest");
    Global, Name("btoa"), 1, Script("encodeBase64");
    Global, Name("encodeURIComponent"), 1, Script("encodeUriComponent");
    Global, Class(DatePrototype), 7, Script("dateNew"), call "dateCall";
    // The statics of each constructor, in Node's order.
    NumberConstructor, Name("isFinite"), 1, Script("numberIsFinite");
    NumberConstructor, Name("isInteger"), 1, Script("numberIsInteger");
    NumberConstructor, Name("isNaN"), 1, Script("numberIsNaN");
    NumberConstructor, Name("isSafeInteger"), 1, Script("numberIsSafeInteger");
    NumberConstructor, Name("parseFloat"), 1, BoxedBuiltin::Numeric(perry_mir::Intrinsic::ParseFloat), also Global;
    NumberConstructor, Name("parseInt"), 2, BoxedBuiltin::Numeric(perry_mir::Intrinsic::ParseInt), also Global;
    NumberConstructor, Name("MAX_VALUE"), 0, number(f64::MAX);
    NumberConstructor, Name("MIN_VALUE"), 0, number(f64::from_bits(1));
    NumberConstructor, Name("NaN"), 0, number(f64::NAN);
    NumberConstructor, Name("NEGATIVE_INFINITY"), 0, number(f64::NEG_INFINITY);
    NumberConstructor, Name("POSITIVE_INFINITY"), 0, number(f64::INFINITY);
    NumberConstructor, Name("MAX_SAFE_INTEGER"), 0, number(9_007_199_254_740_991.0);
    NumberConstructor, Name("MIN_SAFE_INTEGER"), 0, number(-9_007_199_254_740_991.0);
    NumberConstructor, Name("EPSILON"), 0, number(f64::EPSILON);
    ErrorConstructor, Name("captureStackTrace"), 2, Script("captureStackTrace");
    ErrorConstructor, Name("prepareStackTrace"), 0, Data(Constant::Undefined);
    ErrorConstructor, Name("isError"), 1, Script("errorIsError");
    ErrorConstructor, Name("stackTraceLimit"), 0, Data(Constant::StackTraceLimit);
    StringConstructor, Name("fromCharCode"), 1, Script("fromCharCode");
    StringConstructor, Name("fromCodePoint"), 1, Script("fromCodePoint");
    StringConstructor, Name("raw"), 1, Throws("String.raw is not supported");
    Uint8ArrayConstructor, Name("BYTES_PER_ELEMENT"), 0, number(1.0), also Uint8ArrayPrototype;
    Uint8ArrayConstructor, Name("fromBase64"), 1, Script("bytesFromBase64");
    Uint8ArrayConstructor, Name("fromHex"), 1, Throws("Uint8Array.fromHex is not supported");
    TypedArrayConstructor, Name("of"), 0, Script("typedArrayOfCall");
    TypedArrayConstructor, Name("from"), 1, Script("typedArrayFromCall");
    TypedArrayConstructor, SymbolGetter("species"), 0, Script("receiverOf");
    DateConstructor, Name("now"), 0, Script("dateNow");
    DateConstructor, Name("parse"), 1, Script("dateParse");
    DateConstructor, Name("UTC"), 7, Script("dateUTC");
    TemporalNow, Name("instant"), 0, Script("temporalNowInstant");
    TemporalNow, Name("timeZoneId"), 0, Script("temporalNowTimeZoneId");
    TemporalNow, Name("plainDateISO"), 0, Script("temporalNowPlainDateISO");
    TemporalNow, Name("plainDateTimeISO"), 0, Script("temporalNowPlainDateTimeISO");
    InstantConstructor, Name("from"), 1, Script("instantFrom");
    InstantConstructor, Name("fromEpochMilliseconds"), 1, Script("instantFromEpochMilliseconds");
    PlainDateConstructor, Name("from"), 1, Script("plainDateFrom");
    PlainDateConstructor, Name("compare"), 2, Script("plainDateCompare");
    PlainDateTimeConstructor, Name("from"), 1, Script("plainDateTimeFrom");
    InstantPrototype, Getter("epochMilliseconds"), 0, Script("instantEpochMilliseconds");
    InstantPrototype, Name("toString"), 0, Script("instantToString");
    InstantPrototype, Name("toJSON"), 0, Script("instantToString");
    InstantPrototype, Name("valueOf"), 0, Script("instantValueOf");
    PlainDatePrototype, Getter("calendarId"), 0, Script("plainDateCalendarId");
    PlainDatePrototype, Getter("year"), 0, Script("plainDateYear");
    PlainDatePrototype, Getter("month"), 0, Script("plainDateMonth");
    PlainDatePrototype, Getter("day"), 0, Script("plainDateDay");
    PlainDatePrototype, Getter("dayOfWeek"), 0, Script("plainDateDayOfWeek");
    PlainDatePrototype, Name("toString"), 0, Script("plainDateToString");
    PlainDatePrototype, Name("toJSON"), 0, Script("plainDateToString");
    PlainDatePrototype, Name("valueOf"), 0, Script("plainDateValueOf");
    PlainDatePrototype, Name("equals"), 1, Script("plainDateEquals");
    PlainDatePrototype, Name("until"), 1, Script("plainDateUntil");
    PlainDatePrototype, Name("since"), 1, Script("plainDateSince");
    PlainDatePrototype, Name("add"), 1, Script("plainDateAdd");
    PlainDatePrototype, Name("subtract"), 1, Script("plainDateSubtract");
    PlainDateTimePrototype, Getter("calendarId"), 0, Script("plainDateTimeCalendarId");
    PlainDateTimePrototype, Getter("year"), 0, Script("plainDateTimeYear");
    PlainDateTimePrototype, Getter("month"), 0, Script("plainDateTimeMonth");
    PlainDateTimePrototype, Getter("day"), 0, Script("plainDateTimeDay");
    PlainDateTimePrototype, Getter("dayOfWeek"), 0, Script("plainDateTimeDayOfWeek");
    PlainDateTimePrototype, Getter("hour"), 0, Script("plainDateTimeHour");
    PlainDateTimePrototype, Getter("minute"), 0, Script("plainDateTimeMinute");
    PlainDateTimePrototype, Getter("second"), 0, Script("plainDateTimeSecond");
    PlainDateTimePrototype, Getter("millisecond"), 0, Script("plainDateTimeMillisecond");
    PlainDateTimePrototype, Getter("microsecond"), 0, Script("plainDateTimeMicrosecond");
    PlainDateTimePrototype, Getter("nanosecond"), 0, Script("plainDateTimeNanosecond");
    PlainDateTimePrototype, Name("toString"), 0, Script("plainDateTimeToString");
    PlainDateTimePrototype, Name("toJSON"), 0, Script("plainDateTimeToString");
    PlainDateTimePrototype, Name("valueOf"), 0, Script("plainDateTimeValueOf");
    PlainDateTimePrototype, Name("add"), 1, Script("plainDateTimeAdd");
    PlainDateTimePrototype, Name("subtract"), 1, Script("plainDateTimeSubtract");
    Uint8ArrayPrototype, Name("toBase64"), 0, Script("bytesToBase64");
    Uint8ArrayPrototype, Name("setFromBase64"), 1, Script("bytesSetFromBase64");
    TypedArrayPrototype, Getter("buffer"), 0, Script("bytesBuffer");
    TypedArrayPrototype, Getter("byteOffset"), 0, Script("bytesByteOffset");
    TypedArrayPrototype, Getter("byteLength"), 0, Script("bytesByteLength");
    TypedArrayPrototype, Getter("length"), 0, Script("bytesLength");
    TypedArrayPrototype, Name("at"), 1, Script("typedAt");
    TypedArrayPrototype, Name("slice"), 2, Script("bytesSlice");
    TypedArrayPrototype, Name("fill"), 1, Script("bytesFill");
    TypedArrayPrototype, Name("subarray"), 2, Script("bytesSubarray");
    TypedArrayPrototype, Name("set"), 1, Script("bytesSet");
    TypedArrayPrototype, Name("forEach"), 1, Script("typedForEach");
    TypedArrayPrototype, Name("every"), 1, Script("bytesEvery");
    TypedArrayPrototype, Name("join"), 1, Script("bytesJoin");
    TypedArrayPrototype, Name("values"), 0, Script("bytesValues"), alias Symbol("iterator");
    TypedArrayPrototype, Name("keys"), 0, Script("bytesKeys");
    TypedArrayPrototype, Name("entries"), 0, Script("bytesEntries");
    TypedArrayPrototype, SymbolGetter("toStringTag"), 0, Script("bytesToStringTag");
    ArrayBufferPrototype, Getter("byteLength"), 0, Script("bufferByteLength");
    ArrayBufferPrototype, Name("slice"), 2, Script("bufferSlice");
    ArrayBufferPrototype, Getter("maxByteLength"), 0, Script("bufferByteLength");
    ArrayBufferPrototype, Getter("resizable"), 0, Script("bufferResizable");
    ArrayBufferPrototype, Getter("detached"), 0, Script("bufferDetached");
    ArrayBufferPrototype, Name("transfer"), 0, Script("bufferTransfer");
    ArrayBufferPrototype, Name("transferToFixedLength"), 0, Script("bufferTransfer");
    DataViewPrototype, Getter("buffer"), 0, Script("viewBuffer");
    DataViewPrototype, Getter("byteLength"), 0, Script("viewByteLength");
    DataViewPrototype, Getter("byteOffset"), 0, Script("viewByteOffset");
    BooleanPrototype, Name("valueOf"), 0, Script("booleanValueOf");
    BooleanPrototype, Name("toString"), 0, Script("booleanToString");
    NumberPrototype, Name("valueOf"), 0, Script("numberValueOf");
    NumberPrototype, Name("toString"), 1, Script("numberToString");
    NumberPrototype, Name("toFixed"), 1, Script("numberToFixed");
    SymbolPrototype, Name("valueOf"), 0, Script("symbolValueOf");
    SymbolPrototype, Symbol("toPrimitive"), 1, Script("symbolToPrimitive");
    SymbolPrototype, Name("toString"), 0, Script("symbolToString");
    BigIntPrototype, Name("valueOf"), 0, Script("bigintValueOf");
    BigIntPrototype, Name("toString"), 0, Script("bigintToString");
    DatePrototype, Name("toJSON"), 1, Script("dateToJSON");
    DatePrototype, Name("valueOf"), 0, Script("dateGetTime");
    DatePrototype, Name("getTime"), 0, Script("dateGetTime");
    DatePrototype, Name("toISOString"), 0, Script("dateToISOString");
    DatePrototype, Name("toString"), 0, Script("dateToString");
    DatePrototype, Name("toDateString"), 0, Script("dateToDateString");
    DatePrototype, Name("toTimeString"), 0, Script("dateToTimeString");
    DatePrototype, Name("toUTCString"), 0, Script("dateToUTCString");
    DatePrototype, Name("getUTCFullYear"), 0, Script("dateGetFullYear");
    DatePrototype, Name("getFullYear"), 0, Script("dateGetFullYear");
    DatePrototype, Name("getUTCMonth"), 0, Script("dateGetMonth");
    DatePrototype, Name("getMonth"), 0, Script("dateGetMonth");
    DatePrototype, Name("getUTCDate"), 0, Script("dateGetDate");
    DatePrototype, Name("getDate"), 0, Script("dateGetDate");
    DatePrototype, Name("getUTCDay"), 0, Script("dateGetDay");
    DatePrototype, Name("getDay"), 0, Script("dateGetDay");
    DatePrototype, Name("getUTCHours"), 0, Script("dateGetHours");
    DatePrototype, Name("getHours"), 0, Script("dateGetHours");
    DatePrototype, Name("getUTCMinutes"), 0, Script("dateGetMinutes");
    DatePrototype, Name("getMinutes"), 0, Script("dateGetMinutes");
    DatePrototype, Name("getUTCSeconds"), 0, Script("dateGetSeconds");
    DatePrototype, Name("getSeconds"), 0, Script("dateGetSeconds");
    DatePrototype, Name("getUTCMilliseconds"), 0, Script("dateGetMilliseconds");
    DatePrototype, Name("getMilliseconds"), 0, Script("dateGetMilliseconds");
    DatePrototype, Name("getTimezoneOffset"), 0, Script("dateGetTimezoneOffset");
    DatePrototype, Name("setUTCFullYear"), 3, Script("dateSetFullYear");
    DatePrototype, Name("setFullYear"), 3, Script("dateSetFullYear");
    DatePrototype, Name("setUTCMonth"), 2, Script("dateSetMonth");
    DatePrototype, Name("setMonth"), 2, Script("dateSetMonth");
    DatePrototype, Name("setUTCDate"), 1, Script("dateSetDate");
    DatePrototype, Name("setDate"), 1, Script("dateSetDate");
    DatePrototype, Name("setUTCHours"), 4, Script("dateSetHours");
    DatePrototype, Name("setHours"), 4, Script("dateSetHours");
    DatePrototype, Name("setUTCMinutes"), 3, Script("dateSetMinutes");
    DatePrototype, Name("setMinutes"), 3, Script("dateSetMinutes");
    DatePrototype, Name("setUTCSeconds"), 2, Script("dateSetSeconds");
    DatePrototype, Name("setSeconds"), 2, Script("dateSetSeconds");
    DatePrototype, Name("setUTCMilliseconds"), 1, Script("dateSetMilliseconds");
    DatePrototype, Name("setMilliseconds"), 1, Script("dateSetMilliseconds");
    DatePrototype, Name("setTime"), 1, Script("dateSetTime");
    Global, Name("queueMicrotask"), 1, Script("enqueueMicrotask");
    Global, Class(PromisePrototype), 1, Script("promiseNew"), call "promiseCall";
    Global, Class(ArrayPrototype), 1, Script("arrayCall");
    ArrayConstructor, Name("isArray"), 1, Script("arrayIsArray");
    ArrayConstructor, Name("from"), 1, Script("arrayFromCall");
    ArrayConstructor, Name("fromAsync"), 1, Throws("Array.fromAsync is not supported");
    ArrayConstructor, Name("of"), 0, Script("arrayOfCall");
    ArrayConstructor, SymbolGetter("species"), 0, Script("receiverOf");
    ObjectConstructor, Name("assign"), 2, Script("objectAssign");
    ObjectConstructor, Name("getOwnPropertyDescriptor"), 2, Script("objectGetOwnPropertyDescriptor");
    ObjectConstructor, Name("getOwnPropertyDescriptors"), 1, Script("objectGetOwnPropertyDescriptors");
    ObjectConstructor, Name("getOwnPropertyNames"), 1, Script("objectGetOwnPropertyNames");
    ObjectConstructor, Name("getOwnPropertySymbols"), 1, Script("objectGetOwnPropertySymbols");
    ObjectConstructor, Name("hasOwn"), 2, Script("objectHasOwn");
    ObjectConstructor, Name("is"), 2, Script("is");
    ObjectConstructor, Name("preventExtensions"), 1, BoxedBuiltin::SetIntegrity(integrity::NON_EXTENSIBLE);
    ObjectConstructor, Name("seal"), 1, BoxedBuiltin::SetIntegrity(integrity::SEALED);
    ObjectConstructor, Name("create"), 2, Script("objectCreate");
    ObjectConstructor, Name("defineProperties"), 2, Script("objectDefineProperties");
    ObjectConstructor, Name("defineProperty"), 3, Script("objectDefineProperty");
    ObjectConstructor, Name("freeze"), 1, BoxedBuiltin::SetIntegrity(integrity::FROZEN);
    ObjectConstructor, Name("getPrototypeOf"), 1, Script("objectGetPrototypeOf");
    ObjectConstructor, Name("setPrototypeOf"), 2, Script("objectSetPrototypeOf");
    ObjectConstructor, Name("isExtensible"), 1, Script("objectIsExtensible");
    ObjectConstructor, Name("isFrozen"), 1, Script("objectIsFrozen");
    ObjectConstructor, Name("isSealed"), 1, Script("objectIsSealed");
    ObjectConstructor, Name("keys"), 1, Script("keys");
    ObjectConstructor, Name("entries"), 1, Script("entries");
    ObjectConstructor, Name("fromEntries"), 1, Script("fromEntries");
    ObjectConstructor, Name("values"), 1, Script("values");
    ObjectConstructor, Name("groupBy"), 2, Script("groupBy");
    ArrayPrototype, Name("concat"), 1, Script("arrayConcat");
    ArrayPrototype, Name("reduce"), 1, Script("arrayReduce");
    ArrayPrototype, Name("reduceRight"), 1, Script("arrayReduceRight");
    ArrayPrototype, Name("flat"), 0, Script("arrayFlat");
    ArrayPrototype, Name("with"), 2, Script("arrayWith");
    ArrayPrototype, Name("pop"), 0, Script("arrayPop");
    ArrayPrototype, Name("shift"), 0, Script("arrayShift");
    ArrayPrototype, Name("unshift"), 1, Script("arrayUnshift");
    ArrayPrototype, Name("splice"), 2, Script("arraySplice");
    ArrayPrototype, Name("toSpliced"), 2, Script("arrayToSpliced");
    ArrayPrototype, Name("map"), 1, Script("arrayMap");
    ArrayPrototype, Name("filter"), 1, Script("arrayFilter");
    ArrayPrototype, Name("flatMap"), 1, Script("arrayFlatMap");
    ArrayPrototype, Name("push"), 1, Script("arrayPush");
    ArrayPrototype, Name("join"), 1, Script("arrayJoin");
    ArrayPrototype, Name("slice"), 2, Script("arraySlice");
    ArrayPrototype, Name("fill"), 1, Script("arrayFill");
    ArrayPrototype, Name("at"), 1, Script("arrayAt");
    ArrayPrototype, Name("reverse"), 0, Script("arrayReverse");
    ArrayPrototype, Name("toReversed"), 0, Script("arrayToReversed");
    ArrayPrototype, Name("includes"), 1, Script("arrayIncludes");
    ArrayPrototype, Name("indexOf"), 1, Script("arrayIndexOf");
    ArrayPrototype, Name("lastIndexOf"), 1, Script("arrayLastIndexOf");
    ArrayPrototype, Name("find"), 1, Script("arrayFind");
    ArrayPrototype, Name("findIndex"), 1, Script("arrayFindIndex");
    ArrayPrototype, Name("findLast"), 1, Script("arrayFindLast");
    ArrayPrototype, Name("findLastIndex"), 1, Script("arrayFindLastIndex");
    ArrayPrototype, Name("forEach"), 1, Script("arrayForEach");
    ArrayPrototype, Name("sort"), 1, Script("arraySort");
    ArrayPrototype, Name("toSorted"), 1, Script("arrayToSorted");
    ArrayPrototype, Name("some"), 1, Script("arraySome");
    ArrayPrototype, Name("every"), 1, Script("arrayEvery");
    ArrayPrototype, Name("toString"), 0, Script("arrayToString"), also TypedArrayPrototype;
    ArrayPrototype, Name("values"), 0, Script("arrayValues"), alias Symbol("iterator");
    ArrayPrototype, Name("keys"), 0, Script("arrayKeys");
    ArrayPrototype, Name("entries"), 0, Script("arrayEntries");
    RegExpPrototype, Name("test"), 1, Script("regexTest");
    RegExpPrototype, Name("exec"), 1, Script("regexExec");
    RegExpPrototype, Getter("source"), 0, Script("regexSource");
    RegExpPrototype, Getter("flags"), 0, Script("regexFlags");
    RegExpPrototype, Getter("hasIndices"), 0, Script("regexHasIndices");
    RegExpPrototype, Getter("global"), 0, Script("regexGlobal");
    RegExpPrototype, Getter("ignoreCase"), 0, Script("regexIgnoreCase");
    RegExpPrototype, Getter("multiline"), 0, Script("regexMultiline");
    RegExpPrototype, Getter("dotAll"), 0, Script("regexDotAll");
    RegExpPrototype, Getter("unicode"), 0, Script("regexUnicode");
    RegExpPrototype, Getter("unicodeSets"), 0, Script("regexUnicodeSets");
    RegExpPrototype, Getter("sticky"), 0, Script("regexSticky");
    RegExpPrototype, Name("toString"), 0, Script("regexToString");
    StringPrototype, Name("charAt"), 1, Script("charAt");
    StringPrototype, Name("charCodeAt"), 1, Script("charCodeAt");
    StringPrototype, Name("codePointAt"), 1, Script("codePointAt");
    StringPrototype, Name("at"), 1, Script("at");
    StringPrototype, Name("padStart"), 1, Script("padStart");
    StringPrototype, Name("padEnd"), 1, Script("padEnd");
    StringPrototype, Name("slice"), 2, Script("stringSlice");
    StringPrototype, Name("substring"), 2, Script("substring");
    StringPrototype, Name("indexOf"), 1, Script("indexOf");
    StringPrototype, Name("lastIndexOf"), 1, Script("lastIndexOf");
    StringPrototype, Name("includes"), 1, Script("includes");
    StringPrototype, Name("startsWith"), 1, Script("startsWith");
    StringPrototype, Name("endsWith"), 1, Script("endsWith");
    StringPrototype, Name("trim"), 0, Script("trim");
    StringPrototype, Name("trimStart"), 0, Script("trimStart"), alias Name("trimLeft");
    StringPrototype, Name("trimEnd"), 0, Script("trimEnd"), alias Name("trimRight");
    StringPrototype, Name("toLowerCase"), 0, Script("toLowerCase");
    StringPrototype, Name("toLocaleLowerCase"), 0, Script("toLowerCase");
    StringPrototype, Name("toUpperCase"), 0, Script("toUpperCase");
    StringPrototype, Name("toLocaleUpperCase"), 0, Script("toUpperCase");
    StringPrototype, Name("repeat"), 1, Script("repeat");
    StringPrototype, Name("concat"), 1, Script("concat");
    StringPrototype, Name("localeCompare"), 1, Script("localeCompare");
    StringPrototype, Name("normalize"), 0, Script("normalize");
    StringPrototype, Name("split"), 2, Script("split");
    StringPrototype, Name("replace"), 2, Script("replace");
    StringPrototype, Name("replaceAll"), 2, Script("replaceAll");
    StringPrototype, Name("match"), 1, Script("stringMatch");
    StringPrototype, Name("search"), 1, Script("stringSearch");
    StringPrototype, Name("valueOf"), 0, Script("stringValueOf");
    StringPrototype, Name("toString"), 0, Script("stringToString");
    StringPrototype, Symbol("iterator"), 0, BoxedBuiltin::StringIterator;
    MapConstructor, Name("groupBy"), 2, Script("mapGroupBy");
    WeakMapPrototype, Name("get"), 1, Script("weakMapGet");
    WeakMapPrototype, Name("set"), 2, Script("weakMapSet");
    WeakMapPrototype, Name("delete"), 1, Script("weakMapDelete");
    WeakMapPrototype, Name("has"), 1, Script("weakMapHas");
    WeakSetPrototype, Name("add"), 1, Script("weakSetAdd");
    WeakSetPrototype, Name("delete"), 1, Script("weakSetDelete");
    WeakSetPrototype, Name("has"), 1, Script("weakSetHas");
    WeakRefPrototype, Name("deref"), 0, Script("weakRefDeref");
    MapPrototype, Getter("size"), 0, Script("mapSize");
    SetPrototype, Getter("size"), 0, Script("setSize");
    MapPrototype, Name("set"), 2, Script("mapSet");
    SetPrototype, Name("add"), 1, Script("setAdd");
    MapPrototype, Name("delete"), 1, Script("mapDelete");
    SetPrototype, Name("delete"), 1, Script("setDelete");
    MapPrototype, Name("clear"), 0, Script("mapClear");
    SetPrototype, Name("clear"), 0, Script("setClear");
    MapPrototype, Name("get"), 1, Script("mapGet");
    MapPrototype, Name("has"), 1, Script("mapHas");
    SetPrototype, Name("difference"), 1, Script("setDifference");
    SetPrototype, Name("intersection"), 1, Script("setIntersection");
    SetPrototype, Name("union"), 1, Script("setUnion");
    SetPrototype, Name("symmetricDifference"), 1, Script("setSymmetricDifference");
    SetPrototype, Name("isSubsetOf"), 1, Script("setIsSubsetOf");
    SetPrototype, Name("isSupersetOf"), 1, Script("setIsSupersetOf");
    SetPrototype, Name("isDisjointFrom"), 1, Script("setIsDisjointFrom");
    SetPrototype, Name("has"), 1, Script("setHas");
    MapPrototype, Name("forEach"), 1, Script("mapForEach");
    SetPrototype, Name("forEach"), 1, Script("setForEach");
    MapPrototype, Name("entries"), 0, Script("mapEntries"), alias Symbol("iterator");
    MapPrototype, Name("values"), 0, Script("mapValues");
    MapPrototype, Name("keys"), 0, Script("mapKeys");
    SetPrototype, Name("values"), 0, Script("setValues"), alias Symbol("iterator"), alias Name("keys");
    SetPrototype, Name("entries"), 0, Script("setEntries");
    IteratorPrototype, Symbol("iterator"), 0, Script("receiverOf");
    ArrayIteratorPrototype, Name("next"), 0, Script("arrayIteratorNext");
    StringIteratorPrototype, Name("next"), 0, Script("stringIteratorNext");
    MapIteratorPrototype, Name("next"), 0, Script("mapIteratorNext");
    SetIteratorPrototype, Name("next"), 0, Script("setIteratorNext");
    Json, Name("parse"), 2, Script("jsonParse");
    Json, Name("stringify"), 3, Script("stringify");
    Math, Name("E"), 0, number(consts::E);
    Math, Name("LN10"), 0, number(consts::LN_10);
    Math, Name("LN2"), 0, number(consts::LN_2);
    Math, Name("LOG10E"), 0, number(consts::LOG10_E);
    Math, Name("LOG2E"), 0, number(consts::LOG2_E);
    Math, Name("PI"), 0, number(consts::PI);
    Math, Name("SQRT1_2"), 0, number(consts::FRAC_1_SQRT_2);
    Math, Name("SQRT2"), 0, number(consts::SQRT_2);
    Reflect, Name("apply"), 3, Script("reflectApply");
    Reflect, Name("construct"), 2, Script("reflectConstruct");
    Reflect, Name("get"), 2, Script("reflectGet");
    Reflect, Name("set"), 3, Script("reflectSet");
    Reflect, Name("has"), 2, Script("reflectHas");
    Reflect, Name("deleteProperty"), 2, Script("reflectDeleteProperty");
    Reflect, Name("defineProperty"), 3, Script("reflectDefineProperty");
    Reflect, Name("getOwnPropertyDescriptor"), 2, Script("reflectGetOwnPropertyDescriptor");
    Reflect, Name("getPrototypeOf"), 1, Script("reflectGetPrototypeOf");
    Reflect, Name("setPrototypeOf"), 2, Script("reflectSetPrototypeOf");
    Reflect, Name("isExtensible"), 1, Script("reflectIsExtensible");
    Reflect, Name("preventExtensions"), 1, Script("reflectPreventExtensions");
    Reflect, Name("ownKeys"), 1, Script("reflectOwnKeys");
    PromiseConstructor, Name("resolve"), 1, Script("promiseResolveCall");
    PromiseConstructor, Name("reject"), 1, Script("promiseRejectCall");
    PromiseConstructor, Name("all"), 1, Script("promiseAllCall");
    PromiseConstructor, Name("race"), 1, Script("promiseRaceCall");
    PromiseConstructor, Name("allSettled"), 1, Script("promiseAllSettledCall");
    PromiseConstructor, SymbolGetter("species"), 0, Script("receiverOf");
    PromisePrototype, Name("then"), 2, Script("promiseThen");
    PromisePrototype, Name("catch"), 1, Script("promiseCatch");
    PromisePrototype, Name("finally"), 1, Script("promiseFinally");
    AsyncIteratorPrototype, Symbol("asyncIterator"), 0, Script("receiverOf");
    AsyncGeneratorPrototype, Name("next"), 1, BoxedBuiltin::Resume(GeneratorKind::Async, GeneratorRequest::Next);
    AsyncGeneratorPrototype, Name("throw"), 1, BoxedBuiltin::Resume(GeneratorKind::Async, GeneratorRequest::Throw);
    AsyncGeneratorPrototype, Name("return"), 1, BoxedBuiltin::Resume(GeneratorKind::Async, GeneratorRequest::Return);
    GeneratorPrototype, Name("next"), 1, BoxedBuiltin::Resume(GeneratorKind::Sync, GeneratorRequest::Next);
    GeneratorPrototype, Name("return"), 1, BoxedBuiltin::Resume(GeneratorKind::Sync, GeneratorRequest::Return);
    GeneratorPrototype, Name("throw"), 1, BoxedBuiltin::Resume(GeneratorKind::Sync, GeneratorRequest::Throw);
    FunctionPrototype, Name("bind"), 1, Script(FUNCTION_BIND);
    FunctionPrototype, Name("call"), 1, Script("functionCall");
    FunctionPrototype, Name("apply"), 2, Script("functionApply");
    ObjectPrototype, Name("valueOf"), 0, Script("objectValueOf");
    ObjectPrototype, Name("toString"), 0, Script("objectToString");
    ObjectPrototype, Name("isPrototypeOf"), 1, Script("objectIsPrototypeOf");
    ObjectPrototype, Name("hasOwnProperty"), 1, Script("objectHasOwnProperty");
    ObjectPrototype, Name("propertyIsEnumerable"), 1, Script("objectPropertyIsEnumerable");
}

#[derive(Clone, Copy)]
pub enum ArrayVisit {
    Map,
    Filter,
    ForEach,
    Some,
    Every,
    Find,
    FindIndex,
    Reduce,
}

impl ArrayVisit {
    pub fn from_hir(
        e: &perry_hir::ir::Expr,
    ) -> Option<(
        Self,
        &perry_hir::ir::Expr,
        &perry_hir::ir::Expr,
        Option<&perry_hir::ir::Expr>,
    )> {
        use perry_hir::ir::Expr::*;
        let (op, receiver, callback, initial) = match e {
            ArrayMap { array, callback } => (Self::Map, array, callback, None),
            ArrayFilter { array, callback } => (Self::Filter, array, callback, None),
            ArrayForEach { array, callback } => (Self::ForEach, array, callback, None),
            ArraySome { array, callback } => (Self::Some, array, callback, None),
            ArrayEvery { array, callback } => (Self::Every, array, callback, None),
            ArrayFind { array, callback } => (Self::Find, array, callback, None),
            ArrayFindIndex { array, callback } => (Self::FindIndex, array, callback, None),
            ArrayReduce {
                array,
                callback,
                initial,
            } => (Self::Reduce, array, callback, initial.as_deref()),
            _ => return None,
        };
        Some((op, receiver, callback, initial))
    }
}

pub enum PromiseOperation<'h> {
    Resolve(Option<&'h perry_hir::ir::Expr>),
    Reject(Option<&'h perry_hir::ir::Expr>),
    Timer(
        Option<&'h perry_hir::ir::Expr>,
        Option<&'h perry_hir::ir::Expr>,
    ),
}
impl<'h> PromiseOperation<'h> {
    pub fn from_hir(e: &'h perry_hir::ir::Expr) -> Option<Self> {
        use perry_hir::ir::Expr;
        let Expr::Call { callee, args, .. } = e else {
            return None;
        };
        match &**callee {
            Expr::ExternFuncRef { name, .. }
                if name.as_str() == "setTimeout" && args.len() <= 2 =>
            {
                Some(Self::Timer(args.first(), args.get(1)))
            }
            Expr::PropertyGet {
                object, property, ..
            } if args.len() <= 1
                && matches!(&**object,Expr::PropertyGet{object,property,..} if matches!(&**object,Expr::GlobalGet(0)) && property.as_str()=="Promise") =>
            {
                match property.as_str() {
                    "resolve" => Some(Self::Resolve(args.first())),
                    "reject" => Some(Self::Reject(args.first())),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Helper {
    OpenIterator,
    Delegate(GeneratorRequest),
    CloseIterator,
    ObjectReceiver,
    Number,
    Append,
    InferName,
    Operation(crate::Routine),
    Global(&'static str, Option<bool>),
    Native(perry_mir::Intrinsic),
    Snapshot,
    Iterator,
    Layouts,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LiteralOp {
    Key,
    Data,
    Accessor,
    Spread,
    Prototype,
    InferName,
}

impl LiteralOp {
    pub(crate) fn of(name: &str) -> Option<Self> {
        Some(match name {
            "js_to_property_key" | "js_object_literal_to_property_key" => Self::Key,
            "js_object_literal_define" | "js_object_literal_set_computed" => Self::Data,
            "js_object_define_accessor" => Self::Accessor,
            "js_object_literal_spread" => Self::Spread,
            "js_object_literal_set_prototype" => Self::Prototype,
            "js_object_literal_infer_computed_function_name" => Self::InferName,
            _ => return None,
        })
    }
}

pub fn external_helper(callee: &perry_hir::ir::Expr) -> Option<Helper> {
    use perry_hir::ir::Expr;
    match callee {
        Expr::ExternFuncRef { name, .. } => {
            use crate::Routine::*;
            match LiteralOp::of(name) {
                Some(LiteralOp::InferName) => return Some(Helper::InferName),
                Some(LiteralOp::Key) => return Some(Helper::Operation(PropertyKey)),
                Some(LiteralOp::Spread) => return Some(Helper::Operation(CopyProperties)),
                Some(LiteralOp::Prototype) => return Some(Helper::Operation(SetPrototype)),
                _ => {}
            }
            match name.as_str() {
                "js_iterator_delegate_return" => {
                    return Some(Helper::Delegate(GeneratorRequest::Return));
                }
                "js_iterator_delegate_throw" => {
                    return Some(Helper::Delegate(GeneratorRequest::Throw));
                }
                "js_iterator_delegate_step" => {
                    return Some(Helper::Delegate(GeneratorRequest::Next));
                }
                "js_iterator_delegate_kind" => return Some(Helper::Global("delegateKind", None)),
                "js_global_get_or_throw_unresolved" => {
                    return Some(Helper::Global("globalBinding", Some(true)));
                }
                "js_global_get_optional" => {
                    return Some(Helper::Global("globalBinding", Some(false)));
                }
                "js_global_assign_existing_or_throw" => {
                    return Some(Helper::Global("assignGlobal", None));
                }
                "js_global_update" => return Some(Helper::Global("updateGlobal", None)),
                _ => {}
            }
            let op = perry_mir::Intrinsic::named(crate::names::runtime_member(name)?)?;
            Some(Helper::Native(op))
        }
        _ => None,
    }
}

pub fn global_constructor(ty: &str, operand: Option<&perry_hir::ir::Expr>) -> bool {
    use perry_hir::ir::Expr;
    match operand {
        None => true,
        Some(Expr::PropertyGet {
            object, property, ..
        }) => matches!(&**object, Expr::GlobalGet(0)) && property.as_str() == ty,
        _ => false,
    }
}

pub fn helper(name: &str) -> Option<Helper> {
    use crate::Routine::*;
    Some(match crate::names::runtime_member(name)? {
        "requireNativeIterable" => Helper::Operation(StartIterator),
        "openSyncIterator" => Helper::OpenIterator,
        "closeSyncIterator" => Helper::CloseIterator,
        "appendArraySlot" => Helper::Append,
        "sourceValues" | "copyArraySlots" => Helper::Snapshot,
        "elementBigInt" => Helper::Native(perry_mir::Intrinsic::JsonToElementBigInt),
        "objectThis" => Helper::ObjectReceiver,
        "toNumber" => Helper::Number,
        "matchingArrayLayouts" => Helper::Layouts,
        "json_copy_keys" => Helper::Operation(CopyKeys),
        "json_set" => Helper::Operation(Define),
        "json_enumerable_property" => Helper::Operation(Enumerable),
        "instanceOf" => Helper::Operation(InstanceOf),
        "makeIterator" => Helper::Iterator,
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Invocation {
    Get,
    Set,
    Call,
}

impl Invocation {
    pub fn collection_script(
        self,
        kind: perry_mir::iteration::CollectionKind,
        name: &str,
    ) -> Option<&'static str> {
        use perry_mir::iteration::CollectionKind::*;
        let home = match kind {
            Map => MapPrototype,
            Set => SetPrototype,
        };
        let key = match self {
            Self::Call => Name(name),
            Self::Get => Getter(name),
            Self::Set => return None,
        };
        script_member(&[home], key)
    }
}
pub fn view_method(name: &str) -> Option<&'static str> {
    script_member(&[TypedArrayPrototype], Name(name))
}
pub fn array_method(name: &str) -> Option<&'static str> {
    script_member(&[ArrayPrototype], Name(name))
}

pub fn collection_getter(name: &str) -> bool {
    static NAMES: std::sync::LazyLock<Vec<&str>> = std::sync::LazyLock::new(|| {
        let mut names = Vec::new();
        for row in BUILTINS {
            if let Script(_) = row.action {
                for (home, key) in row.properties() {
                    if matches!(home, MapPrototype | SetPrototype)
                        && let Getter(k) | Field(k) = key
                        && !names.contains(&k)
                    {
                        names.push(k);
                    }
                }
            }
        }
        names
    });
    NAMES.contains(&name)
}

#[derive(Clone, Copy)]
pub enum Method<'h> {
    Collection(&'h str, &'h perry_hir::ir::Expr),
    Array(&'static str, &'h str, &'h perry_hir::ir::Expr),
    Headers(crate::Routine, &'h str, &'h perry_hir::ir::Expr),
    Visit(ArrayVisit, &'h str, &'h perry_hir::ir::Expr),
    Text(crate::Routine, &'h perry_hir::ir::Expr),
    Print(crate::Stream),
    Push(&'h perry_hir::ir::Expr),
}

pub fn method(callee: &perry_hir::ir::Expr) -> Option<Method<'_>> {
    use perry_hir::ir::Expr;
    let Expr::PropertyGet {
        object, property, ..
    } = callee
    else {
        return None;
    };
    Some(match (object.as_ref(), property.as_str()) {
        (Expr::GlobalGet(0), "log" | "info" | "debug") => Method::Print(crate::Stream::Stdout),
        (Expr::GlobalGet(0), "error" | "warn") => Method::Print(crate::Stream::Stderr),
        (obj, "push") => Method::Push(obj),
        (obj, key) if !matches!(obj, Expr::GlobalGet(..)) => {
            let visit = match key {
                "map" => Some(ArrayVisit::Map),
                "filter" => Some(ArrayVisit::Filter),
                "forEach" => Some(ArrayVisit::ForEach),
                "every" => Some(ArrayVisit::Every),
                "some" => Some(ArrayVisit::Some),
                "find" => Some(ArrayVisit::Find),
                "findIndex" => Some(ArrayVisit::FindIndex),
                "reduce" => Some(ArrayVisit::Reduce),
                _ => None,
            };
            if let Some(v) = visit {
                return Some(Method::Visit(v, key, obj));
            }
            use crate::Routine::*;
            let headers = match key {
                "get" => Some(HeaderGet),
                "has" => Some(HeaderHas),
                "append" => Some(HeaderAppend),
                "set" => Some(HeaderSet),
                "delete" => Some(HeaderDelete),
                _ => None,
            };
            if let Some(method) = headers {
                return Some(Method::Headers(method, key, obj));
            }
            if matches!(key, "add" | "clear") {
                return Some(Method::Collection(key, obj));
            }
            Method::Text(
                match key {
                    "join" => Join,
                    "toUpperCase" => Upper,
                    "toLowerCase" => Lower,
                    "trim" => Trim,
                    "trimStart" => TrimStart,
                    "trimEnd" => TrimEnd,
                    "charAt" => CharAt,
                    "charCodeAt" => CharCodeAt,
                    "startsWith" => StartsWith,
                    "endsWith" => EndsWith,
                    "includes" => Includes,
                    "indexOf" => IndexOf,
                    "repeat" => Repeat,
                    "slice" => Slice,
                    "substring" => Substring,
                    _ => {
                        return array_method(key).map(|script| Method::Array(script, key, obj));
                    }
                },
                obj,
            )
        }
        _ => return None,
    })
}

use perry_hir::ir::Expr;

/// An unmodelled native method can be callable even without a HIR function identity.
pub fn may_be_builtin(e: &Expr) -> bool {
    use std::{collections::HashSet, sync::LazyLock};
    static NAMES: LazyLock<HashSet<&'static str>> = LazyLock::new(|| {
        BUILTINS
            .iter()
            .flat_map(Builtin::properties)
            .filter_map(|(_, key)| match key {
                Name(name) | Getter(name) => Some(name),
                _ => None,
            })
            .collect()
    });
    match named(e) {
        Some((base, name)) => {
            global(base)
                || named(base).is_some_and(|(source, _)| global(source))
                || NAMES.contains(name)
        }
        None => matches!(
            e,
            Expr::IndexGet { .. }
                | Expr::ClassRef(_)
                | Expr::GlobalGet(_)
                | Expr::ExternFuncRef { .. }
        ),
    }
}

fn named(e: &Expr) -> Option<(&Expr, &str)> {
    match e {
        Expr::PropertyGet {
            object, property, ..
        } => Some((object, property)),
        Expr::IndexGet { object, index, .. } => match &**index {
            Expr::String(key) => Some((object, key)),
            _ => None,
        },
        _ => None,
    }
}

fn global(e: &Expr) -> bool {
    matches!(e, Expr::GlobalGet(0) | Expr::GlobalThisExpr)
}

pub enum GlobalValue {
    Script(&'static str),
    Math(crate::Math),
}

pub struct GlobalMember<'a> {
    pub owner: Option<&'a str>,
    pub key: &'a str,
    pub value: GlobalValue,
}

impl<'a> GlobalMember<'a> {
    pub fn from_hir(e: &'a Expr) -> Option<Self> {
        let (source, key) = named(e)?;
        let owner = if global(source) {
            None
        } else {
            let (base, name) = named(source)?;
            if !global(base) {
                return None;
            }
            (name != "globalThis").then_some(name)
        };
        let value = if owner == Some("Math") {
            GlobalValue::Math(crate::Math::named(key)?)
        } else {
            let homes = owner.map_or(&[Global][..], Home::statics);
            let name = Name(key);
            let f = homes.iter().find_map(|&home| {
                BUILTINS.iter().find_map(|r| {
                    if r.member(home, name) {
                        r.call.or_else(|| r.script(home, name))
                    } else {
                        None
                    }
                })
            })?;
            GlobalValue::Script(f)
        };
        Some(Self { owner, key, value })
    }
}

fn prototype(e: &Expr) -> Option<(&str, &str)> {
    let (parent, method) = named(e)?;
    let (class, "prototype") = named(parent)? else {
        return None;
    };
    let (base, name) = named(class)?;
    global(base).then_some((name, method))
}

pub fn receiver_routine(f: &str) -> Option<crate::Routine> {
    match f {
        "arrayJoin" => Some(crate::Routine::Join),
        "objectToString" => Some(crate::Routine::ObjectString),
        _ => None,
    }
}

pub fn prototype_call(callee: &Expr) -> Option<crate::Routine> {
    match prototype(callee)? {
        ("Object", "toString") => Some(crate::Routine::ObjectString),
        _ => None,
    }
}

pub enum PrototypeCall<'a> {
    Invoke(&'static str, &'a [Expr]),
    Uncurry(&'static str),
    Capture(&'a Expr),
}

impl<'a> PrototypeCall<'a> {
    pub fn from_hir(e: &'a Expr) -> Option<Self> {
        let (Expr::Call { callee, args, .. } | Expr::RegionCall { callee, args }) = e else {
            return None;
        };
        let (parent, method) = named(callee)?;
        let script = |e| {
            let (name, key) = prototype(e)?;
            script_member(Home::prototype(name), Name(key))
        };
        match (method, args.as_slice()) {
            ("call", args) => Some(Self::Invoke(script(parent)?, args)),
            ("bind", [value]) if prototype(parent) == Some(("Function", "call")) => {
                Some(match script(value) {
                    Some(f) => Self::Uncurry(f),
                    None => Self::Capture(value),
                })
            }
            _ => None,
        }
    }
}
