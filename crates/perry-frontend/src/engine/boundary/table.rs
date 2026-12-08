//! The built-in members a dynamic value can reach, by the object that holds them.
use crate::engine::solve::Runtime;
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
    /// Returns its receiver: an iterator's `[Symbol.iterator]`, a constructor's
    /// `get [Symbol.species]`.
    Receiver,
    ArrayIterator(u32),
    BytesIterator(u32),
    StringIterator,
    CollectionIterator,
    IterNext(u32),
    /// `Object.preventExtensions`, `Object.seal` or `Object.freeze`, by the node flag of its
    /// integrity level.
    SetIntegrity(u32),
    /// A function of `runtime.ts` called with these inputs.
    Runtime(Runtime, Inputs),
    /// A data property, which is no function.
    Data(Constant),
    /// A function that throws a `TypeError` with this message: a member Perry does not
    /// implement, or the abstract `%TypedArray%`.
    Throws(&'static str),
}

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
    /// The first two arguments.
    Two,
    /// The first two arguments and `false`: an own key test.
    OwnKey,
    Three,
    /// The receiver and the first two arguments.
    ReceiverTwo,
    /// The receiver and the arguments in an array.
    ReceiverRest,
    /// The receiver, whether it is a constructor, and the first three arguments.
    ConstructorThree,
    /// The receiver, whether it is a constructor, and the arguments in an array.
    ConstructorRest,
    /// The first argument and the others in an array.
    FirstRest,
    /// The arguments in an array.
    Rest,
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
    ErrorConstructor,
    StringConstructor,
    Uint8ArrayConstructor,
    TypedArrayConstructor,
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
    ErrorPrototype,
}

impl Home {
    /// The global constructor whose own properties this home holds.
    pub(crate) fn constructor(self) -> Option<&'static str> {
        match self {
            Self::NumberConstructor
            | Self::ArrayConstructor
            | Self::ObjectConstructor
            | Self::ErrorConstructor
            | Self::StringConstructor
            | Self::Uint8ArrayConstructor
            | Self::TypedArrayConstructor => Some(self.path()),
            _ => None,
        }
    }

    /// The home's path from the global object, where the runtime installs its functions;
    /// `%TypedArray%` is the constructor of its prototype.
    pub(crate) fn path(self) -> &'static str {
        match self {
            Self::Global => "",
            Self::NumberConstructor => "Number",
            Self::ArrayConstructor => "Array",
            Self::ObjectConstructor => "Object",
            Self::ErrorConstructor => NATIVE_ERRORS[0],
            Self::StringConstructor => "String",
            Self::Uint8ArrayConstructor => TYPED_ARRAY_CHAIN[0],
            Self::TypedArrayConstructor => TYPED_ARRAY_CHAIN[1],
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
            Self::ErrorPrototype => "Error.prototype",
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
            name if NATIVE_ERRORS.contains(&name) => &[Home::ErrorPrototype],
            _ => &[],
        })
    }

    /// The homes that the global binding `name` reaches: its instances', and those of
    /// [Self::constructor]. The global object reaches every home.
    pub(crate) fn binding(name: &str) -> Self {
        if name == "globalThis" {
            return Self::ALL;
        }
        let mut homes = Self::instance(name);
        homes.insert(Self::constructor(name));
        homes
    }

    /// The homes that the global binding `name` reaches as a function: `Function.prototype` and
    /// `Object.prototype`, and the statics of a constructor and of the one it inherits from.
    pub(crate) fn constructor(name: &str) -> Self {
        let own: &[Home] = match name {
            "Number" => &[Home::NumberConstructor],
            "Object" => &[Home::ObjectConstructor],
            "Array" => &[Home::ArrayConstructor],
            "String" => &[Home::StringConstructor],
            "Uint8Array" => &[Home::Uint8ArrayConstructor, Home::TypedArrayConstructor],
            name if NATIVE_ERRORS.contains(&name) => &[Home::ErrorConstructor],
            _ => &[],
        };
        let mut homes = Self::of(own);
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
    pub(crate) action: BoxedBuiltin,
}

impl Builtin {
    /// The objects that hold this function; a constructor's prototype holds it as its
    /// `constructor`.
    pub(crate) fn homes(&self) -> Homes {
        let mut homes = Homes::of(self.also);
        homes.insert(Homes::of(&[self.home]));
        if self.is_global_constructor() {
            homes.insert(Homes::instance(self.key.name()));
        }
        homes
    }

    /// Whether a call writes the receiver, which may be a built-in object.
    pub(crate) fn writes_receiver(&self) -> bool {
        matches!(
            self.action,
            BoxedBuiltin::Intrinsic(Intrinsic::JsonArrayPush, _)
        )
    }

    /// Whether `read` matches this built-in's primary key or alias, or a constructor's
    /// `constructor` key.
    pub(crate) fn matches(&self, read: &impl Fn(BuiltinKey) -> bool) -> bool {
        read(self.key)
            || self.alias.iter().copied().any(&read)
            || self.is_global_constructor() && read(BuiltinKey::Name("constructor"))
    }

    fn is_global_constructor(&self) -> bool {
        self.home == Home::Global && self.constructible
    }

    /// The global constructor whose statics this one inherits as its prototype: `Error` for the
    /// other native errors, `%TypedArray%` for `Uint8Array`.
    pub(crate) fn parent(&self) -> Option<&'static str> {
        if !self.is_global_constructor() {
            return None;
        }
        match self.key.name() {
            name if name == TYPED_ARRAY_CHAIN[0] => Some(TYPED_ARRAY_CHAIN[1]),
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

pub(crate) const TYPED_ARRAY_CHAIN: [&str; 2] = ["Uint8Array", "%TypedArray%"];
/// The native error classes, whose instances inherit from `Error.prototype`.
const NATIVE_ERRORS: [&str; 5] = [
    "Error",
    "TypeError",
    "RangeError",
    "ReferenceError",
    "SyntaxError",
];
use crate::methods::Method as M;
use BoxedBuiltin::{Data, Intrinsic as Op, Method, Throws};
use BuiltinKey::{Getter, Name, Symbol, SymbolGetter};
use Home::*;
use Inputs::*;
use Intrinsic::*;
use perry_mir::integrity;
macro_rules! builtins {
    ($( $home:expr, $key:expr, $length:literal, $constructible:literal, $action:expr $(, also $also:expr)? $(, alias $alias:expr)?; )*) => {
        &[$(Builtin {home: $home, also: &[$($also)?], key: $key, alias: &[$($alias)?], length: $length, constructible: $constructible, action: $action}),*]
    };
}
pub(super) const BUILTINS: &[Builtin] = builtins! {
    Global, Name("Number"), 1, false, Op(JsonNumberCall, DefaultString);
    Global, Name("String"), 1, false, Op(JsonString, DefaultString);
    Global, Name(NATIVE_ERRORS[0]), 1, true, Op(JsonNewError, ErrorOptions);
    Global, Name(NATIVE_ERRORS[1]), 1, true, Op(JsonNewError, ErrorOptions);
    Global, Name(NATIVE_ERRORS[2]), 1, true, Op(JsonNewError, ErrorOptions);
    Global, Name(NATIVE_ERRORS[3]), 1, true, Op(JsonNewError, ErrorOptions);
    Global, Name(NATIVE_ERRORS[4]), 1, true, Op(JsonNewError, ErrorOptions);
    ErrorPrototype, Name("toString"), 0, false, Op(JsonErrorToString, ReceiverOnly);
    Global, Name("Object"), 1, true, Op(JsonToObject, First);
    // Not a global binding: the constructor of `%TypedArray%.prototype`.
    Global, Name(TYPED_ARRAY_CHAIN[1]), 0, true, Throws("Abstract class TypedArray not directly constructable");
    Global, Name(TYPED_ARRAY_CHAIN[0]), 3, true, Op(JsonBytesNew, Three);
    // The statics of each constructor, in Node's order.
    NumberConstructor, Name("isFinite"), 1, false, Op(JsonIsFinite, First);
    NumberConstructor, Name("isInteger"), 1, false, Op(JsonIsInteger, First);
    NumberConstructor, Name("isNaN"), 1, false, Op(JsonIsNaN, First);
    NumberConstructor, Name("isSafeInteger"), 1, false, Op(JsonIsSafeInteger, First);
    NumberConstructor, Name("parseFloat"), 1, false, BoxedBuiltin::Runtime(Runtime::ParseFloat, First);
    NumberConstructor, Name("parseInt"), 2, false, BoxedBuiltin::Runtime(Runtime::ParseInt, Two);
    NumberConstructor, Name("MAX_VALUE"), 0, false, Data(Constant::MaxValue);
    NumberConstructor, Name("MIN_VALUE"), 0, false, Data(Constant::MinValue);
    NumberConstructor, Name("NaN"), 0, false, Data(Constant::NaN);
    NumberConstructor, Name("NEGATIVE_INFINITY"), 0, false, Data(Constant::NegativeInfinity);
    NumberConstructor, Name("POSITIVE_INFINITY"), 0, false, Data(Constant::PositiveInfinity);
    NumberConstructor, Name("MAX_SAFE_INTEGER"), 0, false, Data(Constant::MaxSafeInteger);
    NumberConstructor, Name("MIN_SAFE_INTEGER"), 0, false, Data(Constant::MinSafeInteger);
    NumberConstructor, Name("EPSILON"), 0, false, Data(Constant::Epsilon);
    ErrorConstructor, Name("captureStackTrace"), 2, false, BoxedBuiltin::Runtime(Runtime::CaptureStackTrace, First);
    ErrorConstructor, Name("prepareStackTrace"), 0, false, Data(Constant::Undefined);
    ErrorConstructor, Name("isError"), 1, false, Op(JsonIsError, First);
    ErrorConstructor, Name("stackTraceLimit"), 0, false, Data(Constant::StackTraceLimit);
    StringConstructor, Name("fromCharCode"), 1, false, Throws("String.fromCharCode makes UTF-16 code units; Perry strings hold Unicode scalars");
    StringConstructor, Name("fromCodePoint"), 1, false, BoxedBuiltin::Runtime(Runtime::FromCodePoint, Rest);
    StringConstructor, Name("raw"), 1, false, Throws("String.raw is not supported");
    Uint8ArrayConstructor, Name("BYTES_PER_ELEMENT"), 0, false, Data(Constant::BytesPerElement);
    Uint8ArrayConstructor, Name("fromBase64"), 1, false, Throws("Uint8Array.fromBase64 is not supported");
    Uint8ArrayConstructor, Name("fromHex"), 1, false, Throws("Uint8Array.fromHex is not supported");
    TypedArrayConstructor, Name("of"), 0, false, BoxedBuiltin::Runtime(Runtime::TypedArrayOf, ConstructorRest);
    TypedArrayConstructor, Name("from"), 1, false, BoxedBuiltin::Runtime(Runtime::TypedArrayFrom, ConstructorThree);
    TypedArrayConstructor, SymbolGetter("species"), 0, false, BoxedBuiltin::Receiver;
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
    ArrayConstructor, Name("from"), 1, false, BoxedBuiltin::Runtime(Runtime::ArrayFrom, ConstructorThree);
    ArrayConstructor, Name("fromAsync"), 1, false, Throws("Array.fromAsync is not supported");
    ArrayConstructor, Name("of"), 0, false, BoxedBuiltin::Runtime(Runtime::ArrayOf, ConstructorRest);
    ArrayConstructor, SymbolGetter("species"), 0, false, BoxedBuiltin::Receiver;
    ObjectConstructor, Name("assign"), 2, false, BoxedBuiltin::Runtime(Runtime::Assign, FirstRest);
    ObjectConstructor, Name("getOwnPropertyDescriptor"), 2, false, Op(JsonDescriptor, Two);
    ObjectConstructor, Name("getOwnPropertyDescriptors"), 1, false, Op(JsonDescriptors, First);
    ObjectConstructor, Name("getOwnPropertyNames"), 1, false, Op(JsonNames, First);
    ObjectConstructor, Name("getOwnPropertySymbols"), 1, false, Op(JsonSymbols, First);
    ObjectConstructor, Name("hasOwn"), 2, false, Op(JsonHasProperty, OwnKey);
    ObjectConstructor, Name("is"), 2, false, BoxedBuiltin::Runtime(Runtime::Is, Two);
    ObjectConstructor, Name("preventExtensions"), 1, false, BoxedBuiltin::SetIntegrity(integrity::NON_EXTENSIBLE);
    ObjectConstructor, Name("seal"), 1, false, BoxedBuiltin::SetIntegrity(integrity::SEALED);
    ObjectConstructor, Name("create"), 2, false, Op(JsonCreateWith, Two);
    ObjectConstructor, Name("defineProperties"), 2, false, Op(JsonDefineProperties, Two);
    ObjectConstructor, Name("defineProperty"), 3, false, Op(JsonDefineProperty, Three);
    ObjectConstructor, Name("freeze"), 1, false, BoxedBuiltin::SetIntegrity(integrity::FROZEN);
    ObjectConstructor, Name("getPrototypeOf"), 1, false, Op(JsonGetPrototype, First);
    ObjectConstructor, Name("setPrototypeOf"), 2, false, Op(JsonSetPrototype, Two);
    ObjectConstructor, Name("isExtensible"), 1, false, Op(JsonIsExtensible, First);
    ObjectConstructor, Name("isFrozen"), 1, false, Op(JsonIsFrozen, First);
    ObjectConstructor, Name("isSealed"), 1, false, Op(JsonIsSealed, First);
    ObjectConstructor, Name("keys"), 1, false, BoxedBuiltin::Runtime(Runtime::Keys, First);
    ObjectConstructor, Name("entries"), 1, false, BoxedBuiltin::Runtime(Runtime::Entries, First);
    ObjectConstructor, Name("fromEntries"), 1, false, BoxedBuiltin::Runtime(Runtime::FromEntries, First);
    ObjectConstructor, Name("values"), 1, false, BoxedBuiltin::Runtime(Runtime::Values, First);
    ObjectConstructor, Name("groupBy"), 2, false, BoxedBuiltin::Runtime(Runtime::GroupBy, Two);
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
    StringPrototype, Name("trimStart"), 0, false, Method(M::StringTrimStart), alias Name("trimLeft");
    StringPrototype, Name("trimEnd"), 0, false, Method(M::StringTrimEnd), alias Name("trimRight");
    StringPrototype, Name("toLowerCase"), 0, false, Method(M::StringToLowerCase);
    StringPrototype, Name("toLocaleLowerCase"), 0, false, Method(M::StringToLowerCase);
    StringPrototype, Name("toUpperCase"), 0, false, Method(M::StringToUpperCase);
    StringPrototype, Name("toLocaleUpperCase"), 0, false, Method(M::StringToUpperCase);
    StringPrototype, Name("repeat"), 1, false, Method(M::StringRepeat);
    StringPrototype, Name("concat"), 1, false, BoxedBuiltin::Runtime(Runtime::Concat, ReceiverRest);
    StringPrototype, Name("localeCompare"), 1, false, BoxedBuiltin::Runtime(Runtime::LocaleCompare, ReceiverFirst);
    StringPrototype, Name("normalize"), 0, false, BoxedBuiltin::Runtime(Runtime::Normalize, ReceiverFirst);
    StringPrototype, Name("split"), 2, false, BoxedBuiltin::Runtime(Runtime::Split, ReceiverTwo);
    StringPrototype, Name("replace"), 2, false, BoxedBuiltin::Runtime(Runtime::Replace, ReceiverTwo);
    StringPrototype, Name("replaceAll"), 2, false, BoxedBuiltin::Runtime(Runtime::ReplaceAll, ReceiverTwo);
    StringPrototype, Name("match"), 1, false, Throws("String.prototype.match on a dynamic string is not supported");
    StringPrototype, Name("search"), 1, false, Throws("String.prototype.search on a dynamic string is not supported");
    StringPrototype, Name("toString"), 0, false, BoxedBuiltin::Runtime(Runtime::StringToString, ReceiverOnly);
    StringPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::StringIterator;
    MapPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::CollectionIterator;
    SetPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::CollectionIterator;
    IteratorPrototype, Symbol("iterator"), 0, false, BoxedBuiltin::Receiver;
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
