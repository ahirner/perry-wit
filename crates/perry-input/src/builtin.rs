//! The built-in members a dynamic value can reach, by the object that holds them.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)]
pub enum GeneratorRequest {
    Next = 0,
    Return = 1,
    Throw = 2,
}

use crate::binding::GeneratorKind;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoxedBuiltin {
    Resume(GeneratorKind, GeneratorRequest),
    Numeric(perry_mir::ValueIntrinsic),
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

pub const FUNCTION_BIND: &str = "functionBind";

/// The value of a built-in data property.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constant {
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
    pub fn number(self) -> Option<f64> {
        Some(match self {
            Self::Number(bits) => f64::from_bits(bits),
            Self::StackTraceLimit => 10.0,
            Self::Undefined => return None,
        })
    }

    /// The attributes before any freeze: the numbers are read-only and permanent, the hooks
    /// `Error.prepareStackTrace` and the enumerable `Error.stackTraceLimit` are writable.
    pub fn flags(self) -> u32 {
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
pub enum BuiltinKey<'k> {
    Name(&'k str),
    Getter(&'k str),
    Setter(&'k str),
    /// A native instance field read by its TypeScript accessor on a typed receiver.
    Field(&'k str),
    Symbol(&'k str),
    SymbolGetter(&'k str),
}

impl<'k> BuiltinKey<'k> {
    pub fn name(self) -> &'k str {
        match self {
            Self::Name(s)
            | Self::Getter(s)
            | Self::Setter(s)
            | Self::Field(s)
            | Self::Symbol(s)
            | Self::SymbolGetter(s) => s,
        }
    }

    /// Whether a string property key `name` selects this key.
    pub(crate) fn named(self, name: &str) -> bool {
        matches!(self, Self::Name(s) | Self::Getter(s) | Self::Setter(s) if s == name)
    }

    /// Whether an unknown key leaves this member out: if a computed call could be
    /// `__defineGetter__`, every property read could run code.
    pub fn needs_name(self) -> bool {
        self.name().starts_with("__")
    }

    pub fn is_getter(self) -> bool {
        matches!(self, Self::Getter(_) | Self::SymbolGetter(_))
    }

    /// The ECMAScript `Function.prototype.name` of this built-in key.
    pub fn js_name(self) -> std::borrow::Cow<'k, str> {
        match self {
            Self::Name(s) | Self::Field(s) => s.trim_matches('%').into(),
            Self::Getter(s) => format!("get {s}").into(),
            Self::Setter(s) => format!("set {s}").into(),
            Self::Symbol(s) => format!("[Symbol.{s}]").into(),
            Self::SymbolGetter(s) => format!("get [Symbol.{s}]").into(),
        }
    }
}

pub use perry_mir::BuiltinHome as Home;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Homes(u128);

impl Homes {
    pub const ALL: Self = Self::of(Home::ALL);
    pub const GLOBAL: Self = {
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

    pub const fn of(mut homes: &[Home]) -> Self {
        let mut bits = 0;
        while let [first, rest @ ..] = homes {
            bits |= 1 << *first as u8;
            homes = rest;
        }
        Self(bits)
    }

    pub fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    pub fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    pub fn iter(self) -> impl Iterator<Item = Home> {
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
    pub fn instance(name: &str) -> Self {
        Self::reachable(Home::prototype(name))
    }

    pub fn reachable(prototypes: &[Home]) -> Self {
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
    pub fn binding(name: &str) -> Self {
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
    pub fn constructor(name: &str) -> Self {
        let mut homes = Self::of(Home::statics(name));
        homes.insert(Self::of(&[Home::FunctionPrototype, Home::ObjectPrototype]));
        homes
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Builtin {
    pub home: Home,
    pub key: BuiltinKey<'static>,
    aliases: &'static [(Home, BuiltinKey<'static>)],
    pub length: usize,
    /// What `new` runs, and for a function that is no constructor what a call runs.
    pub action: BoxedBuiltin,
    /// The `builtins.ts` function that a call without `new` runs, for a constructor whose call
    /// differs from `new`, as `Date()` gives a string.
    pub call: Option<&'static str>,
}

impl Builtin {
    pub(crate) fn script(&self, home: Home, key: BuiltinKey) -> Option<&'static str> {
        let Script(function) = self.action else {
            return None;
        };
        self.member(home, key).then_some(function)
    }

    pub(crate) fn member(&self, home: Home, key: BuiltinKey) -> bool {
        self.keys_at(Homes::of(&[home])).any(|k| k == key || matches!((k, key), (BuiltinKey::Field(field), BuiltinKey::Getter(name)) if field == name))
    }

    pub fn properties(&self) -> impl Iterator<Item = (Home, BuiltinKey<'static>)> {
        self.prototype()
            .is_none_or(Home::global)
            .then_some((self.home, self.key))
            .into_iter()
            .chain(self.aliases.iter().copied())
    }

    pub fn keys_at(&self, homes: Homes) -> impl Iterator<Item = BuiltinKey<'static>> {
        self.properties()
            .filter_map(move |(home, key)| homes.intersects(Homes::of(&[home])).then_some(key))
    }

    /// Whether a call writes the receiver, which may be a built-in object.
    pub fn writes_receiver(&self) -> bool {
        self.action == BoxedBuiltin::Script("arrayPush")
    }

    /// The class whose instances alone the method accepts, where its script does not test that.
    pub fn receiver(&self) -> Option<Home> {
        let untested = match self.home {
            MapPrototype
            | SetPrototype
            | WeakMapPrototype
            | WeakSetPrototype
            | WeakRefPrototype
            | FinalizationRegistryPrototype => true,
            TypedArrayPrototype => BUILTINS
                .iter()
                .any(|row| row.home == ArrayPrototype && row.action == self.action),
            _ => false,
        };
        untested.then_some(self.home)
    }

    fn prototype(&self) -> Option<Home> {
        match (self.home, self.aliases) {
            (Global, [(home, Name("constructor"))]) => Some(*home),
            _ => None,
        }
    }

    /// The global constructor whose statics this one inherits as its prototype: `Error` for the
    /// other native errors, `%TypedArray%` for `Uint8Array`.
    pub fn parent(&self) -> Option<&'static str> {
        self.prototype()?;
        Home::prototype_parent(self.key.name().as_bytes()).filter(|&p| p != ObjectPrototype.name())
    }

    /// Whether the row is a data property, installed with its value and never boxed.
    pub fn data(&self) -> Option<Constant> {
        match self.action {
            BoxedBuiltin::Data(constant) => Some(constant),
            _ => None,
        }
    }
}

/// The built-in class whose `prototype` `expr` reads from its global constructor: the object
/// its instances inherit from, which the runtime holds under the class name.
pub fn builtin_prototype(expr: &perry_hir::ir::Expr) -> Option<&str> {
    let (object, crate::expressions::MemberKey::Named("prototype", _)) =
        crate::expressions::member(expr)?
    else {
        return None;
    };
    let name = crate::expressions::global_name(object)?;
    // A prototype can exist independently of a first-class constructor.
    Home::exposed(name).then_some(name)
}

/// Bundlers leave reads of built-in globals after removing their uses.
pub fn inert(expr: &perry_hir::ir::Expr) -> bool {
    crate::expressions::global_name(expr).is_some_and(|name| {
        Home::exposed(name)
            || Home::namespace(name).is_some()
            || BUILTINS.iter().any(|row| {
                row.keys_at(Homes::of(&[Home::Global]))
                    .any(|key| key.named(name))
            })
    })
}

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

pub fn lacks(home: Home, name: &str) -> bool {
    match home {
        ObjectPrototype => name == "toLocaleString",
        StringPrototype => matches!(
            name,
            "anchor"
                | "big"
                | "blink"
                | "bold"
                | "fixed"
                | "fontcolor"
                | "fontsize"
                | "italics"
                | "link"
                | "matchAll"
                | "small"
                | "strike"
                | "sub"
                | "substr"
                | "sup"
        ),
        NumberPrototype => matches!(name, "toExponential" | "toLocaleString" | "toPrecision"),
        BigIntPrototype => name == "toLocaleString",
        RegExpPrototype => name == "compile",
        ArrayPrototype => matches!(name, "copyWithin" | "toLocaleString"),
        MapPrototype | WeakMapPrototype => {
            matches!(name, "getOrInsert" | "getOrInsertComputed")
        }
        ArrayBufferPrototype => name == "resize",
        TextEncoderPrototype => name == "encodeInto",
        URLSearchParamsPrototype => matches!(
            name,
            "delete" | "entries" | "forEach" | "has" | "keys" | "set" | "size" | "sort" | "values"
        ),
        AbortSignalPrototype => matches!(
            name,
            "addEventListener"
                | "dispatchEvent"
                | "onabort"
                | "reason"
                | "removeEventListener"
                | "throwIfAborted"
        ),
        DatePrototype => matches!(
            name,
            "getYear"
                | "setYear"
                | "toGMTString"
                | "toLocaleDateString"
                | "toLocaleString"
                | "toLocaleTimeString"
                | "toTemporalInstant"
        ),
        Uint8ArrayPrototype => matches!(name, "setFromHex" | "toHex"),
        TypedArrayPrototype => matches!(
            name,
            "copyWithin"
                | "filter"
                | "map"
                | "sort"
                | "toLocaleString"
                | "toReversed"
                | "toSorted"
                | "with"
        ),
        _ => false,
    }
}

pub(crate) fn host_function(name: &str) -> Option<&'static str> {
    match name {
        "atob" | "btoa" | "encodeURIComponent" | "fetch" | "queueMicrotask" => {
            script_member(&[Global], Name(name))
        }
        _ => None,
    }
}

/// The `builtins.ts` function of the member `key` of the first of `homes` that holds one.
pub fn script_member(homes: &[Home], key: BuiltinKey) -> Option<&'static str> {
    homes
        .iter()
        .find_map(|&home| BUILTINS.iter().find_map(|row| row.script(home, key)))
}

/// The `builtins.ts` function that a typed call of the static `name` of the global constructor
/// `class` runs. The statics of the other constructors take their arguments boxed, so a typed
/// call keeps its native lowering.
pub fn static_function(class: &str, name: &str) -> Option<&'static str> {
    match (class, name) {
        ("Promise", "allSettled") => return Some("promiseAllSettled"),
        ("Promise", "withResolvers") => return Some("promiseWithResolvers"),
        ("Array", "from") => return Some("arrayFromItems"),
        ("BigInt", "asIntN") => return Some("bigintAsIntN"),
        ("BigInt", "asUintN") => return Some("bigintAsUintN"),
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
            | "Iterator"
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
pub fn prototype_method(name: &str) -> bool {
    BUILTINS.iter().any(|row| {
        matches!(row.action, Script(_))
            && row.home != Home::Global
            && !row.home.is_static()
            && row.member(row.home, Name(name))
    })
}

use BoxedBuiltin::{Data, Script, Throws};
use BuiltinKey::{Field, Getter, Name, Setter, Symbol, SymbolGetter};
use Home::*;
use perry_mir::integrity;
use std::f64::consts;

macro_rules! builtins {
    (
        arrays { $( $array:ident, $proto:ident, $ctor:ident, $width:literal, $native:ident; )* }
        accessors { $( $element:ident, $code:ident, $type:ident, $convert:ident; )* }
        math { $( $method:literal => $op:ident $(($($arg:ident),+))?; )* }
        variadic { $( $name:literal => $fold:ident $(, $spread:ident)?; )* }
        $($home:ident {
            $($key:ident $(($($args:tt)*))?, $len:literal => $action:tt $(, also $also:ident)? $(, alias $alias:expr)* $(, call $call:literal)?;)*
        })*
    ) => {
        pub const BUILTINS: &[Builtin] = builtins! {
            $(Math, Name($method), perry_mir::ValueIntrinsic::$op.kind().arity(), BoxedBuiltin::Numeric(perry_mir::ValueIntrinsic::$op);)*
            $(Math, Name($name), 2, BoxedBuiltin::Numeric(perry_mir::ValueIntrinsic::$fold);)*
            // The common constructor must be installed before its children.
            Global, Class(TypedArrayPrototype), 0, Throws("Abstract class TypedArray not directly constructable");
            $(Global, Class($proto), 3, Script(concat!("new", stringify!($array))), call "typedArrayCall";
              $ctor, Name("BYTES_PER_ELEMENT"), 0, number($width), also $proto;)*
            $(DataViewPrototype, Name(concat!("get", stringify!($element))), 1, Script(concat!("viewGet", stringify!($element)));
              DataViewPrototype, Name(concat!("set", stringify!($element))), 2, Script(concat!("viewSet", stringify!($element)));)*
            $($($home, $key $(($($args)*))?, $len, builtins!(@action $action) $(, also $also)? $(, alias $alias)* $(, call $call)?;)*)*
        };

        pub fn typed_array_constructor(kind: u8) -> Option<&'static str> {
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
                        "export function new", stringify!($array), "(source, offset, length): ", stringify!($array), " {",
                        "return typedArrayNew(source, offset, length, ", stringify!($width), ", (b, o, n) => ", stringify!($native), "(b, o, n)); }\n",
                        "export function from", stringify!($array), "(source, map, self): ", stringify!($array), " {",
                        "return typedFrom(source, map, self, n => ", stringify!($native), "(undefined, 0, n)); }\n",
                        "export function of", stringify!($array), "(...items: unknown[]): ", stringify!($array), " {",
                        "return written(", stringify!($native), "(undefined, 0, items.length), items, items.length, undefined, undefined); }\n",
                    )*
                    $(
                        "export function viewGet", stringify!($element), "(this: unknown, offset, little): ", stringify!($type), " {",
                        "return data_view_get_", stringify!($code), "(viewThis(this, 'DataView.prototype.get", stringify!($element), "'), numberOr(offset, 0), !!little, viewBoundsError()); }\n",
                        "export function viewSet", stringify!($element), "(this: unknown, offset, value, little): void {",
                        "data_view_set_", stringify!($code), "(viewThis(this, 'DataView.prototype.set", stringify!($element), "'), viewIndex(offset), ", stringify!($convert), "(value), !!little, viewBoundsError()); }\n",
                    )*
                )
            };
        }
        pub(crate) use binary_bindings;

        /// A direct call supplies HIR operands to the operation its boxed row runs.
        pub fn numeric_call(expr: &perry_hir::ir::Expr)
            -> Option<(perry_mir::ValueIntrinsic, crate::expressions::Arguments<'_>)> {
            use crate::expressions::Arguments;
            use perry_mir::ValueIntrinsic as Intrinsic;
            use perry_hir::ir::Expr;
            Some(match expr {
                Expr::ParseFloat(input) => (Intrinsic::ParseFloat, builtins!(@args input)),
                Expr::ParseInt {string,radix} => (Intrinsic::ParseInt, match radix {
                    Some(radix) => builtins!(@args string,radix),
                    None => builtins!(@args string),
                }),
                $(Expr::$op$(($($arg),+))? => (Intrinsic::$op, builtins!(@args $($($arg),+)?)),)*
                $(Expr::$fold(items) => (Intrinsic::$fold, Arguments::Plain(items)),
                  $(Expr::$spread(items) => (Intrinsic::$fold, Arguments::OneSpread(items)),)?)*
                _ => return None,
            })
        }
    };
    (@args) => { Arguments::Plain(&[]) };
    (@args $x:ident) => { Arguments::Plain(std::slice::from_ref($x)) };
    (@args $x:ident, $y:ident) => { Arguments::Pair($x, $y) };
    (@action $name:ident) => { Script(stringify!($name)) };
    (@action ($expr:expr)) => { $expr };
    (@call) => { None };
    (@call $name:literal) => { Some($name) };
    (@bindings Global, Class($proto:ident)) => { builtins!(@bindings Global, Class($proto, $proto.name())) };
    (@bindings Global, Class($proto:ident, $name:expr)) => { (Global, Name($name), &[($proto, Name("constructor"))]) };
    (@bindings $home:ident, $name:ident $(, also $also:expr)? $(, alias $alias:expr)*) => {
        builtins!(@bindings $home, Name(stringify!($name)) $(, also $also)? $(, alias $alias)*)
    };
    (@bindings $home:ident, $key:expr $(, also $also:expr)? $(, alias $alias:expr)*) => {
        ($home, $key, &[$(($also,$key),)? $(($home,$alias),)*])
    };
    ($( $home:ident, $key:ident $(($($args:tt)*))?, $length:expr, $action:expr $(, also $also:expr)? $(, alias $alias:expr)* $(, call $call:literal)?; )*) => {
        &[$({
            let (home, key, aliases) = builtins!(@bindings $home, $key $(($($args)*))? $(, also $also)? $(, alias $alias)*);
            Builtin { home, key, aliases, length: $length, action: $action, call: builtins!(@call $($call)?) }
        }),*]
    };
}
builtins! {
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
    math {
        "exp" => MathExp(x);
        "expm1" => MathExpm1(x);
        "log" => MathLog(x);
        "log1p" => MathLog1p(x);
        "log2" => MathLog2(x);
        "log10" => MathLog10(x);
        "cbrt" => MathCbrt(x);
        "sin" => MathSin(x);
        "cos" => MathCos(x);
        "tan" => MathTan(x);
        "asin" => MathAsin(x);
        "acos" => MathAcos(x);
        "atan" => MathAtan(x);
        "sinh" => MathSinh(x);
        "cosh" => MathCosh(x);
        "tanh" => MathTanh(x);
        "asinh" => MathAsinh(x);
        "acosh" => MathAcosh(x);
        "atanh" => MathAtanh(x);
        "atan2" => MathAtan2(y, x);
        "pow" => MathPow(base, exponent);
        "sign" => MathSign(v);
        "floor" => MathFloor(v);
        "ceil" => MathCeil(v);
        "trunc" => MathTrunc(v);
        "abs" => MathAbs(v);
        "round" => MathRound(v);
        "sqrt" => MathSqrt(v);
        "imul" => MathImul(a, b);
        "clz32" => MathClz32(v);
        "f16round" => MathF16round(v);
        "fround" => MathFround(v);
        "random" => MathRandom;
    }
    variadic {
        "min" => MathMin, MathMinSpread;
        "max" => MathMax, MathMaxSpread;
        "hypot" => MathHypot;
    }
    StatsPrototype {
        Field("size"), 0 => statsSize;
        isFile, 0 => statsIsFile;
        isDirectory, 0 => statsIsDirectory;
    }
    TextEncoderPrototype {
        Getter("encoding"), 0 => codecEncoding, also TextDecoderPrototype;
        encode, 0 => encoderEncode;
    }
    TextDecoderPrototype {
        Getter("fatal"), 0 => decoderFatal;
        Getter("ignoreBOM"), 0 => decoderIgnoreBom;
        decode, 0 => decoderDecode;
    }
    URLPrototype {
        toString, 0 => urlHref, alias Name("toJSON");
        Getter("href"), 0 => urlHref;
        Getter("protocol"), 0 => urlProtocol;
        Getter("pathname"), 0 => urlPathname;
        Setter("pathname"), 1 => urlSetPathname;
        Getter("username"), 0 => urlUsername;
        Getter("password"), 0 => urlPassword;
        Getter("hash"), 0 => urlHash;
        Getter("search"), 0 => urlSearch;
        Getter("host"), 0 => urlHost;
        Getter("hostname"), 0 => urlHostname;
        Getter("port"), 0 => urlPort;
        Getter("origin"), 0 => urlOrigin;
        Getter("searchParams"), 0 => urlSearchParams;
    }
    URLSearchParamsPrototype {
        get, 1 => searchParamsGet;
        getAll, 1 => searchParamsGetAll;
        append, 2 => searchParamsAppend;
    }
    AbortControllerPrototype {
        Getter("signal"), 0 => abortSignal;
    }
    AbortSignalPrototype {
        Getter("aborted"), 0 => abortAborted;
    }
    AbortControllerPrototype {
        abort, 0 => abortAbort;
    }
    ErrorPrototype {
        Field("error"), 0 => suppressedError;
        Field("suppressed"), 0 => suppressedPrior;
        Field("cause"), 0 => exceptionCause;
        Field("name"), 0 => exceptionName;
        Field("message"), 0 => exceptionMessage;
        Field("stack"), 0 => exceptionStack;
    }
    HeadersPrototype {
        append, 2 => headersAppend;
        set, 2 => headersSet;
        delete, 1 => headersDelete;
        get, 1 => headersGet;
        entries, 0 => headersEntries, alias Symbol("iterator");
        keys, 0 => headersKeys;
        values, 0 => headersValues;
        forEach, 1 => headersForEach;
        has, 1 => headersHas;
        getSetCookie, 0 => headersGetSetCookie;
    }
    ResponsePrototype {
        Getter("status"), 0 => responseStatus;
        Getter("statusText"), 0 => responseStatusText;
        Getter("ok"), 0 => responseOk;
        Getter("headers"), 0 => responseHeaders;
        Getter("body"), 0 => responseBody;
        Getter("bodyUsed"), 0 => responseBodyUsed;
        bytes, 0 => responseBytes;
        arrayBuffer, 0 => responseArrayBuffer;
        text, 0 => responseText;
        json, 0 => responseJson;
    }
    RequestPrototype {
        Getter("method"), 0 => requestVerb;
        Getter("url"), 0 => requestUrl;
        Getter("headers"), 0 => requestHeaders;
        Getter("body"), 0 => requestBody;
        Getter("bodyUsed"), 0 => requestBodyUsed;
        bytes, 0 => requestBytes;
        arrayBuffer, 0 => requestArrayBuffer;
        text, 0 => requestText;
        json, 0 => requestJson;
    }
    WritableStreamPrototype {
        Getter("locked"), 0 => writableLocked;
        getWriter, 0 => writableGetWriter;
    }
    WritableStreamDefaultWriterPrototype {
        write, 1 => writerWrite;
        close, 0 => writerClose;
        releaseLock, 0 => writerReleaseLock;
    }
    ReadableStreamPrototype {
        Symbol("asyncIterator"), 0 => readableValues;
        Getter("locked"), 0 => readableLocked;
        getReader, 0 => readableGetReader;
        cancel, 0 => readableCancel;
    }
    ReadableStreamDefaultReaderPrototype {
        read, 0 => readerRead;
    }
    ReadableStreamBYOBReaderPrototype {
        read, 1 => readerReadByob;
    }
    ReadableStreamDefaultReaderPrototype {
        cancel, 0 => readerCancel, also ReadableStreamBYOBReaderPrototype;
        releaseLock, 0 => readerReleaseLock, also ReadableStreamBYOBReaderPrototype;
    }
    ReadableStreamReadResultPrototype {
        Field("done"), 0 => readDone;
        Field("value"), 0 => readValue;
    }
    Global {
        Class(FunctionPrototype), 1 => functionNew;
        Class(AsyncFunctionPrototype), 1 => asyncFunctionNew;
        Class(GeneratorFunctionPrototype), 1 => generatorFunctionNew;
        Class(AsyncGeneratorFunctionPrototype), 1 => asyncGeneratorFunctionNew;
        Class(NumberPrototype), 1 => numberCall;
        Class(StringPrototype), 1 => stringNew, call "stringCall";
        Class(BooleanPrototype), 1 => booleanCall;
        Class(ErrorPrototype), 1 => errorCall;
        Class(ErrorPrototype, "TypeError"), 1 => typeErrorCall;
        Class(ErrorPrototype, "RangeError"), 1 => rangeErrorCall;
        Class(ErrorPrototype, "ReferenceError"), 1 => referenceErrorCall;
        Class(ErrorPrototype, "SyntaxError"), 1 => syntaxErrorCall;
    }
    ErrorPrototype {
        toString, 0 => errorPrototypeToString;
    }
    Global {
        Class(ObjectPrototype), 1 => objectCall;
        Class(Uint8ArrayPrototype), 3 => uint8ArrayNew, call "uint8ArrayCall";
        Class(ArrayBufferPrototype), 1 => bufferNew, call "bufferCall";
    }
    ArrayBufferConstructor {
        isView, 1 => bufferIsView;
    }
    Global {
        Class(DataViewPrototype), 1 => dataViewNew, call "dataViewCall";
        Class(WeakRefPrototype), 1 => weakRefNew, call "weakRefCall";
        Class(FinalizationRegistryPrototype), 1 => finalizationRegistryNew, call "finalizationRegistryCall";
        Class(URLPrototype), 1 => urlNew, call "urlCall";
        eval, 1 => indirectEval;
        atob, 1 => decodeBase64;
        fetch, 1 => fetchRequest;
        btoa, 1 => encodeBase64;
        encodeURIComponent, 1 => encodeUriComponent;
        Class(DatePrototype), 7 => dateNew, call "dateCall";
    }
    // The statics of each constructor, in Node's order.
    NumberConstructor {
        isFinite, 1 => numberIsFinite;
        isInteger, 1 => numberIsInteger;
        isNaN, 1 => numberIsNaN;
        isSafeInteger, 1 => numberIsSafeInteger;
        parseFloat, 1 => (BoxedBuiltin::Numeric(perry_mir::ValueIntrinsic::ParseFloat)), also Global;
        parseInt, 2 => (BoxedBuiltin::Numeric(perry_mir::ValueIntrinsic::ParseInt)), also Global;
        MAX_VALUE, 0 => (number(f64::MAX));
        MIN_VALUE, 0 => (number(f64::from_bits(1)));
        NaN, 0 => (number(f64::NAN));
        NEGATIVE_INFINITY, 0 => (number(f64::NEG_INFINITY));
        POSITIVE_INFINITY, 0 => (number(f64::INFINITY));
        MAX_SAFE_INTEGER, 0 => (number(9_007_199_254_740_991.0));
        MIN_SAFE_INTEGER, 0 => (number(-9_007_199_254_740_991.0));
        EPSILON, 0 => (number(f64::EPSILON));
    }
    ErrorConstructor {
        captureStackTrace, 2 => captureStackTrace;
        prepareStackTrace, 0 => (Data(Constant::Undefined));
        isError, 1 => errorIsError;
        stackTraceLimit, 0 => (Data(Constant::StackTraceLimit));
    }
    StringConstructor {
        fromCharCode, 1 => fromCharCode;
        fromCodePoint, 1 => fromCodePoint;
        raw, 1 => (Throws("String.raw is not supported"));
    }
    Uint8ArrayConstructor {
        BYTES_PER_ELEMENT, 0 => (number(1.0)), also Uint8ArrayPrototype;
        fromBase64, 1 => bytesFromBase64;
        fromHex, 1 => (Throws("Uint8Array.fromHex is not supported"));
    }
    TypedArrayConstructor {
        of, 0 => typedArrayOfCall;
        from, 1 => typedArrayFromCall;
        SymbolGetter("species"), 0 => receiverOf;
    }
    DateConstructor {
        now, 0 => dateNow;
        parse, 1 => dateParse;
        UTC, 7 => dateUTC;
    }
    TemporalNow {
        instant, 0 => temporalNowInstant;
        timeZoneId, 0 => temporalNowTimeZoneId;
        plainDateISO, 0 => temporalNowPlainDateISO;
        plainDateTimeISO, 0 => temporalNowPlainDateTimeISO;
    }
    InstantConstructor {
        from, 1 => instantFrom;
        fromEpochMilliseconds, 1 => instantFromEpochMilliseconds;
    }
    PlainDateConstructor {
        from, 1 => plainDateFrom;
        compare, 2 => plainDateCompare;
    }
    PlainDateTimeConstructor {
        from, 1 => plainDateTimeFrom;
    }
    InstantPrototype {
        Getter("epochMilliseconds"), 0 => instantEpochMilliseconds;
        toString, 0 => instantToString;
        toJSON, 0 => instantToString;
        valueOf, 0 => instantValueOf;
    }
    PlainDatePrototype {
        Getter("calendarId"), 0 => plainDateCalendarId;
        Getter("year"), 0 => plainDateYear;
        Getter("month"), 0 => plainDateMonth;
        Getter("day"), 0 => plainDateDay;
        Getter("dayOfWeek"), 0 => plainDateDayOfWeek;
        toString, 0 => plainDateToString;
        toJSON, 0 => plainDateToString;
        valueOf, 0 => plainDateValueOf;
        equals, 1 => plainDateEquals;
        until, 1 => plainDateUntil;
        since, 1 => plainDateSince;
        add, 1 => plainDateAdd;
        subtract, 1 => plainDateSubtract;
    }
    PlainDateTimePrototype {
        Getter("calendarId"), 0 => plainDateTimeCalendarId;
        Getter("year"), 0 => plainDateTimeYear;
        Getter("month"), 0 => plainDateTimeMonth;
        Getter("day"), 0 => plainDateTimeDay;
        Getter("dayOfWeek"), 0 => plainDateTimeDayOfWeek;
        Getter("hour"), 0 => plainDateTimeHour;
        Getter("minute"), 0 => plainDateTimeMinute;
        Getter("second"), 0 => plainDateTimeSecond;
        Getter("millisecond"), 0 => plainDateTimeMillisecond;
        Getter("microsecond"), 0 => plainDateTimeMicrosecond;
        Getter("nanosecond"), 0 => plainDateTimeNanosecond;
        toString, 0 => plainDateTimeToString;
        toJSON, 0 => plainDateTimeToString;
        valueOf, 0 => plainDateTimeValueOf;
        add, 1 => plainDateTimeAdd;
        subtract, 1 => plainDateTimeSubtract;
    }
    Uint8ArrayPrototype {
        toBase64, 0 => bytesToBase64;
        setFromBase64, 1 => bytesSetFromBase64;
    }
    TypedArrayPrototype {
        Getter("buffer"), 0 => bytesBuffer;
        Getter("byteOffset"), 0 => bytesByteOffset;
        Getter("byteLength"), 0 => bytesByteLength;
        Getter("length"), 0 => bytesLength;
        at, 1 => typedAt;
        slice, 2 => bytesSlice;
        fill, 1 => bytesFill;
        subarray, 2 => bytesSubarray;
        set, 1 => bytesSet;
        forEach, 1 => typedForEach;
        every, 1 => bytesEvery;
        find, 1 => arrayFind;
        findIndex, 1 => arrayFindIndex;
        findLast, 1 => arrayFindLast;
        findLastIndex, 1 => arrayFindLastIndex;
        includes, 1 => arrayIncludes;
        indexOf, 1 => arrayIndexOf;
        lastIndexOf, 1 => arrayLastIndexOf;
        reduce, 1 => arrayReduce;
        reduceRight, 1 => arrayReduceRight;
        some, 1 => arraySome;
        reverse, 0 => arrayReverse;
        join, 1 => bytesJoin;
        values, 0 => bytesValues, alias Symbol("iterator");
        keys, 0 => bytesKeys;
        entries, 0 => bytesEntries;
        SymbolGetter("toStringTag"), 0 => bytesToStringTag;
    }
    ArrayBufferPrototype {
        Getter("byteLength"), 0 => bufferByteLength;
        slice, 2 => bufferSlice;
        Getter("maxByteLength"), 0 => bufferByteLength;
        Getter("resizable"), 0 => bufferResizable;
        Getter("detached"), 0 => bufferDetached;
        transfer, 0 => bufferTransfer;
        transferToFixedLength, 0 => bufferTransfer;
    }
    DataViewPrototype {
        Getter("buffer"), 0 => viewBuffer;
        Getter("byteLength"), 0 => viewByteLength;
        Getter("byteOffset"), 0 => viewByteOffset;
    }
    BooleanPrototype {
        valueOf, 0 => booleanValueOf;
        toString, 0 => booleanToString;
    }
    NumberPrototype {
        valueOf, 0 => numberValueOf;
        toString, 1 => numberToString;
        toFixed, 1 => numberToFixed;
    }
    SymbolPrototype {
        valueOf, 0 => symbolValueOf;
        Symbol("toPrimitive"), 1 => symbolToPrimitive;
        toString, 0 => symbolToString;
    }
    BigIntPrototype {
        valueOf, 0 => bigintValueOf;
        toString, 0 => bigintToString;
    }
    DatePrototype {
        toJSON, 1 => dateToJSON;
        valueOf, 0 => dateGetTime;
        getTime, 0 => dateGetTime;
        toISOString, 0 => dateToISOString;
        toString, 0 => dateToString;
        toDateString, 0 => dateToDateString;
        toTimeString, 0 => dateToTimeString;
        toUTCString, 0 => dateToUTCString;
        getUTCFullYear, 0 => dateGetFullYear;
        getFullYear, 0 => dateGetFullYear;
        getUTCMonth, 0 => dateGetMonth;
        getMonth, 0 => dateGetMonth;
        getUTCDate, 0 => dateGetDate;
        getDate, 0 => dateGetDate;
        getUTCDay, 0 => dateGetDay;
        getDay, 0 => dateGetDay;
        getUTCHours, 0 => dateGetHours;
        getHours, 0 => dateGetHours;
        getUTCMinutes, 0 => dateGetMinutes;
        getMinutes, 0 => dateGetMinutes;
        getUTCSeconds, 0 => dateGetSeconds;
        getSeconds, 0 => dateGetSeconds;
        getUTCMilliseconds, 0 => dateGetMilliseconds;
        getMilliseconds, 0 => dateGetMilliseconds;
        getTimezoneOffset, 0 => dateGetTimezoneOffset;
        setUTCFullYear, 3 => dateSetFullYear;
        setFullYear, 3 => dateSetFullYear;
        setUTCMonth, 2 => dateSetMonth;
        setMonth, 2 => dateSetMonth;
        setUTCDate, 1 => dateSetDate;
        setDate, 1 => dateSetDate;
        setUTCHours, 4 => dateSetHours;
        setHours, 4 => dateSetHours;
        setUTCMinutes, 3 => dateSetMinutes;
        setMinutes, 3 => dateSetMinutes;
        setUTCSeconds, 2 => dateSetSeconds;
        setSeconds, 2 => dateSetSeconds;
        setUTCMilliseconds, 1 => dateSetMilliseconds;
        setMilliseconds, 1 => dateSetMilliseconds;
        setTime, 1 => dateSetTime;
    }
    Global {
        queueMicrotask, 1 => enqueueMicrotask;
        Class(PromisePrototype), 1 => promiseNew, call "promiseCall";
        Class(ArrayPrototype), 1 => arrayCall;
    }
    ArrayConstructor {
        isArray, 1 => arrayIsArray;
        from, 1 => arrayFromCall;
        fromAsync, 1 => (Throws("Array.fromAsync is not supported"));
        of, 0 => arrayOfCall;
        SymbolGetter("species"), 0 => receiverOf;
    }
    ObjectConstructor {
        assign, 2 => objectAssign;
        getOwnPropertyDescriptor, 2 => objectGetOwnPropertyDescriptor;
        getOwnPropertyDescriptors, 1 => objectGetOwnPropertyDescriptors;
        getOwnPropertyNames, 1 => objectGetOwnPropertyNames;
        getOwnPropertySymbols, 1 => objectGetOwnPropertySymbols;
        hasOwn, 2 => objectHasOwn;
        is, 2 => is;
        preventExtensions, 1 => (BoxedBuiltin::SetIntegrity(integrity::NON_EXTENSIBLE));
        seal, 1 => (BoxedBuiltin::SetIntegrity(integrity::SEALED));
        create, 2 => objectCreate;
        defineProperties, 2 => objectDefineProperties;
        defineProperty, 3 => objectDefineProperty;
        freeze, 1 => (BoxedBuiltin::SetIntegrity(integrity::FROZEN));
        getPrototypeOf, 1 => objectGetPrototypeOf;
        setPrototypeOf, 2 => objectSetPrototypeOf;
        isExtensible, 1 => objectIsExtensible;
        isFrozen, 1 => objectIsFrozen;
        isSealed, 1 => objectIsSealed;
        keys, 1 => keys;
        entries, 1 => entries;
        fromEntries, 1 => fromEntries;
        values, 1 => values;
        groupBy, 2 => groupBy;
    }
    ArrayPrototype {
        concat, 1 => arrayConcat;
        reduce, 1 => arrayReduce;
        reduceRight, 1 => arrayReduceRight;
        flat, 0 => arrayFlat;
        with, 2 => arrayWith;
        pop, 0 => arrayPop;
        shift, 0 => arrayShift;
        unshift, 1 => arrayUnshift;
        splice, 2 => arraySplice;
        map, 1 => arrayMap;
        filter, 1 => arrayFilter;
        flatMap, 1 => arrayFlatMap;
        push, 1 => arrayPush;
        join, 1 => arrayJoin;
        slice, 2 => arraySlice;
        fill, 1 => arrayFill;
        at, 1 => arrayAt;
        reverse, 0 => arrayReverse;
        toReversed, 0 => arrayToReversed;
        includes, 1 => arrayIncludes;
        indexOf, 1 => arrayIndexOf;
        lastIndexOf, 1 => arrayLastIndexOf;
        find, 1 => arrayFind;
        findIndex, 1 => arrayFindIndex;
        findLast, 1 => arrayFindLast;
        findLastIndex, 1 => arrayFindLastIndex;
        forEach, 1 => arrayForEach;
        sort, 1 => arraySort;
        toSorted, 1 => arrayToSorted;
        toSpliced, 2 => arrayToSpliced;
        some, 1 => arraySome;
        every, 1 => arrayEvery;
        toString, 0 => arrayToString, also TypedArrayPrototype;
        values, 0 => arrayValues, alias Symbol("iterator");
        keys, 0 => arrayKeys;
        entries, 0 => arrayEntries;
    }
    RegExpPrototype {
        test, 1 => regexTest;
        exec, 1 => regexExec;
        Getter("source"), 0 => regexSource;
        Getter("flags"), 0 => regexFlags;
        Getter("hasIndices"), 0 => regexHasIndices;
        Getter("global"), 0 => regexGlobal;
        Getter("ignoreCase"), 0 => regexIgnoreCase;
        Getter("multiline"), 0 => regexMultiline;
        Getter("dotAll"), 0 => regexDotAll;
        Getter("unicode"), 0 => regexUnicode;
        Getter("unicodeSets"), 0 => regexUnicodeSets;
        Getter("sticky"), 0 => regexSticky;
        toString, 0 => regexToString;
    }
    StringPrototype {
        charAt, 1 => charAt;
        charCodeAt, 1 => charCodeAt;
        codePointAt, 1 => codePointAt;
        at, 1 => at;
        padStart, 1 => padStart;
        padEnd, 1 => padEnd;
        slice, 2 => stringSlice;
        substring, 2 => substring;
        indexOf, 1 => indexOf;
        lastIndexOf, 1 => lastIndexOf;
        includes, 1 => includes;
        startsWith, 1 => startsWith;
        endsWith, 1 => endsWith;
        trim, 0 => trim;
        trimStart, 0 => trimStart, alias Name("trimLeft");
        trimEnd, 0 => trimEnd, alias Name("trimRight");
        toLowerCase, 0 => toLowerCase;
        toLocaleLowerCase, 0 => toLowerCase;
        toUpperCase, 0 => toUpperCase;
        toLocaleUpperCase, 0 => toUpperCase;
        repeat, 1 => repeat;
        concat, 1 => concat;
        localeCompare, 1 => localeCompare;
        normalize, 0 => normalize;
        isWellFormed, 0 => isWellFormed;
        toWellFormed, 0 => toWellFormed;
        split, 2 => split;
        replace, 2 => replace;
        replaceAll, 2 => replaceAll;
        match, 1 => stringMatch;
        search, 1 => stringSearch;
        valueOf, 0 => stringValueOf;
        toString, 0 => stringToString;
        Symbol("iterator"), 0 => (BoxedBuiltin::StringIterator);
    }
    MapConstructor {
        groupBy, 2 => mapGroupBy;
    }
    WeakMapPrototype {
        get, 1 => weakMapGet;
        set, 2 => weakMapSet;
        delete, 1 => weakMapDelete;
        has, 1 => weakMapHas;
    }
    WeakSetPrototype {
        add, 1 => weakSetAdd;
        delete, 1 => weakSetDelete;
        has, 1 => weakSetHas;
    }
    WeakRefPrototype {
        deref, 0 => weakRefDeref;
    }
    FinalizationRegistryPrototype {
        register, 2 => finalizationRegister;
        unregister, 1 => finalizationUnregister;
    }
    MapPrototype {
        Getter("size"), 0 => mapSize;
    }
    SetPrototype {
        Getter("size"), 0 => setSize;
    }
    MapPrototype {
        set, 2 => mapSet;
    }
    SetPrototype {
        add, 1 => setAdd;
    }
    MapPrototype {
        delete, 1 => mapDelete;
    }
    SetPrototype {
        delete, 1 => setDelete;
    }
    MapPrototype {
        clear, 0 => mapClear;
    }
    SetPrototype {
        clear, 0 => setClear;
    }
    MapPrototype {
        get, 1 => mapGet;
        has, 1 => mapHas;
    }
    SetPrototype {
        difference, 1 => setDifference;
        intersection, 1 => setIntersection;
        union, 1 => setUnion;
        symmetricDifference, 1 => setSymmetricDifference;
        isSubsetOf, 1 => setIsSubsetOf;
        isSupersetOf, 1 => setIsSupersetOf;
        isDisjointFrom, 1 => setIsDisjointFrom;
        has, 1 => setHas;
    }
    MapPrototype {
        forEach, 1 => mapForEach;
    }
    SetPrototype {
        forEach, 1 => setForEach;
    }
    MapPrototype {
        entries, 0 => mapEntries, alias Symbol("iterator");
        values, 0 => mapValues;
        keys, 0 => mapKeys;
    }
    SetPrototype {
        values, 0 => setValues, alias Symbol("iterator"), alias Name("keys");
        entries, 0 => setEntries;
    }
    Global {
        Class(IteratorPrototype), 0 => iteratorNew, call "iteratorCall";
    }
    IteratorConstructor {
        from, 1 => iteratorFrom;
        concat, 0 => iteratorConcat;
    }
    IteratorPrototype {
        Symbol("iterator"), 0 => receiverOf;
        reduce, 1 => iteratorReduce;
        toArray, 0 => iteratorToArray;
        forEach, 1 => iteratorForEach;
        some, 1 => iteratorSome;
        every, 1 => iteratorEvery;
        find, 1 => iteratorFind;
        map, 1 => iteratorMap;
        filter, 1 => iteratorFilter;
        take, 1 => iteratorTake;
        drop, 1 => iteratorDrop;
        flatMap, 1 => iteratorFlatMap;
    }
    ArrayIteratorPrototype {
        next, 0 => arrayIteratorNext;
    }
    StringIteratorPrototype {
        next, 0 => stringIteratorNext;
    }
    MapIteratorPrototype {
        next, 0 => mapIteratorNext;
    }
    SetIteratorPrototype {
        next, 0 => setIteratorNext;
    }
    Json {
        parse, 2 => jsonParse;
        stringify, 3 => stringify;
    }
    Math {
        E, 0 => (number(consts::E));
        LN10, 0 => (number(consts::LN_10));
        LN2, 0 => (number(consts::LN_2));
        LOG10E, 0 => (number(consts::LOG10_E));
        LOG2E, 0 => (number(consts::LOG2_E));
        PI, 0 => (number(consts::PI));
        SQRT1_2, 0 => (number(consts::FRAC_1_SQRT_2));
        SQRT2, 0 => (number(consts::SQRT_2));
    }
    Reflect {
        apply, 3 => reflectApply;
        construct, 2 => reflectConstruct;
        get, 2 => reflectGet;
        set, 3 => reflectSet;
        has, 2 => reflectHas;
        deleteProperty, 2 => reflectDeleteProperty;
        defineProperty, 3 => reflectDefineProperty;
        getOwnPropertyDescriptor, 2 => reflectGetOwnPropertyDescriptor;
        getPrototypeOf, 1 => reflectGetPrototypeOf;
        setPrototypeOf, 2 => reflectSetPrototypeOf;
        isExtensible, 1 => reflectIsExtensible;
        preventExtensions, 1 => reflectPreventExtensions;
        ownKeys, 1 => reflectOwnKeys;
    }
    PromiseConstructor {
        withResolvers, 0 => promiseWithResolversCall;
        resolve, 1 => promiseResolveCall;
        reject, 1 => promiseRejectCall;
        all, 1 => promiseAllCall;
        race, 1 => promiseRaceCall;
        allSettled, 1 => promiseAllSettledCall;
        SymbolGetter("species"), 0 => receiverOf;
    }
    PromisePrototype {
        then, 2 => promiseThen;
        catch, 1 => promiseCatch;
        finally, 1 => promiseFinally;
    }
    AsyncIteratorPrototype {
        Symbol("asyncIterator"), 0 => receiverOf;
    }
    AsyncGeneratorPrototype {
        next, 1 => (BoxedBuiltin::Resume(GeneratorKind::Async, GeneratorRequest::Next));
        throw, 1 => (BoxedBuiltin::Resume(GeneratorKind::Async, GeneratorRequest::Throw));
        return, 1 => (BoxedBuiltin::Resume(GeneratorKind::Async, GeneratorRequest::Return));
    }
    GeneratorPrototype {
        next, 1 => (BoxedBuiltin::Resume(GeneratorKind::Sync, GeneratorRequest::Next));
        return, 1 => (BoxedBuiltin::Resume(GeneratorKind::Sync, GeneratorRequest::Return));
        throw, 1 => (BoxedBuiltin::Resume(GeneratorKind::Sync, GeneratorRequest::Throw));
    }
    FunctionPrototype {
        bind, 1 => (Script(FUNCTION_BIND));
        call, 1 => functionCall;
        apply, 2 => functionApply;
    }
    ObjectPrototype {
        valueOf, 0 => objectValueOf;
        toString, 0 => objectToString;
        isPrototypeOf, 1 => objectIsPrototypeOf;
        hasOwnProperty, 1 => objectHasOwnProperty;
        propertyIsEnumerable, 1 => objectPropertyIsEnumerable;
        __defineGetter__, 2 => objectDefineGetter;
        __defineSetter__, 2 => objectDefineSetter;
        __lookupGetter__, 1 => objectLookupGetter;
        __lookupSetter__, 1 => objectLookupSetter;
    }
}
