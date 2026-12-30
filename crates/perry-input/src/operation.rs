macro_rules! math {
    ($consumer:ident $($tail:tt)*) => {
        $consumer! {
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
            $($tail)*
        }
    };
}
pub(crate) use math;

macro_rules! names {
    (math { $( $name:literal => $op:ident $(($($arg:ident),+))?; )* }) => {
        #[derive(Clone, Copy, PartialEq, Eq)]
        pub enum Math { $($op,)* MathMin, MathMax }
    }
}
math!(names);

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Stream {
    Stdout,
    Stderr,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Routine {
    CollectionSlot,
    SetCollectionSlot,
    HasBrand,
    InstanceOf,
    Iterator(u32),
    ObjectString,
    NewSymbol,
    InternSymbol(bool),
    Description,
    SymbolKey,
    RequireObject,
    RetireEntry,
    MatchingArrays,
    Number,
    Boolean,
    String,
    Template,
    BigInt,
    TypeOf,
    ParseFloat,
    ParseInt,
    Upper,
    Lower,
    Trim,
    TrimStart,
    TrimEnd,
    CharAt,
    CharCodeAt,
    StartsWith,
    EndsWith,
    Includes,
    IndexOf,
    Repeat,
    Slice,
    Substring,
    FromCodePoint,
    FromCharCode,
    InstallPrototypes,
    NewError,
    JsonParse,
    JsonStringify,
    ArrayIsArray,
    ConstructArray,
    ObjectCreate,
    ToObject,
    StartIterator,
    PropertyKey,
    CopyProperties,
    Define,
    DefineProperty,
    DefineData,
    DefineProperties,
    SetPrototype,
    SetIntegrity(u32),
    IsFrozen,
    IsSealed,
    IsExtensible,
    SameValue,
    CopyKeys,
    Enumerable,
    OwnNames,
    OwnSymbols,
    OwnDescriptor,
    GetPrototype,
    BuiltinPrototype,
    DefineClass,
    DefineMethod,
    LinkPrototype,
    HasPrototype,
    Join,
    HeaderGet,
    HeaderHas,
    HeaderSet,
    HeaderAppend,
    HeaderDelete,
    ObjectKeys,
    ForInKeys,
}
