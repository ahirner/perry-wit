use super::{scalar::Code, value::put};
use perry_input::Routine;
use perry_mir::{self as mir, Intrinsic as I};
use perry_wit_diagnostics::Result;
use pliron::{context::Context, r#type::Typed, value::Value};

impl Code<'_> {
    pub(super) fn run(
        self,
        ctx: &mut Context,
        op: Routine,
        x: Value,
        y: Option<Value>,
        z: Option<Value>,
    ) -> Result<Option<Value>> {
        use Routine::*;
        let t = x.get_type(ctx);
        let numeric = |ctx: &mut Context, v: Option<Value>, default: f64| match v {
            Some(val) => self.number(ctx, val),
            None => self.literal(ctx, default),
        };
        let missing = || perry_wit_diagnostics::Diagnostic::internal("missing intrinsic argument");
        Ok(Some(match op {
            MatchingArrays => self.flag(
                ctx,
                t.deref(ctx).is::<mir::ArrayType>()
                    && y.into_iter().chain(z).all(|v| v.get_type(ctx) == t),
            ),
            RequireObject => {
                let obj = self.json(ctx, x);
                self.effect(ctx, I::JsonRequireCoercible, vec![obj]);
                return Ok(None);
            }
            InternSymbol(registered) => {
                let key = self.json(ctx, y.ok_or_else(missing)?);
                let brand = self.flag(ctx, registered);
                self.service(ctx, I::SymbolIntern, vec![x, key, brand])
            }
            NewSymbol | SymbolKey | Description => {
                let obj = self.json(ctx, x);
                let operation = match op {
                    NewSymbol => I::SymbolNew,
                    SymbolKey => I::SymbolKeyFor,
                    _ => I::SymbolDescription,
                };
                let result = self.service(ctx, operation, vec![obj]);
                self.json(ctx, result)
            }
            ObjectString => {
                let receiver = self.json(ctx, x);
                self.service(ctx, I::JsonObjectToString, vec![receiver])
            }
            Iterator(id) => {
                let receiver = self.json(ctx, x);
                let kind = put(
                    self.block,
                    mir::integer_constant(ctx, 32, u64::from(id)),
                    ctx,
                );
                self.service(ctx, I::JsonIterNew, vec![receiver, kind])
            }
            BuiltinPrototype => {
                let name = self.display(ctx, x);
                self.service(ctx, I::JsonBuiltinPrototype, vec![name])
            }
            DefineMethod => {
                let owner = self.json(ctx, x);
                let name = self.json(ctx, y.ok_or_else(missing)?);
                let function = self.json(ctx, z.ok_or_else(missing)?);
                let none = self.service(ctx, I::JsonUndefined, vec![]);
                let flags = put(self.block, mir::integer_constant(ctx, 32, 0), ctx);
                self.effect(ctx, I::JsonDefine, vec![owner, name, function, none, flags]);
                return Ok(None);
            }
            DefineClass => {
                let class = self.json(ctx, x);
                let prototype = self.service(ctx, I::JsonObject, vec![]);
                let none = self.service(ctx, I::JsonUndefined, vec![]);
                use mir::property_flags::{PERMANENT, READ_ONLY};
                for (target, name, value, attrs) in [
                    (class, "prototype", prototype, PERMANENT | READ_ONLY),
                    (prototype, "constructor", class, 0),
                ] {
                    let property = self.text(ctx, name);
                    let key = self.json(ctx, property);
                    let flags = put(
                        self.block,
                        mir::integer_constant(ctx, 32, u64::from(attrs)),
                        ctx,
                    );
                    self.effect(ctx, I::JsonDefine, vec![target, key, value, none, flags]);
                }
                prototype
            }
            LinkPrototype | HasPrototype => {
                let receiver = self.json(ctx, x);
                let prototype = self.json(ctx, y.ok_or_else(missing)?);
                if matches!(op, LinkPrototype) {
                    self.effect(ctx, I::JsonLinkPrototype, vec![receiver, prototype]);
                    return Ok(None);
                }
                self.service(ctx, I::JsonHasPrototype, vec![receiver, prototype])
            }
            HasBrand | InstanceOf => {
                let receiver = self.json(ctx, x);
                let name = self.display(ctx, y.ok_or_else(missing)?);
                self.service(
                    ctx,
                    if matches!(op, HasBrand) {
                        I::JsonHasBrand
                    } else {
                        I::JsonInstanceOf
                    },
                    vec![receiver, name],
                )
            }
            CollectionSlot | SetCollectionSlot | RetireEntry => {
                let receiver = self.json(ctx, x);
                if matches!(op, RetireEntry) {
                    self.effect(ctx, I::RetireCollectionEntry, vec![receiver]);
                    return Ok(None);
                }
                let index = numeric(ctx, y, 0.0);
                if matches!(op, SetCollectionSlot) {
                    let value = self.json(ctx, z.ok_or_else(missing)?);
                    self.effect(ctx, I::SetCollectionSlot, vec![receiver, index, value]);
                    return Ok(None);
                }
                self.service(ctx, I::CollectionSlot, vec![receiver, index])
            }
            HeaderGet | HeaderHas | HeaderSet | HeaderAppend | HeaderDelete => {
                let text = |ctx: &mut Context, v: Option<Value>| match v {
                    Some(v) => self.display(ctx, v),
                    None => self.text(ctx, "undefined"),
                };
                let k = text(ctx, y);
                match op {
                    HeaderGet => self.service(ctx, I::HeadersGet, vec![x, k]),
                    HeaderHas => self.service(ctx, I::HeadersHas, vec![x, k]),
                    _ => {
                        if matches!(op, HeaderDelete) {
                            self.effect(ctx, I::HeadersDelete, vec![x, k]);
                        } else {
                            let s = text(ctx, z);
                            let operation = if matches!(op, HeaderAppend) {
                                I::HeadersAppend
                            } else {
                                I::HeadersSet
                            };
                            self.effect(ctx, operation, vec![x, k, s]);
                        }
                        return Ok(None);
                    }
                }
            }
            SetIntegrity(flags) => {
                let object = self.json(ctx, x);
                let level = put(
                    self.block,
                    mir::integer_constant(ctx, 32, u64::from(flags)),
                    ctx,
                );
                self.effect(ctx, I::JsonSetIntegrity, vec![object, level]);
                return Ok(None);
            }
            Define | CopyProperties | DefineProperty | DefineData | DefineProperties
            | SetPrototype | IsSealed | IsFrozen | IsExtensible | SameValue | CopyKeys
            | Enumerable | PropertyKey | OwnNames | OwnSymbols | OwnDescriptor | GetPrototype
            | Join => {
                let mut args = vec![self.json(ctx, x)];
                for v in [y, z].into_iter().flatten() {
                    args.push(self.json(ctx, v));
                }
                if op == Join && y.is_none() {
                    args.push(self.service(ctx, I::JsonUndefined, vec![]));
                }
                match op {
                    Define | CopyProperties => {
                        let kind = if matches!(op, Define) {
                            I::JsonSet
                        } else {
                            I::JsonSpreadProperties
                        };
                        self.effect(ctx, kind, args);
                        return Ok(None);
                    }
                    DefineProperty | DefineData | DefineProperties | SetPrototype => {
                        let instruction = match op {
                            DefineProperty | DefineData => I::JsonDefineProperty,
                            DefineProperties => I::JsonDefineProperties,
                            _ => I::JsonSetPrototype,
                        };
                        self.service(ctx, instruction, args);
                        return Ok(None);
                    }
                    IsSealed => self.service(ctx, I::JsonIsSealed, args),
                    IsFrozen => self.service(ctx, I::JsonIsFrozen, args),
                    IsExtensible => self.service(ctx, I::JsonIsExtensible, args),
                    SameValue => {
                        args.push(self.flag(ctx, true));
                        self.service(ctx, I::JsonSameValue, args)
                    }
                    Enumerable => self.service(ctx, I::JsonEnumerableProperty, args),
                    CopyKeys => {
                        let keys = self.service(ctx, I::JsonCopyKeys, args);
                        self.json(ctx, keys)
                    }
                    PropertyKey => self.service(ctx, I::JsonPropertyKey, args),
                    OwnNames => self.service(ctx, I::JsonNames, args),
                    OwnSymbols => self.service(ctx, I::JsonSymbols, args),
                    OwnDescriptor => self.service(ctx, I::JsonDescriptor, args),
                    GetPrototype => self.service(ctx, I::JsonGetPrototype, args),
                    _ => self.service(ctx, I::JsonArrayJoin, args),
                }
            }
            InstallPrototypes => self.service(ctx, I::JsonInstallPrototypes, vec![x]),
            NewError => {
                let name = self.display(ctx, x);
                let mut input = |v| match v {
                    Some(v) => self.json(ctx, v),
                    None => self.service(ctx, I::JsonUndefined, vec![]),
                };
                let message = input(y);
                let options = input(z);
                self.service(ctx, I::JsonNewError, vec![message, options, name])
            }
            JsonParse => {
                let text = self.display(ctx, x);
                self.service(ctx, I::JsonParse, vec![text])
            }
            JsonStringify => {
                let input = self.json(ctx, x);
                put(self.block, mir::JsonStringifyOp::new(ctx, input), ctx)
            }
            StartIterator => {
                let input = self.json(ctx, x);
                let live = self.flag(ctx, false);
                self.service(ctx, I::JsonIterationBound, vec![input, live]);
                self.literal(ctx, 0.0)
            }
            ObjectCreate => {
                let proto = self.json(ctx, x);
                match y {
                    Some(v) => {
                        let props = self.json(ctx, v);
                        self.service(ctx, I::JsonCreateWith, vec![proto, props])
                    }
                    None => self.service(ctx, I::JsonCreate, vec![proto]),
                }
            }
            ConstructArray => {
                let item = self.json(ctx, x);
                let items = put(
                    self.block,
                    mir::ArrayNewOp::new(ctx, self.types.dynamic, vec![item]),
                    ctx,
                );
                self.service(ctx, I::JsonArrayConstruct, vec![items])
            }
            ToObject | ObjectKeys | ForInKeys | ArrayIsArray => {
                let f = match op {
                    ToObject => I::JsonToObject,
                    ObjectKeys => I::JsonKeys,
                    ForInKeys => I::JsonForInKeys,
                    _ => I::JsonIsArray,
                };
                let object = self.json(ctx, x);
                self.service(ctx, f, vec![object])
            }
            Number if t == self.types.bigint => self.service(ctx, I::BigIntToNumber, vec![x]),
            Number if t == self.types.dynamic => self.service(ctx, I::JsonNumberCall, vec![x]),
            Number => self.number(ctx, x),
            Boolean => self.truth(ctx, x),
            String if t == self.types.dynamic => self.service(ctx, I::JsonString, vec![x, x]),
            String | Template => self.display(ctx, x),
            BigInt if t == self.types.bigint => x,
            BigInt if t == self.types.number || t == self.types.integer => {
                let n = self.number(ctx, x);
                self.service(ctx, I::BigIntFromNumber, vec![n])
            }
            BigInt | TypeOf => {
                let boxed = self.json(ctx, x);
                self.service(
                    ctx,
                    if matches!(op, BigInt) {
                        I::JsonToBigInt
                    } else {
                        I::JsonTypeOf
                    },
                    vec![boxed],
                )
            }
            ParseFloat | ParseInt => {
                let text = self.display(ctx, x);
                if matches!(op, ParseFloat) {
                    self.service(ctx, I::ParseFloat, vec![text])
                } else {
                    let radix = numeric(ctx, y, 0.);
                    let n = self.service(ctx, I::ParseInt, vec![text, radix]);
                    self.cast(ctx, n, self.types.number)
                }
            }
            FromCharCode | FromCodePoint => {
                let mut n = self.number(ctx, x);
                if matches!(op, FromCharCode) {
                    let ty = mir::integer_type(ctx, perry_contract::types::Integer::U16).into();
                    let code = self.cast(ctx, n, ty);
                    n = self.cast(ctx, code, self.types.number);
                }
                self.service(ctx, I::StringFromCodePoint, vec![n])
            }
            _ => {
                let s = super::value::checked(ctx, x, self.types.string)?;
                let f = match op {
                    Upper => I::StringUpper,
                    Lower => I::StringLower,
                    Trim => I::StringTrim,
                    TrimStart => I::StringTrimStart,
                    TrimEnd => I::StringTrimEnd,
                    CharAt => I::StringCharAt,
                    CharCodeAt => I::StringCharCodeAt,
                    Repeat => I::StringRepeat,
                    Slice => I::StringSlice,
                    Substring => I::StringSubstring,
                    StartsWith => I::StringStartsWith,
                    EndsWith => I::StringEndsWith,
                    IndexOf | Includes => I::StringIndexOf,
                    _ => unreachable!(),
                };
                let mut args = Vec::with_capacity(f.arity());
                args.push(s);
                match op {
                    StartsWith | EndsWith | IndexOf | Includes => {
                        args.push(match y {
                            Some(v) => self.display(ctx, v),
                            None => self.text(ctx, "undefined"),
                        });
                        args.push(numeric(
                            ctx,
                            z,
                            if matches!(op, EndsWith) {
                                f64::INFINITY
                            } else {
                                0.
                            },
                        ));
                    }
                    Slice | Substring => {
                        args.push(numeric(ctx, y, 0.));
                        args.push(numeric(ctx, z, f64::INFINITY));
                    }
                    CharAt | CharCodeAt | Repeat => args.push(numeric(ctx, y, 0.)),
                    _ => {}
                }
                let result = self.service(ctx, f, args);
                if matches!(op, Includes) {
                    let zero = self.literal(ctx, 0.);
                    put(
                        self.block,
                        mir::CompareOp::new(ctx, mir::CompareKind::Ge, result, zero),
                        ctx,
                    )
                } else {
                    result
                }
            }
        }))
    }
}
